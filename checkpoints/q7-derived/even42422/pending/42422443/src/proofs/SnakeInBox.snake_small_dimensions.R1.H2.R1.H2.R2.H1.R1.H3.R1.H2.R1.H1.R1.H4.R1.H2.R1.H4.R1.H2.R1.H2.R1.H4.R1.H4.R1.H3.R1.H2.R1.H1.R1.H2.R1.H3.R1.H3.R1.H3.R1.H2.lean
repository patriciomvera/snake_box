import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit033355
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit033355
namespace Q7.Orbit033355
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit033355
namespace Cert033355
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert033355
namespace Q7.Orbit033355
open Cert033355
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s23631 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087752250) (lf 57349) (lf 57349)) (node (lf 35737416572945) (lf 105565330604086) (lf 35737416572945) (lf 35737416572945)) (node (lf 1108007568553951430) (lf 122610311200816) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615675) (lf 1044936275599491120) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731940491) (lf 7084387473004291375120) (lf 9731940491) (lf 9731940491)) (node (lf 16711622825) (lf 9298239982621621616704) (lf 16711622825) (lf 16711622825)) (node (lf 141302345474257) (lf 1099000917913403462) (lf 141302345474257) (lf 141302345474257)) (node (lf 8657838145) (lf 8117513249515194957880) (lf 8657838145) (lf 8657838145))) (node (node (lf 10478164998020239958028) (lf 1008908577555300380) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 11953940565911115702338) (lf 1117012562409111636) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 13282196226605860028456) (lf 7231925392399170682888) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3473729)) (node (node (lf 57727112241189) (lf 117659019165736) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858300559) (lf 122606686879780) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852679251) (lf 134148203610148) (lf 7852679251) (lf 7852679251)) (lf 3244397))) (node (node (node (lf 4630585349) (lf 13826023502) (lf 4630585349) (lf 4630585349)) (node (lf 1089973376620322978) (lf 7896134305132256542774) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003542139091) (lf 860290895269298232) (lf 138003542139091) (lf 138003542139091)) (node (lf 68726792364093) (lf 990902974870536240) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 26939175837705) (lf 9664364560) (lf 26939175837705) (lf 26939175837705)) (node (lf 138001394393259) (lf 138552290541646) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990885) (lf 1004423677142073424) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 7453376426261984362564) (lf 3211529) (lf 3211529))) (node (node (lf 1564823) (lf 16107044892) (lf 1564823) (lf 1564823)) (node (lf 1035945575865442498) (lf 105012487553032) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315742763) (lf 8560280116893024223240) (lf 7315742763) (lf 7315742763)) (lf 3195211)) (node (node (lf 57728185999369) (lf 9298239969427482083368) (lf 57728185999369) (lf 57728185999369)) (node (lf 62127843434513) (lf 122610311200804) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936103172250681444) (lf 990899676335603748) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3187075))) (node (node (node (lf 13356032135) (lf 1008923977362178134) (lf 13356032135) (lf 13356032135)) (node (lf 30239992635415) (lf 1008908577555447866) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398294605) (lf 891820491177246788) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056891) (lf 7674692309255023198258) (lf 1056891) (lf 1056891))) (node (node (lf 936836693155233928) (lf 8855401004873196158992) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1581245) (lf 136354475212896) (lf 1581245) (lf 1581245)) (node (lf 7047258181) (lf 1044957723861254236) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 9002956971651933814852) (lf 3490079) (lf 3490079))) (node (node (lf 303139) (lf 1008926169741606940) (lf 303139) (lf 303139)) (node (lf 129207314768011) (lf 1004423672310235144) (lf 129207314768011) (lf 129207314768011)) (node (lf 1957999) (lf 9002839847275296391180) (lf 1957999) (lf 1957999)) (lf 3293523)) (node (node (lf 11745452171) (lf 864786791604420654) (lf 11745452171) (lf 11745452171)) (node (lf 1080987069898670224) (lf 1004410480183771174) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712130803) (lf 990883183661023270) (lf 16712130803) (lf 16712130803)) (lf 819744752043212816))) (node (node (node (lf 5033271307) (lf 6715398548333900709904) (lf 5033271307) (lf 5033271307)) (node (lf 66524816023607) (lf 963875879145537600) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553499295962) (lf 107759388057668) (lf 138553499295962) (lf 138553499295962)) (node (lf 2023663) (lf 7305793459875714990136) (lf 2023663) (lf 2023663))) (node (node (lf 1515657) (lf 1080956277062172700) (lf 1515657) (lf 1515657)) (node (lf 96718788228421268288176160) (lf 1008923970718318668) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7047274535) (lf 828737101985251336) (lf 7047274535) (lf 7047274535)) (node (lf 3457327) (lf 990906274479308880) (lf 3457327) (lf 3457327))) (node (node (lf 88859811084653856798556166) (lf 102265856147496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140421) (lf 1004410478438940684) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129722695761) (lf 936825695555420172) (lf 62129722695761) (lf 62129722695761)) (lf 3473761)) (node (node (lf 25841409253391) (lf 1008901980485681198) (lf 25841409253391) (lf 25841409253391)) (node (lf 133055538421954) (lf 882810541734133802) (lf 133055538421954) (lf 133055538421954)) (node (lf 8121131065) (lf 9002812842170206535722) (lf 8121131065) (lf 8121131065)) (lf 878307491728326696)))) (node (node (node (node (lf 90119) (lf 12886237248) (lf 90119) (lf 90119)) (node (lf 11216124835161333678120) (lf 8855301946572114755638) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 9076798001593970114710) (lf 134153237332016) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 891816085010481200) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301739535) (lf 9150422809263519252496) (lf 5301739535) (lf 5301739535)) (node (lf 16711622825) (lf 14362001484) (lf 16711622825) (lf 16711622825)) (node (lf 1013431976714698912) (lf 990902975072010314) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17249050817) (lf 7453367414664683094076) (lf 17249050817) (lf 17249050817))) (node (node (lf 221199) (lf 105558753935388) (lf 221199) (lf 221199)) (node (lf 1614018) (lf 8855446079352376918102) (lf 1614018) (lf 1614018)) (node (lf 136905372803301) (lf 828737105475076104) (lf 136905372803301) (lf 136905372803301)) (lf 3178821)) (node (node (lf 31338833174537) (lf 138549740404776) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532684431) (lf 105015708942372) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846332147) (lf 891813885987192868) (lf 16846332147) (lf 16846332147)) (lf 3457393))) (node (node (node (lf 1105927) (lf 15033720928) (lf 1105927) (lf 1105927)) (node (lf 16443220147) (lf 864793388137316410) (lf 16443220147) (lf 16443220147)) (node (lf 138003542139035) (lf 909832140437930040) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792886373586534460) (lf 990906273405468720) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 82209907429028706310520840) (lf 131951059927056) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 9224227824150620029082) (lf 16107044948) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 1098992666073096272) (lf 1990887) (lf 1990887)) (node (lf 3326221) (lf 7674755369545411149892) (lf 3326221) (lf 3326221))) (node (node (lf 4362346525) (lf 117653516156956) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 105012487651336) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 882782497342357516) (lf 16846250187) (lf 16846250187)) (lf 3408207)) (node (node (lf 128104447402121) (lf 8264961095818015064110) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192721) (lf 7248535588) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724936103172250566740) (lf 990902974870536228) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3416479))) (node (node (node (lf 1188959098322862084) (lf 9663905808) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 93696104730989123407855638) (lf 9298167921729048674362) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 909834883244310596) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007711) (lf 7748515314347014651954) (lf 1007711) (lf 1007711))) (node (node (lf 5838921751) (lf 9150593946049359642640) (lf 5838921751) (lf 5838921751)) (node (lf 532543) (lf 138555109113976) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 1098999263142862940) (lf 7315693605) (lf 7315693605)) (node (lf 3260709) (lf 1044942872938086468) (lf 3260709) (lf 3260709))) (node (node (lf 1368227) (lf 6862972514117985091624) (lf 1368227) (lf 1368227)) (node (lf 1053962173196812426) (lf 1098983321566609416) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449731119) (lf 7748515293456293724172) (lf 7449731119) (lf 7449731119)) (lf 3277145)) (node (node (lf 15771984011) (lf 9150449847353957941294) (lf 15771984011) (lf 15771984011)) (node (lf 50033618231379) (lf 945860936248999974) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 7231952430489609371686) (lf 16577880279) (lf 16577880279)) (lf 927831143100301328))) (node (node (node (lf 11476770955) (lf 783705505100316688) (lf 11476770955) (lf 11476770955)) (node (lf 1405189058732695592) (lf 1135012667535753280) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 16913268957) (lf 1004413780866187334) (lf 16913268957) (lf 16913268957)) (node (lf 1958079) (lf 8117450199120411656248) (lf 1958079) (lf 1958079))) (node (node (lf 3959660571) (lf 11677319196) (lf 3959660571) (lf 3959660571)) (node (lf 9445602264933595545760) (lf 1008926169741606988) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638257863) (lf 1044909887320260616) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 9003002015344788996178) (lf 3162419) (lf 3162419))) (node (node (lf 100616656707719) (lf 9150422822457658785832) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132727140365) (lf 936825694683004940) (lf 51132727140365) (lf 51132727140365)) (node (lf 111225898279995991999184944) (lf 828753594659684388) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3162467)) (node (node (lf 131403384971431) (lf 1080959575597416494) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852433491) (lf 105014769844266) (lf 7852433491) (lf 7852433491)) (node (lf 136905775456441) (lf 7674692304856976687146) (lf 136905775456441) (lf 136905775456441)) (lf 1008898686447255592)))) (node (node (node (node (lf 1138823) (lf 1008913531800387648) (lf 1138823) (lf 1138823)) (node (lf 63225610002451) (lf 12214501430) (lf 63225610002451) (lf 63225610002451)) (node (lf 8120967253) (lf 882803389875388466) (lf 8120967253) (lf 8120967253)) (node (lf 16846250203) (lf 909834881834975280) (lf 16846250203) (lf 16846250203))) (node (node (lf 11745239183) (lf 864770298930003984) (lf 11745239183) (lf 11745239183)) (node (lf 67623924949035) (lf 16643981388) (lf 67623924949035) (lf 67623924949035)) (node (lf 876645) (lf 1044957722653294666) (lf 876645) (lf 876645)) (node (lf 17248952545) (lf 9002893916859104002108) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319067) (lf 1116998268757737500) (lf 1319067) (lf 1319067)) (node (lf 47834057990151) (lf 9298239994716249522262) (lf 47834057990151) (lf 47834057990151)) (node (lf 1117024664621465828) (lf 8560136001704948105224) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3293509)) (node (node (lf 26940786647049) (lf 1134999473396219944) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781650092566125265038) (lf 108864469516324) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880243) (lf 101162317971492) (lf 16577880243) (lf 16577880243)) (lf 3178869))) (node (node (node (lf 9597689991) (lf 16644595832) (lf 9597689991) (lf 9597689991)) (node (lf 2007225) (lf 9150449853951027707962) (lf 2007225) (lf 2007225)) (node (lf 9224371956933029675162) (lf 105015709368376) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 990907372917112880) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 114908697059469) (lf 1080943082922934288) (lf 114908697059469) (lf 114908697059469)) (node (lf 35738222026781) (lf 123159664394326) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 1044950569250971730) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 909834884116725828) (lf 3490065) (lf 3490065))) (node (node (lf 6510092321) (lf 963883575726948380) (lf 6510092321) (lf 6510092321)) (node (lf 58829979639883) (lf 882810539452432392) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129722712141) (lf 76973062094860) (lf 62129722712141) (lf 62129722712141)) (lf 3211601)) (node (node (lf 127554691580040) (lf 837765193303277614) (lf 127554691580040) (lf 127554691580040)) (node (lf 12396716473473078771728) (lf 105014500917286) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 139104933028069) (lf 1044949469739221028) (lf 139104933028069) (lf 139104933028069)) (lf 3383707))) (node (node (node (lf 1188972292932182020) (lf 1134986279256293392) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 135802102669479) (lf 12885590080) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057741) (lf 945863680263340100) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105591) (lf 9002902918560800620594) (lf 2105591) (lf 2105591))) (node (node (lf 12282159239) (lf 9298275985030361579536) (lf 12282159239) (lf 12282159239)) (node (lf 1581247) (lf 1117005965339246668) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 127558314983528) (lf 16443580645) (lf 16443580645)) (node (lf 3309863) (lf 909835983628353606) (lf 3309863) (lf 3309863))) (node (node (lf 1315106069458231330) (lf 783718699776720936) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 59928820162635) (lf 860278797688422412) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175194287) (lf 7453376395475658784780) (lf 16175194287) (lf 16175194287)) (lf 3391835)) (node (node (lf 12617859212) (lf 11677630510) (lf 12617859212) (lf 12617859212)) (node (lf 102157552558725185994768402) (lf 1044940128051331110) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577650871) (lf 7674692302657953431590) (lf 16577650871) (lf 16577650871)) (lf 1080971122617221136))) (node (node (node (lf 11476885643) (lf 8855220860888101011472) (lf 11476885643) (lf 11476885643)) (node (lf 12953526455) (lf 1116998268757901376) (lf 12953526455) (lf 12953526455)) (node (lf 778327) (lf 1004418178912763974) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 891813888537444408) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111115) (lf 1116988373152940060) (lf 14698111115) (lf 14698111115)) (node (lf 581699) (lf 8855401038958056620110) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 8560036922513145774088) (lf 16577781959) (lf 16577781959)) (lf 3359035)) (node (node (lf 8486322024707362447522) (lf 864783493069537320) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928551661581) (lf 1004423672578670604) (lf 59928551661581) (lf 59928551661581)) (node (lf 141303419314385) (lf 1044926379994693668) (lf 141303419314385) (lf 141303419314385)) (lf 3342691)) (node (node (lf 1071961176664227982) (lf 9150593962542034059310) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820741) (lf 107764957872176) (lf 6241820741) (lf 6241820741)) (node (lf 1153058410315284712) (lf 882803388063301680) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 11678277678)))) (node (node (node (node (lf 1597579) (lf 1116999922857476160) (lf 1597579) (lf 1597579)) (node (lf 11289920815357025861650) (lf 136351656640566) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1794139) (lf 1044940128856637490) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 107759387836464) (lf 2072701) (lf 2072701))) (node (node (lf 11745222791) (lf 9150449830861283524624) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124558541550600218) (lf 119860592590926) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 1098989367538212938) (lf 942187) (lf 942187)) (node (lf 3162371) (lf 8560235109484052758588) (lf 3162371) (lf 3162371))) (node (node (lf 1269911) (lf 688156) (lf 1269911) (lf 1269911)) (node (lf 12027736550504384708614) (lf 107764958093380) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1117024664621465768) (lf 8560172030501967134728) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3260743)) (node (node (lf 57727112224777) (lf 8265105207707556298792) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843434573) (lf 114355585286180) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007157) (lf 1044938474622779428) (lf 2007157) (lf 2007157)) (lf 3342709))) (node (node (node (lf 11208351879) (lf 981897979403911246) (lf 11208351879) (lf 11208351879)) (node (lf 31339772796967) (lf 131953878499386) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555817045) (lf 945860937725395004) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609606975676) (lf 1099005860212703280) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 114909770817673) (lf 963849490866536464) (lf 114909770817673) (lf 114909770817673)) (node (lf 139101174472891) (lf 131956025983066) (lf 139101174472891) (lf 139101174472891)) (node (lf 8929278100447367282850) (lf 122609640243282) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473693) (lf 9002947964452679057476) (lf 3473693) (lf 3473693))) (node (node (lf 12953329809) (lf 136347495596060) (lf 12953329809) (lf 12953329809)) (node (lf 99740291233316286277107722) (lf 909832137216704520) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429734148749317144652) (lf 7674674273965792755724) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3162451)) (node (node (lf 1400875) (lf 9150422825756193669166) (lf 1400875) (lf 1400875)) (node (lf 132506252353681) (lf 1004403883113906214) (lf 132506252353681) (lf 132506252353681)) (node (lf 1135043461982863588) (lf 127550597431332) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3539327))) (node (node (node (lf 11342585993) (lf 756683907336044560) (lf 11342585993) (lf 11342585993)) (node (lf 9076653869361651826838) (lf 131954281152576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556701) (lf 1044942878508122180) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056439) (lf 9003001997752602951730) (lf 2056439) (lf 2056439))) (node (node (lf 1515671) (lf 11274616860) (lf 1515671) (lf 1515671)) (node (lf 1581121) (lf 123151745450060) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 134153237332076) (lf 1892455) (lf 1892455)) (node (lf 3244331) (lf 9002956974950468698186) (lf 3244331) (lf 3244331))) (node (node (lf 1368103) (lf 819747496258879528) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 860288693293219852) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 8117477196528920117260) (lf 16040911023) (lf 16040911023)) (lf 3342685)) (node (node (lf 12617859212) (lf 131953073193006) (lf 12617859212) (lf 12617859212)) (node (lf 133605361377491) (lf 1098969576328912934) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440393785) (lf 8560226090190170095654) (lf 66528440393785) (lf 66528440393785)) (lf 113260637044764))) (node (node (node (lf 1155085) (lf 7084369458605781860368) (lf 1155085) (lf 1155085)) (node (lf 12953526441) (lf 8855446067257749012544) (lf 12953526441) (lf 12953526441)) (node (lf 1827031) (lf 108864469827654) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 7748569360841078079544) (lf 8658034785) (lf 8658034785))) (node (node (lf 10478164982626875817996) (lf 100060658843676) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1630403) (lf 1080981565829988436) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 936823494652854280) (lf 66528037642281) (lf 66528037642281)) (lf 3350935)) (node (node (lf 1384489) (lf 9298023796645367906344) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465358) (lf 122604942622732) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541456) (lf 114354578391076) (lf 140753663541456) (lf 140753663541456)) (lf 3309929)) (node (node (lf 62125695688745) (lf 9298276001523035996206) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 111063492804656) (lf 1761367) (lf 1761367)) (node (lf 1153058410315186360) (lf 882806686598234160) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 12215148598))))) (node (node (node (node (node (lf 90117) (lf 927843788759089210) (lf 90117) (lf 90117)) (node (lf 62126769446953) (lf 864791189114060854) (lf 62126769446953) (lf 62126769446953)) (node (lf 999917328870719638) (lf 127556167467056) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255135803) (lf 101162317971504) (lf 8255135803) (lf 8255135803))) (node (node (lf 9664831626) (lf 102264245534736) (lf 9664831626) (lf 9664831626)) (node (lf 2039993) (lf 9298276011418640646208) (lf 2039993) (lf 2039993)) (node (lf 123709890896033) (lf 936859779543466058) (lf 123709890896033) (lf 123709890896033)) (node (lf 17249050873) (lf 9002956965054864048184) (lf 17249050873) (lf 17249050873))) (node (node (lf 270363) (lf 1116994970222805020) (lf 270363) (lf 270363)) (node (lf 11953940561512599404548) (lf 1135026961187029076) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136905372803303) (lf 9002812823478508863496) (lf 136905372803303) (lf 136905372803303)) (lf 3506497)) (node (node (lf 31339370061863) (lf 123156577386536) (lf 31339370061863) (lf 31339370061863)) (node (lf 131405666967751) (lf 105014769303588) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852679219) (lf 882803388063301668) (lf 7852679219) (lf 7852679219)) (lf 3260781))) (node (node (node (lf 2483134469) (lf 1597524) (lf 2483134469) (lf 2483134469)) (node (lf 1515699) (lf 1116992771199762486) (lf 1515699) (lf 1515699)) (node (lf 121510733439131) (lf 882810542673657912) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 1044946171204288560) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 44533509398541) (lf 117657408552976) (lf 44533509398541) (lf 44533509398541)) (node (lf 102816351084699) (lf 14362001492) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 1044957723055947856) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 7674737355146901635140) (lf 3293449) (lf 3293449))) (node (node (lf 1564815) (lf 16643981340) (lf 1564815) (lf 1564815)) (node (lf 963883583311200390) (lf 860278797419986952) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7181262891) (lf 990866692060708872) (lf 7181262891) (lf 7181262891)) (lf 3244363)) (node (node (lf 89464347826477860678582280) (lf 9298275998224501112872) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 62128917192781) (lf 127556167467044) (lf 62128917192781) (lf 62128917192781)) (node (lf 13724936103172250681428) (lf 1044942872669356068) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 1080987066810892384) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 65424633258023) (lf 7896134307331279798330) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398294557) (lf 891820484734795844) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056863) (lf 7305793456577180106802) (lf 1056863) (lf 1056863))) (node (node (lf 936836693155217544) (lf 9150548910053085855760) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16980123837) (lf 138553498501216) (lf 16980123837) (lf 16980123837)) (node (lf 7047258149) (lf 120959097733212) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 8560280149878373056580) (lf 3178789) (lf 3178789))) (node (node (lf 319523) (lf 1135030259721961500) (lf 319523) (lf 319523)) (node (lf 1053962173398212802) (lf 1044940126038065160) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 7305793435686459179020) (lf 7584211023) (lf 7584211023)) (lf 3342675)) (node (node (lf 15772016811) (lf 7896071250339426730030) (lf 15772016811) (lf 15772016811)) (node (lf 1080987069898670224) (lf 909832139229970470) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712130791) (lf 1044926379994775590) (lf 16712130791) (lf 16712130791)) (lf 837759150552727568))) (node (node (node (lf 5033517067) (lf 6862972500923845558288) (lf 5033517067) (lf 5033517067)) (node (lf 66524279136297) (lf 1008911876090331200) (lf 66524279136297) (lf 66524279136297)) (node (lf 15034196186) (lf 122608700719172) (lf 15034196186) (lf 15034196186)) (node (lf 2023647) (lf 7453367412465659838520) (lf 2023647) (lf 2023647))) (node (node (lf 12416458889) (lf 1116985074618007580) (lf 12416458889) (lf 12416458889)) (node (lf 96718788228421268019740704) (lf 1080981565829988428) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 6912794663) (lf 846751500763168776) (lf 6912794663) (lf 6912794663)) (node (lf 3522863) (lf 9003002014245277368400) (lf 3522863) (lf 3522863))) (node (node (lf 100617059377319) (lf 837761894768394280) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928820162629) (lf 891789698409218060) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722695729) (lf 945832894810177548) (lf 62129722695729) (lf 62129722695729)) (lf 3490145)) (node (node (lf 91277957943850287122169870) (lf 1080959575597350958) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1089990970954113218) (lf 882798991828877354) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121032761) (lf 7231952432688632627242) (lf 8121032761) (lf 8121032761)) (lf 11275624488)))) (node (node (node (node (lf 155655) (lf 13087801408) (lf 155655) (lf 155655)) (node (lf 11216124826914795094032) (lf 9298023804341949300790) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6510272597) (lf 134148203995184) (lf 6510272597) (lf 6510272597)) (node (lf 16980598971) (lf 936852081955274800) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301985295) (lf 9297996761853464100880) (lf 5301985295) (lf 5301985295)) (node (lf 1531963) (lf 14630469708) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 1004423676739420234) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018097) (lf 8117450201319434911804) (lf 17249018097) (lf 17249018097))) (node (node (lf 778267) (lf 981890277923356700) (lf 778267) (lf 778267)) (node (lf 15302435010) (lf 9150593984532266614870) (lf 15302435010) (lf 15302435010)) (node (lf 132506789388457) (lf 7231970428395444469768) (lf 132506789388457) (lf 132506789388457)) (lf 3195205)) (node (node (lf 57728185999399) (lf 1008898681950797864) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092566125297862) (lf 105015977410596) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662547) (lf 936849882931986468) (lf 16443662547) (lf 16443662547)) (lf 3482023))) (node (node (node (lf 2617319431) (lf 15033983072) (lf 2617319431) (lf 2617319431)) (node (lf 2007219) (lf 864793388674187322) (lf 2007219) (lf 2007219)) (node (lf 138003407855819) (lf 936853738202202168) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245789) (lf 1044949469739221040) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 82209907429036952849072140) (lf 136349106503696) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9224227824150619963546) (lf 16643981396) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892547) (lf 990907373118521426) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 7748542345840383574084) (lf 3375377) (lf 3375377))) (node (node (lf 6509830173) (lf 119852807847964) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 74773166424072) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 909804095509233676) (lf 16846250155) (lf 16846250155)) (lf 3457359)) (node (node (lf 128105521160329) (lf 8855256906177794457646) (lf 128105521160329) (lf 128105521160329)) (node (lf 12396716473473078771788) (lf 134153237332004) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 139104933028083) (lf 1044946171204288548) (lf 139104933028083) (lf 139104933028083)) (lf 3506557))) (node (node (node (lf 9740061023700435124228) (lf 79169937702928) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 93696104730989123407757334) (lf 9298276008120105762874) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555767885) (lf 1004413780731969604) (lf 53332555767885) (lf 53332555767885)) (node (lf 974959) (lf 8117450195821876772914) (lf 974959) (lf 974959))) (node (node (lf 1237127) (lf 9298167898639304491024) (lf 1237127) (lf 1237127)) (node (lf 516155) (lf 113255335444556) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 1099000919389798492) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 9003056050843736145988) (lf 3309861) (lf 3309861))) (node (node (lf 1400995) (lf 7084333443002902364200) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 1098953083654496264) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 8117450174931155845132) (lf 16175194347) (lf 16175194347)) (lf 3293529)) (node (node (lf 102816082649227) (lf 9298023799943902789678) (lf 102816082649227) (lf 102816082649227)) (node (lf 63228026216531) (lf 1004418176765280294) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880247) (lf 7674674288259443916838) (lf 16577880247) (lf 16577880247)) (lf 1008895936393117712))) (node (node (node (lf 13624254603) (lf 783705505637187600) (lf 13624254603) (lf 13624254603)) (node (lf 12416639145) (lf 7896134310629814681664) (lf 12416639145) (lf 12416639145)) (node (lf 1826911) (lf 1004417079401119814) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 8560172056890246201400) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107144219) (lf 95662612267036) (lf 6107144219) (lf 6107144219)) (node (lf 1153027620231151776) (lf 1135030259721961548) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15638257831) (lf 747672308155727880) (lf 15638257831) (lf 15638257831)) (node (lf 3227955) (lf 1044956067077619804) (lf 3227955) (lf 3227955))) (node (node (lf 127005875314855) (lf 9297996775047603634216) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928820162573) (lf 945860934504169484) (lf 59928820162573) (lf 59928820162573)) (node (lf 111225898279995991998988336) (lf 882796790993436708) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3195235)) (node (node (lf 855780147877691534) (lf 8855401021365870575662) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995625029) (lf 1098983323848310826) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956283625) (lf 7674728333653995716650) (lf 141303956283625) (lf 141303956283625)) (lf 1080971124227833896)))) (node (node (node (node (lf 1335431) (lf 1080969474624847936) (lf 1335431) (lf 1335431)) (node (lf 63225878437907) (lf 117659958689846) (lf 63225878437907) (lf 63225878437907)) (node (lf 1549304248956272724) (lf 1004410480989077554) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16846250171) (lf 936856480001851440) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892722831) (lf 7896071233846752313360) (lf 13892722831) (lf 13892722831)) (node (lf 94902964506261946789871642) (lf 16912449612) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 942181) (lf 111063493083210) (lf 942181) (lf 942181)) (node (lf 17248952513) (lf 7748524327043827548220) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319063) (lf 1135012667535654940) (lf 1319063) (lf 1319063)) (node (lf 12027736550504854511682) (lf 9298276023513268551766) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9150666052579048063144) (lf 846751503984590856) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342661)) (node (node (lf 57727649128485) (lf 1080956277062533160) (lf 57727649128485) (lf 57727649128485)) (node (lf 8781650092016033906830) (lf 122608834625572) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 882808885621522468) (lf 16846315731) (lf 16846315731)) (lf 3228021))) (node (node (node (lf 10134560903) (lf 16913031292) (lf 10134560903) (lf 10134560903)) (node (lf 2007229) (lf 9298023806540972556346) (lf 2007229) (lf 2007229)) (node (lf 9224371956933029609626) (lf 1098983324787834936) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224522429) (lf 1098993765584617520) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 114908697059465) (lf 8043708236831480463376) (lf 114908697059465) (lf 114908697059465)) (node (lf 68723839311931) (lf 131955757547606) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 1044957723190165586) (lf 1925283) (lf 1925283)) (node (lf 3522833) (lf 8117504248913009967172) (lf 3522833) (lf 3522833))) (node (node (lf 1319057) (lf 981897974504865820) (lf 1319057) (lf 1319057)) (node (lf 99740291233317385855918146) (lf 882780300131205128) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68726792478797) (lf 9002812825677532119052) (lf 68726792478797) (lf 68726792478797)) (lf 3244369)) (node (node (lf 1044936279962468488) (lf 837765193840148526) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 132506252353743) (lf 122606686961702) (lf 132506252353743) (lf 132506252353743)) (node (lf 16980582645) (lf 1098993765584617508) (lf 16980582645) (lf 16980582645)) (lf 3408255))) (node (node (node (lf 9731907719) (lf 6420223621556246741008) (lf 9731907719) (lf 9731907719)) (node (lf 7010591510958326464662) (lf 117660629778496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555702301) (lf 1004418178778546244) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105583) (lf 9002920932959310135346) (lf 2105583) (lf 2105583))) (node (node (lf 14429642887) (lf 783718697226534940) (lf 14429642887) (lf 14429642887)) (node (lf 1564859) (lf 1135020364117164108) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 1099005865245966440) (lf 15638241477) (lf 15638241477)) (node (lf 3424553) (lf 8117504252211544850506) (lf 3424553) (lf 3424553))) (node (node (lf 10773348921001831055364) (lf 8264925063722461151272) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388921869) (lf 747674510333100044) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943823) (lf 891789699281633292) (lf 16040943823) (lf 16040943823)) (lf 3178845)) (node (node (lf 1540266) (lf 117659421818926) (lf 1540266) (lf 1540266)) (node (lf 102158438002440724053245970) (lf 105014501408806) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9150697582724241866934) (lf 7674728331454972461094) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1116999919636250640))) (node (node (node (lf 13624369291) (lf 9150368766067990708240) (lf 13624369291) (lf 13624369291)) (node (lf 136902151184567) (lf 1135012667535818816) (lf 136902151184567) (lf 136902151184567)) (node (lf 778319) (lf 1004423676470984774) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 7674755362948341383224) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698373275) (lf 1135002771930857500) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 9150548944137946316878) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 828737101985349640) (lf 16577781927) (lf 16577781927)) (lf 3391803)) (node (node (lf 8486285992611741450374) (lf 8265006128515753967656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59929625468941) (lf 1044940126306500620) (lf 59929625468941) (lf 59929625468941)) (node (lf 1153054011731804368) (lf 101158828245028) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3178857)) (node (node (lf 8781505959233624260750) (lf 9298167915131978907694) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852499029) (lf 107758515421232) (lf 7852499029) (lf 7852499029)) (node (lf 9445854497302812360888) (lf 936846584397054000) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1008913530592428078)))) (node (node (node (node (lf 106663500660870) (lf 1135012667535679552) (lf 106663500660870) (lf 106663500660870)) (node (lf 12550856883) (lf 138550679928886) (lf 12550856883) (lf 12550856883)) (node (lf 51133398278219) (lf 1044957721042681906) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 1098986069003108400) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892706439) (lf 9298023783451228373008) (lf 13892706439) (lf 13892706439)) (node (lf 103916399648939) (lf 123159127523406) (lf 103916399648939) (lf 103916399648939)) (node (lf 106994141370981130044981282) (lf 1099000918181838922) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 8560280145480326545468) (lf 3187075) (lf 3187075))) (node (node (lf 1269903) (lf 14362001436) (lf 1269903) (lf 1269903)) (node (lf 98531217821735768159698950) (lf 120959097626716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664621449384) (lf 8117477194329896861704) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3293511)) (node (node (lf 31339370061833) (lf 8855446054063609479208) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535523155985) (lf 115461539381284) (lf 44535523155985) (lf 44535523155985)) (node (lf 66528306159701) (lf 103361341259812) (lf 66528306159701) (lf 66528306159701)) (lf 3252619))) (node (node (node (lf 13355835527) (lf 1008919577168183374) (lf 13355835527) (lf 13355835527)) (node (lf 31339772796951) (lf 136351925076026) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332555817037) (lf 990895278490615868) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153060609606779068) (lf 134148204101680) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 720655664502898824) (lf 1008885487811330064) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1548475) (lf 136354072559706) (lf 1548475) (lf 1548475)) (node (lf 1876069) (lf 1098993770618060882) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 8117513256112264724548) (lf 3490077) (lf 3490077))) (node (node (lf 15100813457) (lf 138546787287068) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385788735498) (lf 909801897895477256) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314408012) (lf 7748461250260765179916) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3195219)) (node (node (lf 10994736874783047434250) (lf 9297996778346138517550) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131956429430990) (lf 860290894061338662) (lf 131956429430990) (lf 131956429430990)) (node (lf 8121147479) (lf 134148204101668) (lf 8121147479) (lf 8121147479)) (lf 89619861569552))) (node (node (node (lf 92368641532038) (lf 756683907872915472) (lf 92368641532038) (lf 92368641532038)) (node (lf 9076653868811560468630) (lf 136352327729216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718491165) (lf 1044942872669577284) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056431) (lf 9003056040948131495986) (lf 2056431) (lf 2056431))) (node (node (lf 12416376969) (lf 92364077334556) (lf 12416376969) (lf 12416376969)) (node (lf 35738222010417) (lf 136347495596108) (lf 35738222010417) (lf 35738222010417)) (node (lf 7449944167) (lf 134148204101727) (lf 7449944167) (lf 7449944167)) (node (lf 3326251) (lf 990902975944425546) (lf 3326251) (lf 3326251))) (node (node (lf 30239724216359) (lf 819747496795750440) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625469003) (lf 828739303625916428) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040714415) (lf 8560199054298754662412) (lf 16040714415) (lf 16040714415)) (lf 3318163)) (node (node (lf 1540236) (lf 136351119769646) (lf 1540236) (lf 1540236)) (node (lf 1089990970954113218) (lf 1099000915765919782) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 70926621122617) (lf 8560280133385698639910) (lf 70926621122617) (lf 70926621122617)) (lf 878297596123529256))) (node (node (node (lf 42333143965709) (lf 100065222246416) (lf 42333143965709) (lf 42333143965709)) (node (lf 1581241) (lf 9150593972437638709312) (lf 1581241) (lf 1581241)) (node (lf 1827023) (lf 122608834936902) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 8560226100085774745656) (lf 8658034753) (lf 8658034753))) (node (node (lf 10478164998020239958042) (lf 100061195714588) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1663171) (lf 1117010363385823316) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487820840) (lf 990866690986606600) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3375425)) (node (node (lf 26940786663461) (lf 11274911784) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364644900102929432590) (lf 1098983321835044876) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011731804368) (lf 120952453464100) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3342697)) (node (node (lf 35737416622097) (lf 102266795671606) (lf 35737416622097) (lf 35737416622097)) (node (lf 5839151175) (lf 114355585286192) (lf 5839151175) (lf 5839151175)) (node (lf 1153058410180968632) (lf 891813885987192880) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 927841589735833654))))) (node (node (node (node (node (lf 155653) (lf 1008908582051905594) (lf 155653) (lf 155653)) (node (lf 62125695639569) (lf 864791189650931766) (lf 62125695639569) (lf 62125695639569)) (node (lf 1108007568553951382) (lf 12818677808) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599027) (lf 1098979471933243440) (lf 16980599027) (lf 16980599027))) (node (node (lf 1171471) (lf 7600896307069098344464) (lf 1171471) (lf 1171471)) (node (lf 12953526441) (lf 13825065036) (lf 12953526441) (lf 12953526441)) (node (lf 141302345474209) (lf 1004417079669555274) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249050865) (lf 990893080339775544) (lf 17249050865) (lf 17249050865))) (node (node (lf 270351) (lf 12885426204) (lf 270351) (lf 270351)) (node (lf 11953940565910645915652) (lf 1135030259721961556) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789404841) (lf 7231952413996934955016) (lf 132506789404841) (lf 132506789404841)) (lf 3522881)) (node (node (lf 26940786663433) (lf 131952670539816) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405532717255) (lf 12818186276) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 1098976173398310948) (lf 7718199347) (lf 7718199347)) (lf 3309933))) (node (node (node (lf 4630618117) (lf 14362894422) (lf 4630618117) (lf 4630618117)) (node (lf 16443187379) (lf 8265105215404137693238) (lf 16443187379) (lf 16443187379)) (node (lf 138003542139083) (lf 882806688410271800) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 111057922768944) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 82208726765350394861289480) (lf 119856431841296) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 138001260044443) (lf 14630469716) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876131) (lf 114356457824336) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 8560181070686570725444) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627507527822) (lf 16912449564) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035941177349128326) (lf 1004393985495842824) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943819) (lf 828739301008506892) (lf 16040943819) (lf 16040943819)) (lf 3342667)) (node (node (lf 101716168335497) (lf 7084369475098456277038) (lf 101716168335497) (lf 101716168335497)) (node (lf 53331750395921) (lf 127550328922148) (lf 53331750395921) (lf 53331750395921)) (node (lf 13724918087124272316500) (lf 107759387836452) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3375485))) (node (node (node (lf 1122313) (lf 837748699420655632) (lf 1122313) (lf 1122313)) (node (lf 93694038668630720082395158) (lf 1116994970223018042) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718605901) (lf 1004411581708681284) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007735) (lf 7453367409167124955186) (lf 1007735) (lf 1007735))) (node (node (lf 3422773267) (lf 9298122862643030704144) (lf 3422773267) (lf 3422773267)) (node (lf 2072765) (lf 136355548954736) (lf 2072765) (lf 2072765)) (node (lf 7852630117) (lf 120953527591004) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 990899677409542212) (lf 3195173) (lf 3195173))) (node (node (lf 352291) (lf 1135043453861691420) (lf 352291) (lf 352291)) (node (lf 981897982089117834) (lf 105012488142856) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210991) (lf 7453367388276404027404) (lf 7584210991) (lf 7584210991)) (lf 3178841)) (node (node (lf 12550758539) (lf 8265006131814288850990) (lf 12550758539) (lf 12550758539)) (node (lf 131956429430928) (lf 1004413778718703654) (lf 131956429430928) (lf 131956429430928)) (node (lf 16712130775) (lf 7231925408891845099558) (lf 16712130775) (lf 16712130775)) (lf 864780748316999696))) (node (node (node (lf 9597722763) (lf 7084333429808762830864) (lf 9597722763) (lf 9597722763)) (node (lf 66524816023593) (lf 1080969471202000960) (lf 66524816023593) (lf 66524816023593)) (node (lf 138553499295962) (lf 1098986074036666436) (lf 138553499295962) (lf 138553499295962)) (node (lf 2023615) (lf 7674728341350577111096) (lf 2023615) (lf 2023615))) (node (node (lf 101165808402568) (lf 1134999473395925020) (lf 101165808402568) (lf 101165808402568)) (node (lf 869299194305118368) (lf 1117010363385823308) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040927463) (lf 936823494652755976) (lf 16040927463) (lf 16040927463)) (node (lf 3211569) (lf 9003056057440805912656) (lf 3211569) (lf 3211569))) (node (node (lf 96218610196615) (lf 837761895305265192) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535388872717) (lf 1004411577950584844) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722499121) (lf 990868891083964428) (lf 62129722499121) (lf 62129722499121)) (lf 3514795)) (node (node (lf 91277957943850287122137102) (lf 1135002771931103278) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6241820755) (lf 891817740988891178) (lf 6241820755) (lf 6241820755)) (node (lf 113643749955258445950943288) (lf 7453313361573549899818) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 13087604776)))) (node (node (node (node (lf 155659) (lf 927847087293972544) (lf 155659) (lf 155659)) (node (lf 11216124835161333628944) (lf 12214435894) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 8120885333) (lf 860288695843356722) (lf 8120885333) (lf 8120885333)) (node (lf 16846315739) (lf 1044938474622779440) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731956875) (lf 105562780467216) (lf 9731956875) (lf 9731956875)) (node (lf 33539064487979) (lf 15033172044) (lf 33539064487979) (lf 33539064487979)) (node (lf 1153045214564843680) (lf 1044946177043005514) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 17249018081) (lf 8560172059089269456956) (lf 17249018081) (lf 17249018081))) (node (node (lf 188431) (lf 1008911876090232860) (lf 188431) (lf 188431)) (node (lf 15302435010) (lf 9298167937122211463254) (lf 15302435010) (lf 15302435010)) (node (lf 136904835899561) (lf 7748479262460251439112) (lf 136904835899561) (lf 136904835899561)) (lf 3227973)) (node (node (lf 57727112241161) (lf 1080956277062467624) (lf 57727112241161) (lf 57727112241161)) (node (lf 8191291231262545068174) (lf 107764957872164) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662515) (lf 990893079265738788) (lf 16443662515) (lf 16443662515)) (lf 3506545))) (node (node (node (lf 4764803079) (lf 16107462768) (lf 4764803079) (lf 4764803079)) (node (lf 1548473) (lf 8265006138411358617658) (lf 1548473) (lf 1548473)) (node (lf 120410684874907) (lf 945860937456959544) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245757) (lf 114356457701424) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 82209907429036952849072136) (lf 138548129792016) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9224227823600260169882) (lf 16912449620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 1004423677276291154) (lf 1892515) (lf 1892515)) (node (lf 3408145) (lf 8117477227315245695044) (lf 3408145) (lf 3408145))) (node (node (lf 4362346513) (lf 123151745384476) (lf 4362346513) (lf 4362346513)) (node (lf 50033081294923) (lf 860285394489851912) (lf 50033081294923) (lf 50033081294923)) (node (lf 15772246187) (lf 936825693676109836) (lf 15772246187) (lf 15772246187)) (lf 3490127)) (node (node (lf 101166412513416) (lf 7084387489496965791790) (lf 101166412513416) (lf 101166412513416)) (node (lf 12396644407632502292496) (lf 134148203995172) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712114419) (lf 111057922768932) (lf 16712114419) (lf 16712114419)) (lf 3539325))) (node (node (node (lf 1188972292462395396) (lf 1008885487810871312) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 101717107957927) (lf 12885524544) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057749) (lf 936856487451033668) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138689183988937637950) (lf 8560172053591711318066) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1499287) (lf 9150666003643397701648) (lf 1499287) (lf 1499287)) (node (lf 516151) (lf 981897974504865868) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 127556167499880) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 1098986069003436100) (lf 3326245) (lf 3326245))) (node (node (lf 1466531) (lf 95668786282536) (lf 1466531) (lf 1466531)) (node (lf 44535388921925) (lf 105012755988492) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194343) (lf 8560172032700990390284) (lf 16175194343) (lf 16175194343)) (lf 3342681)) (node (node (lf 8633913991695749628042) (lf 11677564974) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033618214931) (lf 990896932522786854) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781975) (lf 8560118003799113007142) (lf 16577781975) (lf 16577781975)) (lf 1008913528579162128))) (node (node (node (lf 11476787339) (lf 7895990169053459496976) (lf 11476787339) (lf 11476787339)) (node (lf 1515703) (lf 8265069192104676802624) (lf 1515703) (lf 1515703)) (node (lf 794719) (lf 945864786217418822) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 882806689282687032) (lf 2105473) (lf 2105473))) (node (node (lf 6107389979) (lf 1008901980485435420) (lf 6107389979) (lf 6107389979)) (node (lf 1153027620231119008) (lf 963883575726997582) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911047) (lf 6789149491433807593480) (lf 16040911047) (lf 16040911047)) (lf 3424567)) (node (node (lf 100617059360903) (lf 105564391079976) (lf 100617059360903) (lf 100617059360903)) (node (lf 59929625468997) (lf 945832893937762316) (lf 59929625468997) (lf 59929625468997)) (node (lf 111225898279995991730552880) (lf 936839987327189028) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3260771)) (node (node (lf 1071961176664260774) (lf 8265123225404600696878) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045651) (lf 105015306240048) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641238713) (lf 8560172049193664806954) (lf 136905641238713) (lf 136905641238713)) (lf 1116985077504344104)))) (node (node (node (node (lf 1597575) (lf 1080971125838446656) (lf 1597575) (lf 1597575)) (node (lf 11289920815357227327522) (lf 123157516910646) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 189122443133012) (lf 891817741525762098) (lf 189122443133012) (lf 189122443133012)) (node (lf 16846119099) (lf 945863679390810160) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745222795) (lf 8265006115321614434320) (lf 11745222795) (lf 11745222795)) (node (lf 94905178124558541550665770) (lf 13825114190) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876647) (lf 111057922941002) (lf 876647) (lf 876647)) (node (lf 17248821441) (lf 8117477222917199183932) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319055) (lf 622620) (lf 1319055) (lf 1319055)) (node (lf 12027664488512300269574) (lf 12818571300) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1080992019110461608) (lf 7674728314962298044424) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3162439)) (node (node (lf 31338833158153) (lf 1116985074618368040) (lf 31338833158153) (lf 31338833158153)) (node (lf 1712209) (lf 111063492804644) (lf 1712209) (lf 1712209)) (node (lf 16846315699) (lf 945859281344233508) (lf 16846315699) (lf 16846315699)) (lf 3277173))) (node (node (node (lf 11208302727) (lf 5637767203) (lf 11208302727) (lf 11208302727)) (node (lf 134153036562610) (lf 12482871354) (lf 134153036562610) (lf 134153036562610)) (node (lf 9224371956382669815962) (lf 882810542942093372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664395965) (lf 120953527566384) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 114908697043081) (lf 8265069165716397735952) (lf 114908697043081) (lf 114908697043081)) (node (lf 68723570860061) (lf 136353804124246) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 115461539594322) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 8560226106682844512324) (lf 3375389) (lf 3375389))) (node (node (lf 1581217) (lf 119852807913500) (lf 1581217) (lf 1581217)) (node (lf 99739700883462732043010058) (lf 891817738707189768) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727060930637) (lf 7231952416195958210572) (lf 68727060930637) (lf 68727060930637)) (lf 3293521)) (node (node (lf 1044936279962468488) (lf 8264979110216524578862) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 123709085573265) (lf 860285396503117862) (lf 123709085573265) (lf 123709085573265)) (node (lf 16712114405) (lf 1044956066809085988) (lf 16712114405) (lf 16712114405)) (lf 3473791))) (node (node (node (lf 92918464454791) (lf 7084306408210998558736) (lf 92918464454791) (lf 92918464454791)) (node (lf 9076653869361651925158) (lf 119859653066816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057693) (lf 990899676537126980) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105567) (lf 9002947954557074407474) (lf 2105567) (lf 2105567))) (node (node (lf 14429905047) (lf 837761893560287260) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 117653516222540) (lf 1564855) (lf 1564855)) (node (lf 16443547845) (lf 1099005860212703327) (lf 16443547845) (lf 16443547845)) (node (lf 3162411) (lf 936859780415881290) (lf 3162411) (lf 3162411))) (node (node (lf 10773348921001831055364) (lf 8855220874082240544808) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51132458688581) (lf 1004393985764278284) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943791) (lf 7674755338759085572108) (lf 16040943791) (lf 16040943791)) (lf 3244381)) (node (node (lf 1392780) (lf 119858445107246) (lf 1392780) (lf 1392780)) (node (lf 102158438020455122562727954) (lf 122606687453222) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2039929) (lf 8560172046994641551398) (lf 2039929) (lf 2039929)) (lf 1134996725959720976))) (node (node (node (lf 13624500363) (lf 9297942718657935556624) (lf 13624500363) (lf 13624500363)) (node (lf 12416639145) (lf 8265105220901695832128) (lf 12416639145) (lf 12416639145)) (node (lf 1843423) (lf 1044943978019749958) (lf 1843423) (lf 1843423)) (node (lf 8658067521) (lf 8560199078488010473528) (lf 8658067521) (lf 8658067521))) (node (node (lf 119859250946186) (lf 864791188308672540) (lf 119859250946186) (lf 119859250946186)) (node (lf 680003) (lf 9298122896727891165262) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 846751500763267080) (lf 15503777959) (lf 15503777959)) (lf 3473723)) (node (node (lf 8486322021408760414342) (lf 8855301938875533361192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1695823) (lf 1044912086343999500) (lf 1695823) (lf 1695823)) (node (lf 140753663541480) (lf 103358119936036) (lf 140753663541480) (lf 140753663541480)) (lf 3211625)) (node (node (lf 35737416622121) (lf 9150666020136072118318) (lf 35737416622121) (lf 35737416622121)) (node (lf 7852433477) (lf 108864469516336) (lf 7852433477) (lf 7852433477)) (node (lf 1153058410315284664) (lf 1098976173398310960) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1080971124630487086)))) (node (node (node (node (lf 872488965) (lf 1335372) (lf 872488965) (lf 872488965)) (node (lf 16308953267) (lf 1116992771199696950) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825608357357895706) (lf 105015306715186) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366077) (lf 936857579513495600) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13892968591) (lf 9664299024) (lf 13892968591) (lf 13892968591)) (node (lf 103916399648923) (lf 131955220676686) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 945870277333106768) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 990895279363031100) (lf 3219847) (lf 3219847))) (node (node (lf 1564827) (lf 14630469660) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 12818677855) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 8560199052099731406856) (lf 1925227) (lf 1925227)) (lf 3342663)) (node (node (lf 57728186064937) (lf 9150593959243499175976) (lf 57728186064937) (lf 57728186064937)) (node (lf 62128917192783) (lf 120959097602084) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727597867093) (lf 909834881834975268) (lf 68727597867093) (lf 68727597867093)) (lf 3424633))) (node (node (node (lf 11208417415) (lf 1080977171206242382) (lf 11208417415) (lf 11208417415)) (node (lf 65424767508531) (lf 138550948364346) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725987057755) (lf 1044940129527726140) (lf 68725987057755) (lf 68725987057755)) (node (lf 1139548161054572732) (lf 7231952437086679138354) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 936828446616682632) (lf 1116971880478834704) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16980091067) (lf 138553095848026) (lf 16980091067) (lf 16980091067)) (node (lf 7315726437) (lf 1098993765584724050) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 8560235113882099269700) (lf 3522845) (lf 3522845))) (node (node (lf 15101075617) (lf 1008923970718318620) (lf 15101075617) (lf 15101075617)) (node (lf 129207314800843) (lf 945860934235734024) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788191944845590604) (lf 8117396131735627300876) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3227987)) (node (node (lf 10994736881380117200906) (lf 105564793733166) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123159329751184) (lf 882810541465698342) (lf 123159329751184) (lf 123159329751184)) (node (lf 8121147447) (lf 828753594659766310) (lf 8121147447) (lf 8121147447)) (lf 756694357259911184))) (node (node (node (lf 1138699) (lf 8855193839290336739344) (lf 1138699) (lf 1138699)) (node (lf 1515577) (lf 138551351017536) (lf 1515577) (lf 1515577)) (node (lf 105181121531399715726983244) (lf 1044957722250641476) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056415) (lf 1098976173398786098) (lf 2056415) (lf 2056415))) (node (node (lf 1319049) (lf 92364614205468) (lf 1319049) (lf 1319049)) (node (lf 96718788228421268288241712) (lf 138546787287116) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7986815079) (lf 747672307484622856) (lf 7986815079) (lf 7986815079)) (node (lf 3359023) (lf 1044946171472969802) (lf 3359023) (lf 3359023))) (node (node (lf 56628540203047) (lf 8264961092519480180776) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458688525) (lf 882810539720867852) (lf 51132458688525) (lf 51132458688525)) (node (lf 8855513644349823500462) (lf 909804097791148044) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375457)) (node (node (lf 1433647) (lf 138550143057966) (lf 1433647) (lf 1433647)) (node (lf 119861130453186) (lf 105014769352746) (lf 119861130453186) (lf 119861130453186)) (node (lf 8121131113) (lf 936842186350526506) (lf 8121131113) (lf 8121131113)) (lf 819747502097350696))) (node (node (node (lf 9887797105876965343236) (lf 8855256889685120040976) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16711688377) (lf 9298167925027583557696) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 1098987173548294214) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 936849884811231288) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663781805736280076) (lf 12482723868) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 1135024762163740756) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040680) (lf 1044909887320358920) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3408193)) (node (node (lf 31338833174565) (lf 113260972589096) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912858300615) (lf 1098955282677751820) (lf 114912858300615) (lf 114912858300615)) (node (lf 140753663492304) (lf 127550328537124) (lf 140753663492304) (lf 140753663492304)) (lf 3178861)) (node (node (lf 62126769446959) (lf 837769591349788726) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804116164807) (lf 115461539381296) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 909828284765110320) (lf 2056315) (lf 2056315)) (lf 1008906383028650038))))) (node (node (node (node (node (lf 548869) (lf 1080966176089964602) (lf 548869) (lf 548869)) (node (lf 62126769446929) (lf 8265006136212335362102) (lf 62126769446929) (lf 62126769446929)) (node (lf 1108007568553853078) (lf 7248535600) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599019) (lf 882808885621522480) (lf 16980599019) (lf 16980599019))) (node (node (lf 3154255887) (lf 8264979093723850162192) (lf 3154255887) (lf 3154255887)) (node (lf 16711688377) (lf 688204) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564942032) (lf 1004418179181199434) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17249050849) (lf 1044936275868319800) (lf 17249050849) (lf 17249050849))) (node (node (lf 778273) (lf 105558217064476) (lf 778273) (lf 778273)) (node (lf 97926681115943859833552900) (lf 8265123247394833252438) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136904835915945) (lf 8560117987306438590472) (lf 136904835915945) (lf 136904835915945)) (lf 3547567)) (node (node (lf 57727649128487) (lf 136350717116456) (lf 57727649128487) (lf 57727649128487)) (node (lf 113813078204559) (lf 105015306240036) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 882806686598234148) (lf 16577896691) (lf 16577896691)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 14631329882) (lf 4630814725) (lf 4630814725)) (node (lf 1548467) (lf 105565599039546) (lf 1548467) (lf 1548467)) (node (lf 121510733373595) (lf 1004411580903374904) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852565098911132447113276) (lf 945870276460675120) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 82209907356971112272592904) (lf 123154966773776) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9224227824150620029098) (lf 15033172052) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 122609506025552) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 891820485607211076) (lf 3293453) (lf 3293453))) (node (node (lf 2214830097) (lf 5637767196) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575395639430) (lf 860280996443275272) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 828739301008605196) (lf 16040943787) (lf 16040943787)) (lf 3359055)) (node (node (lf 128105521160359) (lf 100067235512366) (lf 128105521160359) (lf 128105521160359)) (node (lf 62127843418129) (lf 12818677796) (lf 62127843418129) (lf 62127843418129)) (node (lf 13724936101522781798484) (lf 1098986069003108388) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3391869))) (node (node (node (lf 9740061023700435124228) (lf 864770297587531792) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 93696104730989123407855654) (lf 1135009369000935482) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398229021) (lf 909834889686761540) (lf 51133398229021) (lf 51133398229021)) (node (lf 1007727) (lf 7674728338052042227762) (lf 1007727) (lf 1007727))) (node (node (lf 5570453523) (lf 8855446040869469945872) (lf 5570453523) (lf 5570453523)) (node (lf 1564735) (lf 138554572243056) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 122610311331932) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 9003002007648207601732) (lf 3227941) (lf 3227941))) (node (node (lf 417827) (lf 6715398561528040243240) (lf 417827) (lf 417827)) (node (lf 1053955576127045770) (lf 74774039224328) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449927727) (lf 7674728317161321299980) (lf 7449927727) (lf 7449927727)) (lf 3211609)) (node (node (lf 15772115115) (lf 8855301942174068244526) (lf 15772115115) (lf 15772115115)) (node (lf 1728595) (lf 936853736994242598) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 9002812839971183280166) (lf 16712130743) (lf 16712130743)) (lf 878307490117713936))) (node (node (node (lf 10403029131) (lf 95667175669776) (lf 10403029131) (lf 10403029131)) (node (lf 1405189058262908968) (lf 1116998268757835840) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 16913244378) (lf 1098986069003329604) (lf 16913244378) (lf 16913244378)) (node (lf 1958111) (lf 7748515317645549535288) (lf 1958111) (lf 1958111))) (node (node (lf 1269787) (lf 864786790262095900) (lf 1269787) (lf 1269787)) (node (lf 1153027620231151800) (lf 1135024762163740748) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 990866690986508296) (lf 16577798375) (lf 16577798375)) (node (lf 3244337) (lf 1098992666073202768) (lf 3244337) (lf 3244337))) (node (node (lf 127005338443943) (lf 8264979106917989695528) (lf 127005338443943) (lf 127005338443943)) (node (lf 59929625501773) (lf 909804096918732812) (lf 59929625501773) (lf 59929625501773)) (node (lf 62129454063665) (lf 91262686642212) (lf 62129454063665) (lf 62129454063665)) (lf 3539297)) (node (node (lf 91277957943849737030778894) (lf 8265069182209072152622) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5704933445) (lf 909832139498405930) (lf 5704933445) (lf 5704933445)) (node (lf 136905775554793) (lf 7674674290458467172394) (lf 136905775554793) (lf 136905775554793)) (lf 92369916166184)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008911880586788928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466419) (lf 113261912113206) (lf 1466419) (lf 1466419)) (node (lf 8120967255) (lf 882810542271004722) (lf 8120967255) (lf 8120967255)) (node (lf 16846315707) (lf 103361341259824) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956871) (lf 864770298393133072) (lf 9731956871) (lf 9731956871)) (node (lf 32439015923739) (lf 16107044940) (lf 32439015923739) (lf 32439015923739)) (node (lf 843877) (lf 1044946171204460618) (lf 843877) (lf 843877)) (node (lf 17249018049) (lf 882808888305942588) (lf 17249018049) (lf 17249018049))) (node (node (lf 86441664369572614215221262) (lf 1080969471201902620) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 9150666042126304673878) (lf 1630279) (lf 1630279)) (node (lf 136905372803241) (lf 8117414143935113560072) (lf 136905372803241) (lf 136905372803241)) (lf 3260741)) (node (node (lf 31339370061861) (lf 1116985074618302504) (lf 31339370061861) (lf 31339370061861)) (node (lf 8781650092566125297806) (lf 107758515421220) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880275) (lf 1044936275599491108) (lf 16577880275) (lf 16577880275)) (lf 3539313))) (node (node (node (lf 4765048839) (lf 16107724912) (lf 4765048839) (lf 4765048839)) (node (lf 16443220153) (lf 8855301948771138011194) (lf 16443220153) (lf 16443220153)) (node (lf 9224371956933029675210) (lf 1044940129259290680) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067049149) (lf 1098992666072973360) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 82209907429036952849055752) (lf 1008885487811264528) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1548349) (lf 119861129461846) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 1044950575089516626) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 8560199085085080240196) (lf 3457297) (lf 3457297))) (node (node (lf 6509830161) (lf 138546787221532) (lf 6509830161) (lf 6509830161)) (node (lf 58829174317131) (lf 860288693024784392) (lf 58829174317131) (lf 58829174317131)) (node (lf 1126030764498567338) (lf 990868890009862156) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3178833)) (node (node (lf 127555698237606) (lf 102266258800686) (lf 127555698237606) (lf 127555698237606)) (node (lf 12396716465226540220432) (lf 860280998456541222) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16980549875) (lf 990906273405468708) (lf 16980549875) (lf 16980549875)) (lf 3359103))) (node (node (node (lf 1188972292932182022) (lf 1116971880478375952) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 101717107859607) (lf 113262583201856) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555767837) (lf 936856481008582724) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105595) (lf 9002893911361545863218) (lf 2105595) (lf 2105595))) (node (node (lf 1761431) (lf 9298239956233342550032) (lf 1761431) (lf 1761431)) (node (lf 516143) (lf 1008919572671742028) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 127550597431391) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 8560199086184591867974) (lf 3162407) (lf 3162407))) (node (node (lf 1315073083908046852) (lf 783718699239850024) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 51132727140427) (lf 76972189581324) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175194319) (lf 882782500026875916) (lf 16175194319) (lf 16175194319)) (lf 3359067)) (node (node (lf 12684976269) (lf 113261375242286) (lf 12684976269) (lf 12684976269)) (node (lf 102158438020456222141603906) (lf 1004423674323501094) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781943) (lf 828753598149492774) (lf 16577781943) (lf 16577781943)) (lf 1080953530431176720))) (node (node (node (lf 13624270987) (lf 8264925050528321617936) (lf 13624270987) (lf 13624270987)) (node (lf 16711622839) (lf 1080969471202066496) (lf 16711622839) (lf 16711622839)) (node (lf 778331) (lf 945864779774967878) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 9002893914660080746552) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627467) (lf 1080959575597105180) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 8265105228598277226574) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 8117315064743311228936) (lf 16040911015) (lf 16040911015)) (lf 3277113)) (node (node (lf 6715398561535624495238) (lf 864783492532666408) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 51132458639373) (lf 990868890211549196) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507192074449) (lf 990883183660941348) (lf 132507192074449) (lf 132507192074449)) (lf 3309923)) (node (node (lf 1071961176664260750) (lf 8855446057362144362542) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158341) (lf 105015708942384) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956185273) (lf 8560199070791429079082) (lf 141303956185273) (lf 141303956185273)) (lf 878307492130979886)))) (node (node (node (node (lf 1335435) (lf 1116998271643877440) (lf 1335435) (lf 1335435)) (node (lf 11289920813158002606098) (lf 131953610063926) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 189124053827670) (lf 936853737799548978) (lf 189124053827670) (lf 189124053827670)) (node (lf 9298289549712696230074) (lf 990899676335603760) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892706443) (lf 8855301925681393827856) (lf 13892706443) (lf 13892706443)) (node (lf 94905178124558541550665754) (lf 117661569302606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 122609103372362) (lf 942183) (lf 942183)) (node (lf 9482761497348356702400) (lf 909830486070214716) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1564833) (lf 13825064988) (lf 1564833) (lf 1564833)) (node (lf 12027736546106338197510) (lf 105014501302310) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117020816129425576) (lf 8117450172732132589576) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3211591)) (node (node (lf 57728185999397) (lf 1134999473396285480) (lf 57728185999397) (lf 57728185999397)) (node (lf 53331750412365) (lf 111057050353700) (lf 53331750412365) (lf 53331750412365)) (node (lf 16309182643) (lf 990895278289027108) (lf 16309182643) (lf 16309182643)) (lf 3309941))) (node (node (node (lf 13355786375) (lf 123156241842252) (lf 13355786375) (lf 13355786375)) (node (lf 1499191) (lf 123157785346106) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 882808887433527356) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975708) (lf 1098999263142838320) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 114909770817677) (lf 9298086833846011674640) (lf 114909770817677) (lf 114909770817677)) (node (lf 68723839311901) (lf 123159932829786) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990819) (lf 115455969452114) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 936856481880997956) (lf 3391773) (lf 3391773))) (node (node (lf 1843361) (lf 123151745450012) (lf 1843361) (lf 1843361)) (node (lf 99740291179273090748661770) (lf 1004411577682149384) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429788193594314408036) (lf 7453313345080875483148) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342673)) (node (node (lf 127555698237576) (lf 8855274920576303972398) (lf 127555698237576) (lf 127555698237576)) (node (lf 132505178595473) (lf 860288695038050342) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980549861) (lf 120953527566372) (lf 16980549861) (lf 16980549861)) (lf 3506559))) (node (node (node (lf 11342520455) (lf 92368640737296) (lf 11342520455) (lf 11342520455)) (node (lf 9076653869361651925142) (lf 123158187999296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51132995575837) (lf 1004423676336767044) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105535) (lf 9002956961756329164850) (lf 2105535) (lf 2105535))) (node (node (lf 1237129) (lf 864783491727163420) (lf 1237129) (lf 1237129)) (node (lf 1564847) (lf 119852807913548) (lf 1564847) (lf 1564847)) (node (lf 134155989721284) (lf 1099005867393450088) (lf 134155989721284) (lf 134155989721284)) (node (lf 3195179) (lf 945866979670638666) (lf 3195179) (lf 3195179))) (node (node (lf 1315106069256880132) (lf 100066832859176) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 59928551710789) (lf 105012756086796) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911055) (lf 7748542315054057996300) (lf 16040911055) (lf 16040911055)) (lf 3277149)) (node (node (lf 12617859212) (lf 123156980039726) (lf 12617859212) (lf 12617859212)) (node (lf 102158438020456222074355730) (lf 1098983323579875366) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147509) (lf 8560199068592405823526) (lf 8121147509) (lf 8121147509)) (lf 1597468))) (node (node (node (lf 7453250302387237781643) (lf 6863008529720864587792) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16711622839) (lf 8855401031261475225664) (lf 16711622839) (lf 16711622839)) (node (lf 1827035) (lf 1044957722384859206) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 909828287046959160) (lf 8658034801) (lf 8658034801))) (node (node (lf 10478020867438799962124) (lf 12214255644) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1614019) (lf 1008923970718318676) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 882780298319101960) (lf 1908841) (lf 1908841)) (lf 3506491)) (node (node (lf 8486322024707295297670) (lf 9150449844055423057960) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523139655) (lf 76973062479884) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507124957392) (lf 107756703318052) (lf 132507124957392) (lf 132507124957392)) (lf 3228009)) (node (node (lf 26941189333009) (lf 9298239972726016966702) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327672045637) (lf 122608834625584) (lf 64327672045637) (lf 64327672045637)) (node (lf 1121531563521933496) (lf 846777889042399280) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1116999921649516590)))) (node (node (node (node (lf 2483101701) (lf 1597516) (lf 2483101701) (lf 2483101701)) (node (lf 16308986035) (lf 1135007169977614390) (lf 16308986035) (lf 16308986035)) (node (lf 121510733439179) (lf 1098983324385181746) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329235005) (lf 936859778536783920) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1187857) (lf 113259361976336) (lf 1187857) (lf 1187857)) (node (lf 103916399583387) (lf 136353267253326) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925349) (lf 990906273606893648) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 9003002003250161090620) (lf 3285391) (lf 3285391))) (node (node (lf 1237135) (lf 15033171996) (lf 1237135) (lf 1237135)) (node (lf 118211393151111) (lf 630578720997998600) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 8560226073697495678984) (lf 7315742795) (lf 7315742795)) (lf 3162443)) (node (node (lf 57727649128457) (lf 9298167911833444024360) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750412305) (lf 120952655151140) (lf 53331750412305) (lf 53331750412305)) (node (lf 112434676557187077582389332) (lf 936856480001851428) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3449251))) (node (node (node (lf 13355901063) (lf 1008923975214694486) (lf 13355901063) (lf 13355901063)) (node (lf 31339772698647) (lf 963872580610654266) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555816989) (lf 1098983325056270396) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609204125884) (lf 9002839868166017318962) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 936836693155233932) (lf 8265105194513416765456) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16980091067) (lf 131956428636256) (lf 16980091067) (lf 16980091067)) (node (lf 7852597349) (lf 1099000918718709842) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 945863681135755332) (lf 3359007) (lf 3359007))) (node (node (lf 1335331) (lf 1080981565829988380) (lf 1335331) (lf 1335331)) (node (lf 120410416439435) (lf 990896930509520904) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314358860) (lf 828739304498331660) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3277139)) (node (node (lf 12550791339) (lf 864786791067549742) (lf 12550791339) (lf 12550791339)) (node (lf 131955422773392) (lf 882796792805621798) (lf 131955422773392) (lf 131955422773392)) (node (lf 7986667575) (lf 936839987327270950) (lf 7986667575) (lf 7986667575)) (lf 878297594512916496))) (node (node (node (lf 2885787659) (lf 9297915697060171284496) (lf 2885787659) (lf 2885787659)) (node (lf 35737953558569) (lf 927847081589702720) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103322218715) (lf 107764958199876) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056383) (lf 7305757431078695960632) (lf 2056383) (lf 2056383))) (node (node (lf 1515681) (lf 1008898681950502940) (lf 1515681) (lf 1515681)) (node (lf 96718788228421268288241696) (lf 981902372551442508) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 74770012209160) (lf 7047274567) (lf 7047274567)) (node (lf 3408175) (lf 8117513262709334491216) (lf 3408175) (lf 3408175))) (node (node (lf 88858040197222780681601030) (lf 7084387486198430908456) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928551710733) (lf 882782499154460684) (lf 59928551710733) (lf 59928551710733)) (node (lf 1974385) (lf 8117504218126684389388) (lf 1974385) (lf 1974385)) (lf 3408225)) (node (node (lf 26941189349415) (lf 927837185985052718) (lf 26941189349415) (lf 26941189349415)) (node (lf 133055269986498) (lf 860288695306485802) (lf 133055269986498) (lf 133055269986498)) (node (lf 66528306077753) (lf 7231925411090868355114) (lf 66528306077753) (lf 66528306077753)) (lf 864783498371137576))) (node (node (node (lf 9887797112474035109892) (lf 9297978747454954586128) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1515689) (lf 9150666030031676768320) (lf 1515689) (lf 1515689)) (node (lf 106390194929471084095471648) (lf 1098987168514957382) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657969217) (lf 9002947957855609290808) (lf 8657969217) (lf 8657969217))) (node (node (lf 10478164998020038606860) (lf 102260219002908) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1613893) (lf 1008926169741606996) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004648) (lf 1098953083654111240) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3440961)) (node (node (lf 22542605918217) (lf 11274977320) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967755) (lf 105014500835364) (lf 131405666967755) (lf 131405666967755)) (node (lf 1990771) (lf 7248150564) (lf 1990771) (lf 1990771)) (lf 3195245)) (node (node (lf 62125695688721) (lf 837769591886659638) (lf 62125695688721) (lf 62125695688721)) (node (lf 118211661586583) (lf 120959097602096) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 936849882931986480) (lf 8389615707) (lf 8389615707)) (lf 1080963977066709046))))))
set_option maxRecDepth 524288 in
private def p23631 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa5a14cc2cb05310dee239837a866b0bcc19a433985e60ce2199c2f306650f5617a83d49f830b4c7e042ed827a0bb27d8c4751f613ebe0a48fae9f2b11e47ca4fb582963ed27d6c2d31f590ba613d82e89ea31a047a84f7585f63dd27aec2fb1eb93cb62648f2c9e5f00dc7974f5f85f63d7a7a5c2f11e9515f616b857c83db0b5c0f641f385ae07ca1c9c47b072510be23b842e86970bec1a5434585f60d121a1c2fb06850e3623d838c871711ec1c5439188f60e4212ac2d504a9096616a825884b70b5412d42ad85a60ab2153c2d3054d05d60a4817482e305240b84177829205da1f1c2fd07c50f7617e83dc82df05240b7432785f20c9a204c4790811101e23c8406880b11e4202425385aa094a12bc2d504ad22f604a88bc8443053411041cd82960732194c2f906510c9617c832486430be4190432385f20c8a1a3c2fb068d0d2617d834887c30bf41f0440188f21002201c47908050b9e16882e685cb0b44172448b88ea122a21ac477086910c623b8430886711dc219448988ea1222243c475090d3f3617c8fcc9e4709dc7e443db85fa0f6a78dc4791e351e7e16a8f22849f052412741ef82de05d427781ee8da71e7c36946ed8f3e1bb27e9c5510ae93f4609980c09f9f1c443cb4fcd808213d41944fcb8132025400d430585de0c127e4c2d50b8e033412b47c781de1f1a7e3c2d7012215f27e2c129056203a407d4fc381e2023409246bd8e0e1af27e0c60b054d3efe27585169f7b15342a584b89f770b5406682528f3b1e7c3ce4fb98ca2196431b4fb78d0a18e27dac2fb0a5a12e27d9c475026e1a1c24542a985a60aa27d8c13709151b6e37c86da9f5f00d40ba43db88ee11e41ed4a4589e613bc3354217828e085a4e4c1ff139124e649c8a45056229c27d6c60b05513d3e3428f4e87bf0bf41ef4fab809a3ea63bc86a38eb61a8a7d3c14909d605c2174c2d1026a0b0c1744fa5810e0792155c2d3055507c616b81f09f47130427f4fa183da3e762ac855509710bb634a82ec9ab335647ce8d4b06ae35927cecd591f3a0d546a74f9f89820c127cec35b1ab335746ac836d1a893e6e4ed8a5b03f622aa7ccc6590c9e17e27cbc6710c453e5606784049f270d741ac8ec49f2300947c7c4c7060d1c463ad87109f1b044408c80e49df713d477d438f88ea0ed4049838e9f171a5409e82ea9f13024405f4f878d120baa7c2c67505bd3e0e09c82ea9f03131430e853c9eff1324290814500be3cb40dd86d50d853df67b686830cd53dee17c847b08f20ca27b5c13b1ed5123634a848c8bdf17a42f7866a8dd3018c0dd40c38f421ba205ec0c3022a02f2766c1f904062192246c475027a12326d3cda7099a13247664da79b4a13146d34ee79ef63adc2658ee69ef713142638eb884930b3412446a18d421c2a7a8c2c91ea13de601083029eef0be401d809d06513dd603583448dbb1ec436e4f7388da11fc07c8f718ebe1ade3d486b69edf033c0724f6d8c0e181425c4f6b812203027b4cd791b7e05fc67c4173829205ca7afc06b068d3bee0a48efa9ac338b41ab8e1e9aab355475b8f5f1d5135566aa835906ae35826aaced506e235527b3c529068e0d0c00b860d09713d9616882ec9ec704240554f6181d610727afc35f06ae351a788c47b013a3c427aec06b06913d6e341866b0c0a14a425c4f599eb23adc1b78d609eb30db41b98d469eaf357c77083711d653d5623681311ea211fc7a9c7030ec71d943b14f5182620b8a7a7c54b0cd53d3623b82d30c2a19aa0aac4c302a93d2e271802f06313d2609980e49e8f01c425684ab00353d160bf8f4382a63d060258f3f8d8a1a863d186a09e7b02d402d4f3b8aa215e279cc0b501053cde0a086c302a917ee305866a8bef17ec32885f69e6b1e043634f338d361c22798c19302a53cbe251849d06493cb60a0802302ad3cae28f85389e5305040ab477d8d9e1df2793c70d0f031e6c3c04f258c3a169a791c5d101aa095a38fc71f0f421c22790c71f0f421b0a185c01906153c7e0328f1d81ba035c0924f1b8ba203542024f198bce17ac3354f158a9e15e22bec55103e114fe23a848c800f0d44003453b85f63c52127c4eb034e093c01e8174892314fc248853a8aef15dc329857c9e2f147c1ad853c9e2b14b403a83469e2712e42ae85890cd53c462ad838e9e130b5c0f7463f88f6156c1c9463d8c7a193c31f4007800e000c7844f0f88f60e3a38dc75b0e351c563d0871e8d371a6c38a430d85ee0c3236ac7a10da93c3638b872086130bdc184473f819e049234fc69f0e7d3c2e00380010eeb137c18b469d8d3a1dd238bc69d0e2d3c2628f83369e0f1c7c3d0877c861b13541864f0585ee134c18541eb85ae07aa375c2f706151b3e3d086ce8db31bac3cd86d88ec31d84357c78b0d5d3c0e069801a9e03034400d4eff8196006a175c2d105d53bf604381fb01593bee020817485c30b24170405580aa006a45ec6570ca607040f748bb917a22ec20788b89df30f941f88e668fa31f4473b83711cc51f461af83591cd900560a48015095605da0a9c14102a51f1e32b864f038a0aaa3dfc7bf102a1f1c0ff87ee8f7f1efc3fa81fb0fa13bd677a8ef11def2a341d4889c9deb2a3c779cabf074a22a2778c3a307322a6a3dfc1fd040e1efa777c039007a0492439c1fd040e21ca776c13105bd) (q (ReplayFast.packedGroup 6 0xc9a85dc585018e0f4a85cc6570cca17d285bcf290b4a42d63c386c8a167160c2d250b183262ec2857c58b07c142b616a82d7215700d40b7504187664102854c2cb0c021db2853c67f025a081c7f950a5804e0c048088152a147052c0a481eca1431a4c80350318d16143c2ba45958b2a40c284fc6010c49417600d8fcb20b9427603d812701f9426e78481f10386059c25c5099826e033c2458651080d425e09d83b92081425608c843486f3022c1bc50938ca219842ba42e5826a0b92848c04d1e7e054a847c68d0be94236046808f0035422e029801a9fbb3f74171508981d2180414b50878b9e096a6cdc3bf0a7d092e2df80c90495344e6cd8d130322383a7f7c45b1fdd421636686c09db704e476d5083832a35f2840c4cf060909f613e868f1ec93fbe15a8feea0ff41fc8408d8f03223802840c19f033235ca83fccf31a0e064c670506b856a41aa781cf03080d4066034814b00353b6e16082e49d5b35643db8ead06e23b6a4c8c3930775258e1138ff691b726444b1901911b541f62288453089624ea175c2c105d509e613c86531ec91d461618750a0f709fc7b750798ab602741c850778de61bf27f6c6031fd9410e1cb83a5113d146e093867100f6410a28cc519093a146a7b1c1270d621aec7b1507580f6049c1d2901f20e71d840555071813205b40f850658ab64192837c1eb023e096a836c695091541ae29a8feea0d3035420350679f9607c2832c09d03e1418e06485bf0edd418635e80fca0bf1aec37b46df8de61b7a7f7c0e90c023fbc07e505d83823c2282dc16303da07ac330811f04b141660df8f93813a3e4a82bc15909ee06d2819c2d320654156019801aa0a7046c0604fd982623f62828c08d017d413e07982a89ac33584709504d85c2412e07e90498d761c0a823c089015541168088304a08714d47b350418d2214fa81fc6931f0540f60dc8f8781d23e1a80bc0cf080d3e1e15a90168ea304e47c347298ea21ca281dc6510cb218ea81cc3591c3140de2e4866aa06b0cb41bcc54906f140ce30782a92063164433544ff89fe40be34e86c4a05b184c155502b8c12117c31d4f67810e15147b3502981d20ac407e5027856e19d41705025824e408e80f8fff856a3ffa810c08703f602aa80fc4550ce611fa80ec1bf0c9e194c155811b1fe1406e7f8865b0555406607490178c020a6239fc4790e7d40563ca86fca02704247f950118d9a1c4a807c6dd0d55403622f848a883b180c196841ca0173c0412c437b81160dea804c6150869401e09a9005850a3d92801c0810035400623484329fff03a422a812b0ebe1adc07d4ffd80b23fee09980ba9ff30ea41038fd89fef033412b4ff583f6021c7f9c2e11fba02aa7f8c1bf1e111d3e3a786b49fdf189435ec6bd0f591abe07e86af01553fb6076841c9fd7033412c4fe9806a05ca7b1cf6301f93f9e27581729fcb13d41934fe381e618542194fe182523f7e33f82e09fbb1ac43814fdb81223e7a7ecc68105c23d4e7a9847e8f131e242b64fd786c634a27b8c0fd1ee211fa3c7c7050f1d3f561fa8df89f8704ec29f4fa58066016a7d0c091037e3e7e2a88f089f27156c7844f918a92079267fc4eb1f5d1ae667b83f519fd1ace05686b30ad91abe35786b89f1f1a7c3874f85823e03927bcc18d1af90bb616882ec806700c401981249ee704d47b2476f821e1dba7b3c0ab0ad61ace359878e9ec3153c2b94f5b8bfe1e6a7acc09503d53d5e2a881ec9e6f132c79b4f5585f63d6a0f7c14903dd3d3e16b8fa09e8b04ac7b94f31803e3d1278fc0671e3d3bf62668f249ddb0b247aa4ecd9eb23d5a3dcc4771f851ede1af8f928f6b0dc47c847b380423e7a303c6071e9d1ec61678fa48f53081476647a785923e123d1c2ef1f1d1e861778f788dd3148c374479b88de3d823bac2f10ee91e2e2668f2882ab05040aa476585f63d9a3adc4c31e61053e0a0814e85c70b2417141e3859e078a0dec145037906ee0a281ba86770bcc19d472d825a3bf223fc46d08fd0c4e178831286330bc418c424b859a092a0b0c14302c1057e0a1815e83cb0b3c0f2433785e60cda123c2cd048d09161668244852b0b2c14a41e7859e079a0a8c14102a108660a38218842b051c10a470785923bb216fc2c905bd0b7616482dc86070bbc181430185de0c02183c2ef060d0f4e17a83d2862b0bc418a431785e20c5a18dc2f106350f3e17a83ce87af0bd41eb43d185ea0f4220ec46f08390de623983788e0b1c1c38246e38e0e1b8a359c7070d65043e3b2810e8d771d9435d46f98eca1cb2358c7650d611b3637c86cc8d531be435446a58df21a923a5c75b0e951cd63ad87348d4f1d6c35347418eb61d023c4c78b0f111cae3c5872a8dc31e2c37047958f521e9a3a8c7a90ea11bce3d486f28edb1ec43b646998f621a623a7c7b10e9d1c9e3d887268de31ec437847878f0e1e523abc7870ead1d263c387488ddf1e1c37747558f361d52399c79b0e651c8e3cd87228dcf1e6c37347478f461d1a398c7a30e611b963d186e48ed31e843b4400f8f42003a39cc7a10e7119363da864c8f5f1ee432647718f6619323b7c7b70c991db63d7864c89371db424d476b8ed6126a3b4c76909351b063b8849a8d7f1dbc24d410f8d82043a34cc6bf021d003e34c800e82af0504262815685270b2c14942978596) (ReplayFast.packedGroup 6 0x2f5e2b18bf097a30b4c16a82d716e72eec0bb4b43975e0b5416b8c0f182a2e1c60e8027168605bc0bc815502f2137c362869d09fa158c5f64b43804e00d45968b3f83322f4259cc2d305aa334c60c858d0441084e1098c59002b2e8c00a8b3916852cf603481cc96732ebc63a802d1746009c6668c030322054c36586a30e22012c3d0809f01420d5c5b98c8d0ed701ac04142f186ea0c5a00ac027199a0b5416b8015029242b401a817902a61b2c388830306e20d5c5b98c8d00d6006a109c2f1042643743b58b3118be42b40bc8bf10ac62cd65e481508ed72ebc013876b168a31e485681a502f230c40aa86c50d3a178c85f476b804e437486d8775210a1dac2908b27215a2f742b1817917923ca23b5d0db0eea1b042bf85850ed51dd601390dd167242b40bc8bd68ed7009c16a82d70ed605e40b78171215a1dd400884a7167a1a6c1a48709083e0c0c1b68b3e8ed7009c3b58b3d02a61b2c388830306da433459f476b804e437416a82d7006a05dc25381530d961b14388869d09fa158c5fe830306da0dc45ff85db16ad1b0686d802705de43740a3876b0d821c5c366877502f205523bacbaf05aa0b5c0b78171215a00a400884a7166a2ce41a383750ee943765d782d505ae136426f8177006a2cd286dc357004e436679490d78d961c44181421385e22ebc16a82d7171a2c845c88ba7215a00d426f8179170a05dc2b184a909fa1dcc3bb878104262e54867c3571e55084e1778147210a2e0c2908769042614e2178c147175e0b4c16a82d705e205e40cc816f02e22e345c88ba70052004425384a909b20bbc01081cd170614841088b95068e0dd43ba869b0e2e1c243b587a1042716148678b9a84231484177814705a60b541ab806306061c243b4800f042608444fe42f1975e0bc46208b9118f22fd60138baf02a61b2c36286a30d3a435c2b18bf4a1af0b5416b84fd09b205dc014804c85e3432c5c68ba721aa0bc45ca50d5804200b41ab90d485e3008426f802d05e2051c8428b830a422ed435f857f0b0a2e6c86790d586061c4c352804ca19f0db45ce90cd883e0f825dac021005a2ed2865c02d178d2ef600f8bbca18b00b45e150b1803e1b0c0aa508585a60b5c821c52d00ea07325ebc1530d8a2fe434e856309f92f4e0138bd0977b2ef43894bd1805a42425e6c4df05e21a6c3b487750a4614841ba834719252f2681784fc978f007c8484bc3976a1b2a5dec6cd02a921a6447886903fa22c25ddc4a904411c6634f871889ff130c27f8154976f007c0aa4bb58d4601325d8d04315360e6c4534baf85aa0b5c5bfc4f5008205da58bcb170bc617846694b17985e1774619481b85aa0b5c1a18345094e00440bb420d841a206a32fc0110105083632f8bcd041a0db45e9420d8cbe2f341068b7f07ee2c5a5bfcb7f16a3009c26783070e262c8e3668f289417412407d465f8cbe2f447828bbd041a282c1fa8b1797ae08c411990cf176d282e32f8bd116fe3c145de86d9804e133c36c476d86fa14ea32fc65f17922dfc3b6881b86122ef23b6c4c3004e0f9c36cd0451e51197e5bf84c30db21bac5de80271e521b2c388830506060fd45eb858b07c2107c32f8bc28627137c18946d996fe130c25083e1083e2f0c1848bbd004e3ca4365871116fe009c26183030cbf0d5c5e945db883e3d7211ec037064d08361068bd10bb608c45eb85dd16fe08345e884c30cbe05e40a886c90f0e176c1188bd7047a08b45dd85a10c3a2f4a32fc5db046208b432f820d17a242c45bf45db976e2dfc1068bd1032e19a432b82d10bb62ec436c857512e91b662b18bd28bb708340d7423d8b0608f45da454785a60b542cb8220847b0b4c16a857f044108365bf8b1705a60b1c16a82d705a21b64157822d0466089c5db8bd7176a13342c18bd316460b142ed8b51039e2ec45d7818f02a21b2436387870f02083440d8a331416272c48985a10b4e14f41478291047a151c22b86b501fd08365bf86d904662f5c266822d176e176c5a88bb1031e054436386e717a61db429a820d013e020c0358bc306ae43123b6cb7f176e2ec40c781510d8e1e0459182d705a214e42b28bc712de26fc0d681ff016a223a2edc6d917a62dfc1198bd7045a2edc79686c90dde2ec40c785e104d1151e26681410bb6098c3b681510a8e4212863c5e10b491b6636c8bb505a60b541108597179215fc5bf822b17ae13341118bbb17a6187486386c90f0e169c1f790c4a18f2dfc5eb84cd219a0542591c521218e2eba36ccb2301c21b62861c7810a6d1b665d88b7f17a61324591820f05a60b5c5db8235031e0544363878103b6074c03490c7039a14b45e186d90a72159479c8bc68db30d5c86141bd800600140de86d904312c8e5d88b7f1646048c08b82d10322432c5a880bb0142434442a50cba196074a869c3b70181432e5dd8b7f1646007c0c8814f0d8e1e0416982d705a201a45e981cd0992431c253849f21a2197c86990cb12bd434e4bc85370b66157c28950cb85a20ad446b465f97a62eec32f865705a2432c5eb50d184fe06b2867cbbb05b62ec2866cbbb176e2f5c32f865705aa19941688bd30c72187450582630bea2a0a865c6390c3a25e2864c4bd0ac614e2863c2d305ae147428f81cd00ea2f0a862cf051779430e1868bbca183195c33285f8a17f137c7d150bd89d2))) (q (ReplayFast.packedGroup 6 0x13a419247198e320f3a1e3c3c7086e25924d9c5dd082526c6304842e92cb10bc20d835d15ad24e629683488eeb12f43ba902f02a523ee3668f2c91f307540ed82bb03991e4e030835f00f9002e005804a8f1706645db433780c2147c19b47858c1618e219bc35f066d1e0e29a8aa88e83033c20146bf86e20c0a2cfc6590ca2151e2db86388a3b127c24e837d064a0b1e00883468433031c10c82c71e5112d60bd8152865f009c84042c781861b0a10ac1292099078606381e08423133c0138f2883c316141ea41438472099a062c055171a2d340a1821117162e245c382311756132c2c183f5018a2e0c84284fb172a2e9c28e83570c3a3e042d387870f0503165c4823117560fd42c184cb17160a3419780c5096a169c3c880c3042a2e2c1468b89162a005416982d705a226cc51588ff03be07840948283058d12d616982d111fe0adc515432f851a160c10c80c30f22169c30e8ba6858f0054163824102b6043c381827f05a60b444af896905b719ec171421180aa2e340a1822d171108261b687a28287050c5c380150472084410483e717350826104858b07c22e9c20f8b9504660d5c5c582d305aa0b4447c8a03056227f2108c3f5175508261f88b9c82872e1c00a823904ba195c16a866502862eac2fa85e11445050e16982d505a228144ff823317160ac447d405580aa050c1158baa828701541048b4d171a08440a18ba684d30b4c16b82d1137e0acc4d84143895e13ec5c1854717360fbc2c080150a42050c0068227171618742d387910daa09a40dd4143895e13ec5c18521094212a42a38b9b07de16041138b8b0c3a169c0a187930e821e041ea82db1f01050e177801502861e143cb86bf0a6e167c270855f0baa14445d142db88320d5c7ae8b9484d3077c5c242138d9e0582104c055171a131c5d3405580aa133c266822b18c906ce2c08f2482ab08a40e9405582aa0844257822700aa2d7427d81d280ab088c00a802700aa1e64366815302f605f45f74055844608442bf822b0a8e01545b58b7b16b20fbc8634055844e088c10884a1095e12a41158547041e05340d9821304d2175427d820900aa17845ef405580aa178461040558baa009c25a84a1095200540a1878b0d861b5419781df05b61ba46178c290a2e01ac02a8082865f17845f742db802a0b5c16882db03be2702104c027002a334c1978c3f17d605f40a986c70dce14442af8c0905b6077c10444fb85a60b5c59e42698a8e08ac1098227044608442bf85a5187e0b4c32b866505a217d449c421387ea0f9c65d41b3804e089c1118211094215fc254822b0a8e25940a981b30d921bbc10984fb165e0fbc61c826905b62ff2597c02712ca054c36486ef187e09a416d8c0889f7195c33285a519a617d427d4213844608442bf820f065e084c2d24965802a05f40bf8b2e836717541138223042212842bf84a90456151c27d801502b20b4c6578cd3187a06cc1f785a716720acc4b244fb802a056427d4b43802a05640d64b3985a225c227dc1ad0a2d084e1118547041e0cbc1f78c2c82ab00540c084fb004e08ac11181550d8a1a7400a84e109ee084a593c5df0b492c5e822815489f700540c081510d8a1a7462f8bd7002a13840c084f702b219a432b82d109f62c5c6328229044a30d4611857517e206bc16d8974962f177c1118c22903705443d9cf350a711dd626f856109f901fe03f84491e2d0dde2b384fc837b0a340de400786ee001c7868f0a8d83137c27e459b83fe14e2197cc3304563032106d0d702a50056106832f002914ce0138021164114c63508304865f0b5416b8fa7034e06a4178c121022e039200ac309002a0bc426184c117190bc662c84cf1745005618480150419084e58b8fa284230b4c16a8220828f097c511404d805a01320a0c58b07bd00561098baf002a310462c8b8d18be137c0a08b310332007c5ee815282832ebc62084df215a06940bc8bf11846158c2ef8151205e13ea00ac213175e05042c18015028e2e4463c821103322fd2108cbaf18f2436c36087750a4242145f24147802a08445d38027028e2d1485681a502f230c40a985df0d8a1a7485f4147804e137c2c1814705de00b40cc90b1177a1a6c3b4830506060c5c1fb83ef06ea0cbc6618cb51926107c40d4211802a137c2c1814705de0b4c16a82d70a6214cc590802d0042166c0bc816f02e2004425381cd1706148410886bf172a1c6c17883468b37137c0a382ef21aa2e548428b830a422ed435f45338b3219a432b8665215a06942ba8b85171217cc2b185df158914c62c182d305aa0b5c2988179033205bc0b890ad0d8200442538521039a2c9a0a0c21302822e8c60c80270a8e166c6578179177505061778baf16722e4460a8c790282009c2a3859b18da05e42c083ef02a61b0c36586c90e221e1c3d987a30b4e4374299876896732d0c2a3859b02f22ce45d38cb5004e2eee1f78b73a08a054a59cc59b02f2151c16982d505ae14c45cd858107de2dcc17782d305aa0b5c0148011006a088459084af0f6607343848b83028a2f322cdc2d305aa0b5c5dd81708a63009c0a084df05de054c79b86cb0d8a1c4434e8305060642fc27e859b0a621da2109cbaf05a60b5416b821316722d0c5e88035044212a42c6817118ca31f45a48bab02f22f4a5e8cbd116852f76362869d09fa) (q (ReplayFast.packedGroup 6 0x60c66e4beb97d636b46d283551b6d30760208172983733740c38ce89833158c75b471b8ca619842fc46d18da21c6c7a54c158dfe1bb41254c0d826e14fa601c7090d360c625edc37f0a762f6a5ffc11f01752ff67d4804a97ef04e47b24bf582c627fa5f6c37f0a751e4e353879297d72fac6d0835b1b392fae1ab836d1b511a8601086a097cb03cc21a47a1806e2592350c04b0d421e825efc09103d52f76088811b01752f6e2ae8f59068d2f5e1bf8f5e97ab00dc192424d89420934110481b8992206a10cc58504312f4e851905c97a33e7484d4bcf83fe3d9a5e6c12d1fe52f2e01286be92c709b44b1451b874e146a5e2c12d1fe92f061fa8b9a977b008c0a94789804a1e222fdc2d30bf51076045903481db03b420e4bbb825a40825dcc12f1ff12ece2678bb282d303440b446a988ae1aa24ffc0cd13fd2ede15a9088976b04a481347b58256407a374c1371edd0bbe17787b4828b051437447078d021c1a174c68905d12ece0138302975f044408d80be974f13043d04ba3a0fe063c0ce8ce880bf017c5cec52103752e6e26583049727107c1a44b818ba241a25b9c4e509ce19aa0a1c17d02852d560df8b4c968b01a40328f088baf175c31144a38956128c2884b3f807e0c8a59bc4ed06492cd6334866108f2034c2038b27807604920b4c16904b12c9683f81a183360684841416189c2058258bc01502fe05ec5944b0b88f6024c0924b0196020db41ab8e9496033a2c1ad8e8895f711b42388b0a95bf154c25c4adb8cb63c3a3dcc6811dd904f609e906c8cc701cc2138348891f04cc3dc908a88371a3c5a243db825603ea1eac12b01f90f360949028842f160c10b43cb87f642ea1aec4c3167d0c4638d86ca83c3078423c847b06b907860f0847908f62fdc7e68bb283c313dc333865503c22bec0cc83110aea11e423d83cb1f9a31ec2b18aa8879713dc33386550aea06c45ea856313250c4623a847908ee11ec5b28b2507963f341888c4507d6118c639431196ca2c94186831087972d9459283cb06230fa418843cb96ca2c9423a8477061a2f041f58463179d07865c883cb18d613dc0f043cb97222e4c5c88bf70ace01fc261819316690cc60348f3880ff137c27083cb0622177433184f70caa17c4198807f079a09fc070899503322bea1e5c23100fd0cc626f84e107960c441ed830d164a0f9c19843cb89be13841f48b65164901fe26f84e116ca2c9403f83e707d20cc4186831080ff138426f8b65164a2b7c27b83cd032e003c56d848f092e11d423b8b1706622c0c1e5830d06222c043c887990e721b340a9800507aa106c231807e962f009c58b4b2588f211ec5e58fcd18e12c062478497164d2bee23c847b166e3f345924adf88f211ec6138fcd17712b6e23c847b16a928be0138b72879b11e423d83cc935b05140ef86e8906b00ac84843778986064c1bb476987d22bea1a5c02b1e61003e007834b0eb701e40ea465d80461d6a26cca2f03fe26b2007cb95001d0f3627084df06bb2e047e68b9283c3199c32a847508f60782179c923087e2b02007c00f05e60f3426c835d16ca195433184770be2197420d83e51601197665f83f315b51366179800f079a0d745b280030bba11d423b8cbf08362ba423c8477081e2b7a1e6c003193613642ee83cc89b3195433185f0879b326c5b28c8707da2aaa1e5c47908f6138426f8bc51f9a31a2198c47908f6138426f8bc11f9a3112188c47908f62f6c7e68c8085e7003c6458b65195a331c1af8ccb0006195433185f107d2177456d407f88f211ec27084df179e3f34639400f80060c345cd807f18ae0d64012800309820f6c656806105e611e423b847b078e2b5456b8acb106a0c1c1e583cd06621c24007876900520c4426c43c787b60f9c656407f973619745ce84c1078e0fc403f46a988ea11dc22186a880ff0f6c03f8cb8878f0fac1e34b9d86ba0f6c32e847508ee314c20d83c715d2113c4954b9b87b6321c6458c4b07d60dbc23a847715ae2b6421f89268d53113c574407f86e6009418387090e261c3438a86a90f0201fa26cc4d91ef631ca03fc0610a3e0ce4030807e960711dc23d8f74862f00bc271831687c702d41de41e18aea0eea001c3e31922334428f8b0318ba0d5c5ca8cc116ca32cc20d83eb0006078466b858107aa003400283390e3e1e8a0f0cb6519662e5466083e31922106c5818c5d07d6334400181e10456306a001c3570a3e1cf434f87230e1e0ce400187a2972b11d423b8462960711d423b846316ca32cc1868cd719a20f8c648865d0caa11dc660863707da106c30d8b02972311e423d8b6a8f130d6418343e38f1232cc23c847708f60d0c25783e2869711dc23d80750a5a0d2a3c4c78907f631dc23c847708f60c8419184a700220d2a5c5c63b045e18da5c3c41515e31d1c38547898f122bbe33386550ae91e26578847508f211ec3c48aef15c20e645c3478995e211e423d878908ea11ec5c34af188ea11e423d8b0915e22b8c1cb8b878776328a5c1c70105c51e261ce8a968e031e243804b6588f211dc1ee43db8b160f6a5aacb651f9a2d525b5c03706452d6622d83a700f6049c33882b7040e404c8264b4d8c2a03cc1554b45826a0a1c7b24b39829206ba597c0411fc92c5615e8fac94471a2c2fc45fb8d0a17ea4ffc27504b127f6017816092cb) (ReplayFast.packedGroup 6 0x221443187b501161d743b386dd0e0a079c383815904c227fc43b43db93e2213c82988891f0e03a437b86bb07b504ae3299007036a150433088511032232c44d8875116e222c09580e908da0b2404588d10df61c1c130887f13fe1b7c7fb48d18a82198436e86f10d32079c1498159048227fc43f47b79ab23ab43db837306de3ac2430c07b08a63dc240cc9f911a120461d2839f15a51fde53e81fb13e51fce3f98ad10f691fce3f981fb1ffe26e23f9cfff14611f4e378903c8f9b1fdc43047bf967a074a10ec1b513961f3409b87bf0fa6194c803821c8f9b272c0da80830032206210ec21d0f9a1fcc0fd8810940f022404389e69353281c0fd89a893e327c446449ed886627b23dfc9cb036a194c80387bf0fa6231c09b88198cc209fc59c8819019a3dcc0b4504f88b622ba52fce7b0bba39fa155c2bb05551f4e32990070fa6417482749df874a0e7c4ef81fb14bd23ae22888eaa09f1f4c0da89f49393194c80381b5119920660db81af006a3d123fbc819040e27223e9c1b5139611f4329900710e61f4c10ec66104fe3fcc0d78b3900ae3d1410e904e8fa71fdc3e9504f8a9e3ef41de904e9f0310d42314ad1874a0e7c56848f1922207ec47840a7814e11fa4fcc9f903f62a0a78bc65b1f9a21f47de4a099dfe039240cc81914113c4e5d8889c9397194c80389ca94f741b40e949cb939615bc3298c0d14f5272e13f86611f02154c7898ff713962cf411381d29e2709fc2728f81036a19a4333865f02ee06b4041809700ce3c72635c90f03fe239a4e5c65b0cc20aec10d8f170551269654081ff139521f6162854690f300bc635486190f2218443e481983fe26923fbc81903f61fda4f5c6690cb6199c3298661058a074c31c814b0b5e2b7c2938f12939307ec4d5486183fa21824e1c31f0085224e80b83830a7d21b64e1889310d9231e4e488c69387270c0ff81fb14ed27264e482072105270e4e1820713d5231e84088c69127224c0fe88c094f706d47cd8a7b20ba295c0fd89d6a0bb104453f81fb14a129fe20889d094f7229c4fac411114127c64f881fb14f52336466906f20b9272653c81fb13dd2336454888d03fa219a439c8cd10e629fc0fd89f490e721cc4e448cda0f62332841c1ff138932ee0988cbaa10321bc0fe8894a0f721cc44c506f840e07fc4de506d80d2020a00bc017010541a64eb81fb114d41764ec81fb14b1414e46488d108aa213a65ac65b0cc232d2827c50b0aed413616281daa02701c480941b580b206d2822c4ad0966157281ac67b05bd40be17c902e945b243451682b514f923f615988fca05f0bec25580930719241e4838535122540a60478042a04f196c0e782a9202540860168f43803e3d0a7a0c01f1e82053a80fc03d1e8905a60b4801aa027149c0e64ff9887e113c5524ff589da0c825ffc11317fd3f3616285af1f6d3c0e6668f029b53044c6d44f5982960752251c453149906d6099907b036909d6418882b081e20920dac27501263d647e68081036a04cc7f98ce90946129477f801b01ca069c0214ff384fe06da13ac13304ea032c7d64fe58cf619fc5624275836a3e0413a4fcd82663ff408f8fad84fe03927d4ca5314b6103452841b584fe3a247a4811f01963f447a2856f03693e8e2078a529eb313b47ac83209f0319a432d86670ca62dcc674849f0ab93dee25b83de8d43116c2248ae88963131c35044ab895612c213ac6690cb6199c32982749e8b19a432d86670ca63d127bbc525068d09d60db81b104ea3d127b9c6690cce3d9e0338065024900ee01d83249eb3024c1c18fd09ea710345544f45948a05da79bc5bb1a0d3cc67e8811f1e913c9608890529e2f046412b4cb394ae32cc5264f0d82360ab26d0c1131b411b7e0ac820f03ce1b7c1494f0b88a63d12776c14b029205348374e9580260c92744c059019a09d47a44dd9829206b26dbc26d043936b625484af0ab9087e10f904e81a3095c12a80d102e536a608f80c09b43047c05f46bd88b21af26cec5b30be912c6258855c9ae3086c1544d1f8292053412a4d07a152180415a87a50c4533c638186bb1f8933a6272851095bf155c56f4ce58b1a17d266ec2810b5a423a66bd01717aa1ba2669c16500853346202840101a60c92666c2fd05f21002661c26d1fed087610e8ff69747052c0a48bde83372e8c0cd907e99830a245114cbf8b3a188a65dc12b108d32e61f0840081db03b4394c729083932d621a811908111af631186bd01f532ce1cb8a4e995f064c0bd8cf09947328c6d8817b1bb1328e0c981871ad9326e0cf8185032235c2648cc9113c20e6c4f34c91873e0e944ef4c8784361e7a640c27b1ee51b4636889fc98fb09ac0d74c7b98f6067c0c98ce498f736c40c88d1e98f31a047a9870698ef009c1834bfd805a2ff43604c75876a3f0a3e8c7d11a7e34d41ab8d3698e3077410586e50d8a0542636c5e11d7131ae271831a8f470d5c3d14c69803e1e2c0168f4098bb035412c4c53804e054a109c2130d8531162db84d6841b009c1064761a1861b1a053c761014d27f627189fc820704a415b87a682033c8419c40ff81fe040c0804c3f872a14fa2a3c65b0ca6151a61ecfcd1eee07aa61cc325013207aa618cc1d0082156c59b4c2f833a060c6b84c29807a05d2613cc271a0e061c6764c27833e06146e64c218336)))) (q (q (ReplayFast.packedGroup 6 0x2a9c555840f1545242e05a81da8da71b4c37f490383021be2480c90106a60d9475849019a9e0d346ae48f5930a260c1d1897a916b328c45a48f380e20a8c07a48f1806e2cda2aec55d11e227640fa8a5891e307e410189bc91db07d44f148eb806a1f923aac7550e192346223845315fd232e4a488d30562252a463c0ef055522de0fa820313d122d66bc8e2b030236fa060c0c120991dfe1628fb689231cc43bf8490915f09844ad48999ea62aca443c091017522164438885033205fc6ed43db858a0f6a440c4ef02e11fae3f581f5040627ba3b3c8810ecd22564b6898704c2255a3f0c7e112e506366798e01031a36f2449c96d0f72260a445c98f12de09844ac488997fe3d222b5c56b1fbd1e3e4b9895d04c2267237ac6f5151d15ae3c7856a910f33bc67381811a4122166da818d1add220664d8caf183521fe4a8897103fa264a43bc3e71b6521be0c88f4090c306546754211842240445d9484d803e012479f8f2887b72e8c1ed47f5898e13046dc47ed898613242678ec88fcb13bc0b945a78b06169a3b3c7e519fa1d9c66f47e58fca3de46b347e5833205fc6e147db99fa065c66f47678332060467544ab8b02169a060c84b018212ac3a8c4e50cb60b1443e8fb709b316cc28b44ab81821394425887d0a290306425865b0ca603042a585510aee0ee425582c51f6e18ec23187ed03a6066c59e822501e62c52255c0c10a9615dc5eb80b701620ee41ca87510cb6194c16280811f6e18ec43785b30ecd030626c887d0ea2212c32d8653058a18e42d780c10aaa15645d1886109721f94101880a8183030405b87f510961d4426c887d0fb6206405889eb094e12aa40cc55713d51366060865b0ca60b1431d84d90776118c2ad855306fe074c0a58b3d109a204226cc65b0ca60b1431c85b30b5e18ec040887d0182212c1da845f1eee13645d1843310c2209c410881f0fca20c419684f91c45136606080b70fea0b141da80b103a6149c25540c19e4a20540408f7701822e8c7b584d88183030440a9045205e21f46d486690cb6199c32989eb148a40a480148158ab6155c8178818818319a4276813301811fd632d865305f213b41c18b3700260b14219863b1b5a1d8a3f7cfa314b51fae53c81f913891f864cd81fd12a51f6e3ed87e1102a07e43f747e1840607d43fa47db8fd61f6c0fe87e08ecf198480b843704ea3ea43b3825d0f722a9c5608875881a2ac2060cda91e4a0304585803a8abb25344b681fd130912ae04086690cb6199c32984ab208a157477f8a450086400a437c54f05f22cdc009854690cb099452647ed8fc61f942a3c65b0ca618e42a385af1f791e9615887a48e0f1c1c54647e78fce1fa420887ec90c7261c4c1840f13012186416882f1f390e5e1cb8a9c90a3261c4bf841113051d8e1908b370ec621442118b3490a30f843b145978b2e0f82427c4c71b4d212e32d86531096152c2a78551212e0b14826808103a618ec7af814b039a3c5c231884d85fa2f92425c27f00b2194c3308d9d1fe621f4674484786a20d8c70848118cb6194c31c85471021211632d86531715206643e89ea902316bc56f47018cfe1c047f047f7887e2b5a3f9cac504c2285a3d2c0e904291d9e32d84630ece3e3407284351ef63bfa3b3c6690e7e108c65a47638cc213b46688ff48e0f3bc455f46f9899e083237ac39d150915ae33f856a8dc3194c33085b30be515a633f85690f1e3f7a36fc6df05660adc48046df94920ac44a145d9837e0afc0e945d7837e0aec0e944d9858a196c329863b08660bf47c04433858a0f6e32d86530c7221f42d78f9c87ab0f5415982b712050f564a282b114950b2e09b86530cc2224a14ac3591ce508761ca8576836b14941bf834282570874334866704fe076c0ea82bb0a4e0734809806d025604dc09280cd203e3c740d6412b843a07540ed82bb2026410c0dc82af209a09fc3299007036a1504330812b07b6175c1ea854f0dbe19bc26c82cb0c020a544868a07138a29b47c384730dea1bcc370877103ce16f40ac89ff13510a56337854f0ca6401c32d846d052a1d742ec843708aa10f4219890a8bb304bc4ef847e852b180433785410cc21bc48548f87052a16f41078ff711e913663299007144d0f564638c6b08aa13647c380e90dee1d8c35d87b501460f522ebc653200e06d432d8541059207ec09686750bae153c36f86f911da26d44f38f870c0211cc37886f30df61e943b890350bb2188c21b844913d91be62a78541135e04b464886f908aa23aa37cc60108da19d438346df93e21fcc47845d7840e07ec46388ef136e3ffc7c380e908aa1ed437b80a30d760f521edc653200e06d440c87f70cf20f6c4d289131466153c074881106f229a21edc67903f6081c4fb88f31376153c074881113ca0de60978860825708740ea81b903b60aec157904d04fe194c80381b50a8227242a7812b06f2211c44a8865113222047c3845508da19cc16786010de21bcc3d285d70ee10de610e827f209a076c15782bb03aa06e44e4854f0256194c80381b507b6153c32990070a823c4c36f83790df2413c42646f988aa114442543798cea1d9c426886f116a3e1c37b86f10d761be43d283cd06f2427c1af88ae8ecf180433a846d19761c1e23f875d0ebe1d9c85487950e0a188c2ec87068dbf15043308845110e) (q (ReplayFast.packedGroup 6 0x1c2c63584911819324646a866a95732ae46488a8a89231a34343849099230e9c4524c6b88de11b455b4c5d87ea316a618c11b08692f9607990088e7711cc238873a95f322e41d38af895e32b94573859d15a926ce54f859d15411d4e306861109711d2e29a8cc48e8f024c1c8473b95da2bcc2ce8af48bb711c42368ab08a0323142ce88c289232a9455e859d1575104e27385c909710cae385832b0e76176c248847108da31442ee83e90a02104a2edc32b0ac2176c27b83950761176e195856107561c2c39d836706d612446248c5516be148e20f85230bb51cee25f8ce88e6f0fcc62a450198620f3a195c32b09230eb4375432b8e1612fc2808cb50a021c2c24884bf065632bc64a432b897e2bc41958cb7198a326c20f8523895e0f82248c3ef079e1cec3a38490866b009419a871f0605018e239846f00c6148c19d4501971e1cdc599878b0d8a1a745c781990e1612fc2ee8ceb0a011cde385847108da177439b86cb0e96105a39bc70b171e12fc0708c25032e0542397cc1d0ea611721d5c47308da0d4460e83ab0e621c82248c47108da26ca1d8c47308da2f921d6c309093e1c2c239846d194612441d68c6106d60d445af8c490bb63144635873b0e62324462e83b0875b1244651870b08e611b463083ad0e6e1cbc62e83aa9923027c3b54737893e1c5439c8c1d1892176c6358c50875b328c5af8ca318c211cc2368c91075a1cdc3668cfd9e5a2e3a648cca319211246651870b18c231541b3861b17e611cc236856509220eaa675c56717e50dde239846f08da159c1d5872f0e6a1c543bc8333092a0dda578c36115e133a61b18af099a70d846624cbb88e611b41b18561075532d61b28af0995f0d34578c47108da0fd42ee830115e2104a19ac47308de0cd2651c70b19460d8c25d83f506021c3c3a4847108da105222ec46f08da1172651c4bb1752009c6578ca317522ecc387874908e211b41fa841499470d846514caf87de32ba651c365069a328a657c3051f1e0f3a651c49f193733145bb8c950bb632da1e7c46f08e216041e74c6b8b0211bc2388c6a9923028c5f94c7982f20542635c3e9079d31762b28bf288bb186c22e4c318e721d1260ec47308de147c199431388e611c4189433580c20cd23a9c7150ea5306e2e28f9497cb2a3c54289ed15192f5e01683148e171c2c5e5c30918cd1c2e6058bad099e11cc2368bcb17661c343858731075a08141064bcb86c6336a386c47308da1c325e0c42307c20f742e49016977b037482a4bb180a63d2225ac4cf0969012e00e804a97171a347d84b39826231e259acf1317622a341cf8a8496170b542e3866a927301d449c4aff819e123c7e84ab580822ad256bc13709112b4e284850309712b467778176956b13d41924a7d8b9a101a53cc4a7093e145a3cdc5ff065a03ac3cd874f213929b60748f8720be4272534c4cd216d299e71a8e2106be34ba2c9c5930b1e19aa525c5c90cd6164c204470d97661c341d54a4992ca13a401d80410af91cce27581748e1b1ccc3864a338b12161c3354a2d834e3efa50ec68b1e75022e0458f90940f04dc343879f1e36122c22f859693ff170c2e084b8815b04b405649f98b8e3c8c13b822b211d27de09680890cfe150c1d086b293e70a0c13f851893e309dc7f540ad9fba02b2144c289035d27be1d989ed8a9e1a442bd4975867e0e4a4adc3ff12ab00fc193485d8b8a101a028c1f5056e0852027c0510002013a429c85312aa21740fd897492a738dc1f88e1a8317254c4ad81970316359a4a5c3211fea2156278866a90a7215410381fd10a521564a581ff10a927ae59781f10ab63fd24f4c68d0915279e851801b1f9600d40f849e582f6063c6e641f3829207ca4f1c05719a5277e09682e093973f7405549c9835a13ac28849c5895214424ddc4ad1d2926e6254803a936b016c0188037072126a61d090a692a738044a98d7292bf00dc02d48e18cb6193c2ba48d58a12140c7b648d38a0a142c7b6487d826e212e346853e903313a428a47eb8322266a3f0c51f21911d4646988e103fa235a370c2b311a91b7e46b8979056a257a272c6df14590f6e3f587e084eb2b0c52b82b7123d030682686530cb60b1431d884b09ca030443e8669108a020405a8fc308c609d48178819208a3bfc247427590961d4416284e50dc2194c06080b513523f0c330901704ea0f6a4d4c84b058a1394060884510fa0be447883db103126962638bca8a3707fc28d48c7838a231a3fac4cf0fe918163028fcc843f185410f437b8a920dea4cec0211781266e2648bbc931f172c6db495d8ba23172486c4f51839139632d865309ca136431c4875921a21d4560840b1569222e445898f12ba299a4c7c25f04ca28724aec263140513662db84d892b7370c0be8d7c912b22544ad826304ca2802277c4ef1861256e50c825f14b525661c18b3692a706046de494f840607f44a749499c0637e41b88d26928b404479649019aaa24041b1836b06a235124a1c943128a0d8c1b58d34928b34e41b88e64928739f473683651a7d244e1a88e62920738046b98dbd120637e240ac5e10bc638e23a8c0c1109620541628751121615da422c0b50aed2056060865b0ca621141628639121616cc06d88150ca6242c7e1866111e2405c33481d30296118c13a848e90eb24342088874921b) (ReplayFast.packedGroup 6 0xeac05186870d221a34088813b0b720c341d88aab158a2a441d68ac887630ec409d811101461a1c3468395075619442dc86950b321924083864315ae3e5421b841f065624545268a93056e10c21d8c13b01461a1c3468395075619441d88ccd0cae11ac12e813715ae1ba47ca8423177a025c39f43ab8222028c3288aaf07c23e52088c11107562aba218c623202a40d2088c13b0b16028c327865108e211b424284310232044424d840515ee24f422b8cab07ce0c3462a449b8222028c327813b0b16121421881190ca211c4236840515c1044605183950c9e04ec2c58485086204442444485814604ec31884690756028c09d8631086e194c085864308e20e543488695090a41e41c58391012621b426c849b14ee2b8c49f88c1056e01ec10a449b8276166432481070c8611c424d892914c20adc17090151f2d126e09d8471074e14d424d88b889b3231458883a715cd1216051813b090a0eac2c584a90cae194c327846b072a33a4787842712aa049224dc30d07090eae051813b0b1619447ca40a38e76028c2368aa686ef12441c240a3872a303405140c788e224a2051c0a30baa031c09d847108da0e541bb849b127a11c42368b0d08d6116458d84d90a9e28cc1d585b889b311c42368b0d16121d2c57043ad875a0caa24dc37708d10eb629a838486ef11bc2368471018e2c1c09d846b072a18241d683771e1e0e2c0918ce914660f7a1bbc47108da0ddc41f884110210eb609d83ad09aa134462243ad88de11b423880c7160e0cf409d837715c2182441f88410b5e204425c830d08de11b42388b0708d60e541d6849b16e613c42b983911612024c1d388be86ef11b4238813b0c6a2b841868376881303cc30a82a8850f0a1c17340a38e7611c4063846d127a2bec09d85b305062c3422c80a308120adc1738a748813031c39d8afb08da11c449e813b0b662c3422c80a308d230ea051c47108da04ec2d98b0d0b32192408581070c860abc11486231e461eac3d68a250d761c1407e80a3058229d2051c079020e190c238846d176a0b7c051825f117e26640498ffc870f13a411e40c7870e11bc23680c7156d0eae2688572818f031c08a8c3e870f031c08a83950a7e0e1a1c4c36516ed0e1e063812308d604ec1c48a3308da0e541c3840907160bec41483ab1a4112de54688a7074e2afa204c65907fa33a21c3c123023e11ac1ca866b08120be418e838708da20a43a9842b86562a32204c40908560e2a1c4c0c7023e19841c484068763129425b85b886ef0ddc1d8449b88d60ddc1d6866b084a0ec662a836319890eb658c836316390dde1b0836718c104fe26885b8818f031c237839518d63f0c78a8ab8818f0e541bb8f0f07561bac1c28377072a3c3c1d5813f02760d8c063413f872a0e4418e8f0f067a0bec09d846b08da04fc40e84b9075a161c090840485eb04dc820413f85f6162c20f84b9090e20da063cf0f07221bac18e82fb08d62c6451983ad1f6a052409f814d17c62efc5c78c110a4213240638c5107fa10ac33540c788d62c64519846f08e20bd41f28585018e31541eb84250e861a7c33586cd0936171427085b918b631e426c43ab827611b41ca84d509a215cc1c283ab18b615846068abe875704ec26a838509a211b41ca836307622a342b08487083e0f9c658438598c20f9c1f88cb7083e33121bbc13b08da0e542a78385075613542688377083e121c55f8a8d0922334c630449186c6158462d43ab82760e541c2858b0cc233342a98557092212e21bbc13b09aa134419583770a02312462d8561075514062808c1d191e2e5c2b0870c8a031c5438487210e6232ec5d98ba486ef0cac09d84d1192a333c5d48377180d0cae09d84d5065632541a68c60870b198465a8405070a2b6a248c661072a207437584911f8614fc00b8113080e0e14480449188da20a21d6c7530cd63c3c2e4833d097104ee303839502763032195c35106c6312209dc60702761a1c346870b08e626cc54a413b872a0eb4248813b0ca233341c786070d221a34288832a871f12a4256831d1a410cae1d686070d22124434383950e160cac09d86530d1a0e3c6678aad0f062a1a1c7caf107160c74375851118b904ee30384910e1611cc23883950a022be4329868d0d221a1c5798b13161e2b941d38535118604ec1c78489083e1da465b4af98c0e1cee1ca8c0c8a03181c24883ad0e1611cc23883950e762a8c2ce8501090e14fc22f811515ea2bc478745018e162a8c2ce873b0c0e12441d6847308e21a443438af515ce14041c78af18dd62b7a551c47115451cee2ea860709221c2c23883950ca6121c7e1845f15e21cec2a78af90a0317542ce8501074e2c4256fc3f507e60fa462a841f18a1181e239846d0c0e2a6a1ecc3d90b923342303c491075a1c2c235846d072a33ac17e85db07b220a45538adf1a420ff418e875309720cf47878123012619ac4538607157e0e9c546460788d611b4303868b158616745604d2195be0e2c1c8833d023e29f425c4ceb88e211b46758ab095b7046408f8adb086933ae2488395196a33ac330865b070a42542024ceb819e0e5465a831d05f212441d6846d080a19642e48ce91e1e0cf441484b899d3046c1c38434996b100c200811f0cc20e42557c46f08e22aba657d04905bd328e1ca8c9b8d0e3032248c46f072a))) (q (ReplayFast.packedGroup 6 0xdc41848e4506d6391c28e81a709d6052417d83731c960f4c28884990cb214a47b68753097211842c4908e8933011c6098f19093114765f681d487a70dc4184835f1c8a304c023836b1c8e13ac0a482fb0ae215bc1e984b9146612661f48e4e87a70dc4184835f1c8a01e429681d4803b0dc41848e4d09d605241af8e4505f6011c6098499092615fc2c0853d1c9e12e429285291b063c6428b85110b7205e42af86190ec2266a005c30906e2340400e851d02f2360c6f887eb01421b0c36587390d46002c1e9451d89d60dc41b583091c8e011c60983731c960d7c722851d1f7e12ae28a85710ade12ac294852d161618360ba8fa700723c22255c56f0ae213ac0a482fb13fe12e4255866b0c1a1d941d984608a3b0c241b8851d1a01181e27581a90c0e188c24f86628c4700d47f4805b01223c72303c0e1035233fc7e485168bb737c436d84868a3b0dc4184836b1c8e0d7c722851d1b06390c2ed81911be1176e01190c5133515ce28e86ea8ad71604534456186fa0c9229ec5131cb60c34726451389a2134c72745018b8e27c227dc21b1e45136614282e489ab049c03d8bce896f116c07e86b50fa6074a07ec0e9056a03f2255c6830ade324224dc19918d11246248885f040e25e2248c203040a226a243c1df00bd121620f90ae88f311e481b446b8952128428b442b876e14ea1f1c5950441041610383a10ad502be0748292815302a408280ae878f0054590818517090ec608c82a8842b19d4075844904290e3e04489a886f3191414b42878d1e0a1a173c69305cd09161d28378827304e413e41e78d262fda086c15b048a091c086864b03cd0e260be817f19e50da64308dbc86c316cc2fb431986d20d9c6a742ef89860542007c1f5001d0a5614a8d351a720d3469b4295852a39941a98e62852b0d9414a426984d225bc4df81f914c909a64a788ed131907861b181e0842f12b42528512841b2a24548840d150d07ce0a581f283fb2e04486895c83570b5c34885510cd5030e7de8574808f2fc400a81fd03562cc40c2804703a608b406141fd83fa01546078bf1008e08345f08c5f002a0b4c334865705aa0b5c62c85750ac626dc4d5828d047209a461a41ab8632030c0d582ee8187317c5c684c9008e074c0fe8055181e2f842908bf1041a0054611823902a21b0c11986d5018631940dd800d042d0bbe02381d303fa01546078bf1041a005416a82d7128e08e4134c22d184507f63ad8047971a2fc40238b5d03fa0284598831905de0b5c1699043188e317c1af851f002a266c13486c30ac61b3c38a8c5913fa0cdc62083750f4107f60fe831997e200540bd8b8c85df0b5c1699043188e317c0238b5d06be2fc400a82d505a20bbc0fa815b14050bbe16b82d32086311c62f804716ba0d7c28f8bf103fa07fc5c6826989921ecc4cd41fd808e2d7416b82d32086311c62f8b8d1336008c0d8c7930d95011e62f82d705a6410c623851f17e200540e78069186a2e340bd84c902a21b2c35181b103fa0d44626833101062cc404f802b003e011a0fecbf1002a05ec62f84c902a21b1c3c082d305a2206c29e81fd0c32241c15a8a2883632fc400a8b8d02f6073c61a8c5f09920544363878105ae0b4c8218c470a3e06c4134853c83632fc400a8b8d02f6073c61a8c5f0992054436386e709f6127c253806905ae0b4c8218c4702b20b441a88c4d11960cc404181ad0362027c105855f05021442106c01503be2f820f0c2ff1d9a0d941b08d6480ff09b47f5400f84be056c6de4007924e2b7422a8ad880072e8423a847b05de0c641068003000e31cc5c88b4103c2130c1c7847508f601fc1a583a907420e22003c20d071e000c177800f1606322c23a847b198e001c18cc3bb1941001e003877480ff01fc27e87730ef61a6c36681530f1600045a08b9116ca31cc65683fb06310bbe577820d841a3c1462b420d801e133c1778b41041a11dc23d8f7519160d5c663420d87620832177c00f08ea11ec1f1847b001e11dc1778f7519150bbe65084cf004e0d3486c400f96e2003c62b83c7198e0dc45a8400f801e3c141c7400f96e2003c5b88023099e054c365871105de0f1e1fa83c719950bbe1778cc687630644600400f98ae3c1400743ad87de1e247e784aa871f000c0c98c008427084c0a9432b8d2615d209dc90d013a2ad2051c0a3061a04ea051c0a308e611bc1958a9886ef01ec566432b871e028c2398a85093e028c1958f5f06ed0e3e1ca838f02760ec425483ac87630e541c783b1091a028c09d864908e6041c3218471085611ac535893115ea2bb42cc8459056e21f4579898f08620984510446b81460f62215c395071e0eb409d43b18d0e117c24343ad826e14fc244884b0c6216e21c4c3a7159d0dde1bb838918c10eae078801a871f11b423980a315350e16037834686ef0dac1b18b5e8223418431140a382760e5405184d10aee028c09d84d109aa0ddc1d5846d157e04445468491070a2a9a088c0a306ee11b421540a3814619441d68ccd072a0ddc1d581110ca611b41c783b1105212e419e8f0f012612da1d8c0a3022204ec34586850b710eb62ed837788e20eb454483ad0756028c34a86870d221a34088813b08e216e426a84d106560ec457e837716210ec609d85990c92042c083864308e22a8c1c28535127e29dc15b86bc875b) (q (ReplayFast.packedGroup 6 0xfcc1f883e51d811f5e1d9887c8f6705340a586150559192e32588528e77006404b809b00351c9e6958e1106e2389236bc6d70e761c9a3d4c67f1705112e22587b886d30e241b4472d8e5a403c3d8408b83f6022a3c1c60b057e3eda386c0c10af10fee5808e971d1e0d5474e43c9818215d21d8c54f0ae90bee095857485ef058c63e40198f060bdc00c82fb171620aa17dc2fb10490bde17b8824820b150c08240198f06209400c82f78816208a00cc82b05ee006484b83b080331e0c412801905f72184418401990461f5c17b8019103e020c20d880b02521a3463a8079086e2084417867f05f6209c3d987a920d620ca17dc783104a106419684670b660bea17ec70d07ea0f9c74142f987760f14049839285ef216440f82f705f20bf41e4886b10960d7c4388d4887930be417e886d10be0d646b183fb1aa50bee42582fb05fa0f241fa8ed890e30fec6a1484b85ee0be417d82fd109521ae1b8835710d521b617b82f905fa3afc1fd8ea690d70be417d82fd1aa20fec6ab4861881a208a42fc2f905f60bf476b83fb1da121663c1882490973aac1fd8ea089ab0e9c26a4841865a3d6a41fc5c70be920de09480eb01f515ae011856a9053065429e4811a0ee2eda400c4cf18a51fd626790a487630064041425584360954129865907611fb632c864f0be91f4e3418d9c85cf0b0417343298cb218e20c5c32903151ea622f87a88d6702241d08543040a13e435947b385f60bf44008be5104d1eb61ab8ed28f530bec17e89b08f2701ec07e4789843608d23c2c5c714451e0e17c82fd0e8118fe04e863e875b132c1d6477b893a12a428180c28eeb3bec8324693874a2932138c89d0402293209ac1350d2609c47b24765a0ee040a393c765131902fe3938b2f1df6035405f8ab51f2613bc09d8b91006e0be402d82d70266049403889e68ed3104455f4727817e0b5c5c8803720ca2cdc0f8811b022a02447d241f783ee08044de40bf806e02fc02d46358d263202311c59307c1144e4b681fb12990ee61db857686f713c42e8823c817f1c142ae80bf006e0be431183b71e5e26ec192837b09521a4c061437b806e188c1db8325095226ec79783b9072a144c05f830f05f2295c52789bd06f61c9c3ae80c30d0a29743da89048c4702fc2bb45138c46144c3b480bf0ae9188e16c855c8a270b64289855c887710ec229844b1269144e05f88450cae04cc01b857701660edc5b583250e7e3d1c0ea413988222a4205fc13905f2146427487a114f21da411e85170126144c1db84a50af2195c05f8aff1eb902fe0498133017d04e609c841b0ab90a8629582a103990ca63118c2f0c6904e601b8139076e1e841948283144504e63ba81390ab91dd634585790ed3153c47847658abe1b5c10388588ec3233c1008a808eb71a0c2fc474b845a076a38cd0651eee1c6239dc203040222c236bc88f0dae25ba398c3571ce51c6629d81ec8b631fb43fa8da5097a368a2d5c5ab0b6212e22b3c7190ace306238cceb50aca3b22344c6890f091c3673383e91cdd0ca627885c506511c2e1b2802506051c1613d82e48dcb22dc4e081f914dd1a7e34f81f703ea224234fc9c1040221aa03ec06100f9061e34f8d6b030e368a34fc19302f63752325c7a90d3e192a36dc813040a1f1236bc20514c91a7e0fb81f5112d192e4388201138d0b9616082e48c6b188c6b481871b1d188e0c989e482571544095460783b6176e03481d28a7b133c517451d9c5e0fd470945138126153c1db8f0e89c3171420244ab9e662eca243c6851fa50aa60668c2880170c241b88df10552371400584870cba360a243c00b030e158c27084bd17910aa600584bd06be0dc41848e4506d6391c6f885631b0637c432e8193005e390c26f8bc8836b14a42128348805f0df455a401d8a1227fa005c371061239341b58e4706be39140058dc5005e0074721837d12ca00441a2401d86120dc41548dc506e60dc41848e4b06d6391c0238c1306be3914240802f036a007472483fb1272377c7a585db0e3900be184837106d6391c1b98e4b06be391420f8e49090e0dd41be8e4309c600bc1fd831b0e3a1b347968d82890f0dc4184835f1c8a01e41e9c53b03a90aa618483711b8a0dac723804718260dcc725835f1c8a0f4c20c841f084a392425582a91e3217bc7278e3d0b020fa4243853b07760ef46ef8fdb206237c40c181df12a1121e1ba837d1c86138c01783fb0e320c6a154c37106120dcc725835f1c8a37141e9841f1c92109424c836b1c8e144c1ba837d0702390c271802f07f60c6c38e86db0d9a0aa428c81791336360a154c30906e237141b98e4b06be39142be8df1090e377c82182a9057e11a2289c37106d60c24723835f1c8a14ec1dd83bd1bbe157c04f8df103be121c36b86e5041605ec6c144ab8ade0dfc1dd44618952128428843d386120dc41af8e451272377c1b883091be2360c0ef8f7e803b164c866400b86e20c24726836b1c8e011c60983731c960d7c722814909d6002c724841f219a06d425085930b1e15c424085111eaa1182005c35f06e20c2472283731c96304c0238e4d0c0e00741e9800b07f22cbc1fd8e428933109c23143d386120dc41af8e4506e6392c609804706d6391c27583d30a2612ac1b884988a270dc424c851687a70dc41e9849987d2144a1e9c07906be) (ReplayFast.packedGroup 6 0x17ea2cac0030b291f7e00187de8fef000c8194033800600ca3edc003148917be00185ee8f9f000c3e746a980063c62335c0031e3d0686001866a824b000c092419b84ba06840cd87da8ccf19bc65f465582520ac46578fc48b6b20342fa45a7800600fc19244ff856e2ce2259cf351e5511ee25484a10a29030e50a815b13ad000e0618b95000511de00f84fe88eb007c0bf883488730dc437c428d87ce14f20c0c28d03010bce1798aba86cf13342d3434f8b6a24920a3c265028d0a46008805a8187030c23b829106170c2c22787f6861724ac21c89268187030c23b847b06160d0a061c0c308ea11ec1dd834e8187199c32a8575096611ec23b80c306863c141b38c9689670d6c1aa8aef1e0a318a061c6550616030c1b38c9706aa318a1b3c36d06b6312a1a7c34f06ce0d6c642434f992e0d3c65340c3893e12cc2578f0501850c2e24f847708f63dd41a2830b0d52318c1b98b608d530db41b78b78852311d423b8291126e24b42208940852311d423b86a905222b62429c6612061212e1368258908711443dc4841811215240fd81e2907b1a142bc483b8b5a17d22dac8fd120916b62da85ad097120e634288030af120ce1b98e18906317142fa4131829a05240984793824e116c3c947bb858a0de2394c7290f7500fe01f8b26905f01ec7b147eb81e6185415d8d708b3f0af40e3859f097106c6050801f03621faa252c4ad094a145a021c4ad09d613a4021801a90571424307875301e9209e3a982a501e9208e30486388bd713ac0a484d10bd63c64519852b097116ae2768854803300642d5477b80321dea40ec01920cd10ce00c8432803b006400e475380321d4a209c0190825030e00c80c2875700641d548178032279a409c01911a5203e00c88d4901b00644ff480b8032402a403c01915a5201600c8a088a8f00642a3480380323c5a0b4c01902d1123e00c848e8fff006484547fd80322f4a3fdc01921191fc600c8bd08fd3006480c47df803241523eec01920051f6600c8fbc8fab00647a747cf80323df23e5c0191ed91f2600c8f008f8b006477f401b8032006a25cc0190971092637f86fb0dda1bc412447c38292062c1168378845f0524117818a8b07160c53447c184da3eea121c12d04851ef61f9880a8f7711144204215856e08520f0c39503c10e260bd8388866b0d6419a43d989520f6225ac02709691ece04c89e28f530114592476380d2409a1e3cb17078d1d760658bb0835711d40d540a381462fea36dc0a3189d1ace0518c9e8d33028c5cc467d81462da22c2c0a3194910fe0518c82873b028c64e438f814632a2175c01903ba02147e542ad89da1d8a053c12f014d0a4622b88d0851f170466e427d8a1e330213ccf93187906261b48d671ae6062466f422f845e0de2121c1fb05c5090625284ad0a2908ee22380ec84331a1c81541f38d2230320ded07308fd06062c281bd043102163f8814902962f7c04241319f761f72082c26d029a05247dd40ad819e2172042c0850fe207cc4118181078102163f8827d010a2e8c1ce838f073e06043e7408584fa02b43f88105029a05240a58ba321463d5c0f587bd0cc21504329865b0f9e021408d81151dda0ab4802867d0f8a04c43e187c108da0a3c12082c50faa1eec3008131059a11b407487b508aa1d7459c86f10d3208ec14b4241859a05340a4814b1c8237a41208dd0820b041405687f10292052c85181eb0ca6045412182eb0fbd090e3f881051012428c0a5814903d6045413c410584fa04bc04f846d0fe207cc0a4814b052210fc10386b3104e041485181eb0cc215040428eed04861fea359c7f1052210fc103814d029637cc1468ddc887f060441642918fe209f4148814d0292052c8518f5703d6196c7868806871f07cc0a4814b1eae20f2148c12f03e6081c1478fd9020a200c3d98839087e1f62082c38f020a0dcc40e428f82960abc0e9427d90461fc40f9883b015a1fa40c088430a8611cc0a6814902962e8c85181eb0f960e7433086530cb6021408d81151dda0ab43fe8805048640144074243859a05340a4814b040e19fc0968df31bba36fc120c28f05220904121876e830305240a58f56815b1fc40a4814b1eae1fc40f98ba3030202b41ce87cf073e20f2056c7f1029605240f5811502f222d410b827d03021fc485186611dda052c0a481eb010a2e8c35987cf10261ffc100868104be3da402280ac8d6706043f88ba30cfa1acc10186da8d67052445a84f70fe2052c0f5808517463da46bc8dbf008a05f46ff87a9015a1aca0c0c7f1174605e441181f3029220ec42187cb040a0e747b48d791b7e22d40228181042e106c4fb880e8d67208c3f881f30f8a2034407867d025e0a0c35988168f53208c3f881f30f961f243d487c4873b208c3f881f310560e743e5482b90461fc40f983a9074220ea413cbb91fb20e761ce87c8904b11547ec4629811218a20f9c09d0ab607ca411c7f11746428c0a4906502963d5c0f581150ca6366a00bc0171eb120862298fd886f3052c0e9424986f209223d9c0f30f6519060a6814b057a3f02314c67b015902f600c8133011e014c845900320a1023e00c80bd1fa2023c80146278c521904313481f89d606a47d747a982620e742a187a88127024c86946a195861a8448f460f8032183c3098ad290170fd41f48eba87cb))))) (q (q (q (ReplayFast.packedGroup 6 0xdc46844827949629320c6cc2703191e3e06790170cca21c2307c6550ec9119630784648ecb010c44446558caa2e8c7ed855113521b860e0801a8cab1b7c02181e72156062c55b899f12ce262c4b988df0f1e19d453286548dbf010c50446a1a12617e2307c6df056e0ac44b5446591ca1b8446b43b988ae116c582404384fe010a13ac67b0ca9024e82480fe80a32b0c48f8a570eca247c7c38a368087425c021868500a20de4099870d0126020405a87c5116218f441184628127076c028c2c50087425c021825d026601440708093045a40fc0ed83b90ade3c140e9853b08ca29e423482750c1e3e9c7d084e507f62bac4968a6314822b6433a84590ca9183e84b84691f8e183c7f18b3c84eb262c4cf88df04ea25ca307c4690d4227fa232c1db06f2020484b85030bd2142430781c312ca209c40643b9845a0de405e405186121d2c2bb8081045a0de43e2894f13660ee4422903f212e010c0e9853b00a2154444090130ece03cc4c5899f11be25cc2328275856e0fea028c74b077208b40e9853b0aee02041bc87c5129e26cc422903f00f2425c02185750cda11a40288fa109ca280c546405188d2039c13a8aeb15b224b44c58a6313c21164028427584ea0fea501cac3123e260c22d8a6e8187030c4c14979802626ca307c3790d16183c59e852b03420f1c4c1404384fe010a497c97914b51efe1588a3c844b1f64501404388fa010c3428acd010224bc1bc83c915a208943df8fc712ca3efc268882301e91efe5688a7908fa08943df4ad186f2203c2f68fb6959f02d4386492f858a010a0adc96d137a056c5004139858a16cc1e4880f1f6d010e5668acf016224bc14184a501021f140708133012629e47af8f0508fa027c234844f0fba010c014851709762b4409c8a8695a32fac4268d1b1a2e0d5c6914acf925e0a0c25280bc959b0384099892f050629e47fd8887011a23e250cc9db02b6286255cc071039927fe4ff8cfb1b8205fc6bd444f88fa41f4227492f81c20a0c8498ab91df6405c4974ab98ece2ade4bf8411130d24be23e8874889f001c226844f125d204e40981a0944b1d4c3ec81a08ef728944ae463b817202cc092447988f206822f7c80f0bdd1846345877a844b1a1415e860b1f6e18ec1128b1501e6118a259c2a9026622443088172830b0da46b98ce1030a35a21c4c35709650da61b483890322063c6764a4580e2006a469cbef02f62e221a2c0730689233e46988cf14892abe448817293ff27fc677817b19cd2a8e32d863a937f19644df4a818b1a1f6253bc15902e21f6e00a87da94eb26244c1845511b129be6cb8d0f03323a6a532c45114c929ae10d8cc288770c2c5748ad9088624b2185c43b0615066e0cd907e94d33dbc4314a6588b6237a519c97b14662732530ca8914c22a42438c87114fa12e2475c55111d529862078a8c949727344bd800f141929166bc8dbf02fa37fa00cc379003218e2254c49d095216e2519c15b141928be4bd8a4d04be14045064865952221944bd426f84de1e122f9c68b0ef6424c2ba85f30a9616b2514c98112fe102c4c14a25956a2e02510ca8d1526245422a8a8d1fb2293250acd751c1a33d40cc8a148ba7139c2e94a159aea383467a8e090986007c5fe4a09a126288a386c6850e190ff61fe81a0940714bc25c485f90be06b24ffc191030a35ba4fbcfbf210d213e26584cf109e36ea4f8c06b0725217e275885e93cf016444449e584c2269a4f1c1e90359271e33086530be927162748a7c938319940908406937f14bc20945cb8cb214bc2e549bb8d0a15d21e4c685079102ee08b8123017526de001832690db26cc43680f48c671f6c42f462f8c5e18ca4d9c0b7016204924d5c03902e926a60088816933312a41ef480d8aa2077404282d70d1620340d0498d8fb605d24bcc41114a111e623c85cd097118ce31981a08b97173c2e584b892df14a40d0496585ae1f143084955902618ea4a7c6570cd215d24a5caa71ff224624a3c71b206124fe6f28de3069a379a49ec53b12011d6e49586590eb5151e1bc86850a8e15d249ac159002a04943e4885e925716cc341863892531a4c52b49278326064468847cf901a1f3a071c6830be9036e07180db0249241e38d857a91fb21ec4558261111923c632886610af1166e28f859a853f075414f81da91db228c0fd8a5291ab295c1308a1480fb008c03e41018a3e0402037c07300de2152469cd8b1bfe05ec6e548d18a32106c32548cf8306063c6b648cb90ce22340fa885690573fac28084e70a2d004e00980110a0620aa0d1c25f02b6068a307c2d30c1e068221ec455087a2472462c0ef0035230606b80dd1171211e6b088471c4a0d3470c43b7876e3c52369c2d5019a0492308c133012204920d1c1a30da63d4219ec33d0c2230c41c941cb839603bc80d48b990da020a45bc3f1082922d6343900c916308c4072489b87fa108421181a10006256244bc4cf18ed224601e80390249030e16b82d5018600522c4c0710249161e14085f682d309ac0b441518b7205442c385890ade15c40d04151938a16e201fc4c902a1000e001803e8bd7000c2f545ab800616aa311c0030c450f8e00183e290e3000c525486d80063d9a2c9c0030b2521ae0018a3290c3000c4a5485f80062b4242cc003161521560018f1c906b000c5b945fb8006) (q (ReplayFast.packedGroup 6 0x98e1318e6d122639921eac3d50e61235e2528aae84b32ad412c4255965e09520bac0cf170229f40ba48cf8296149c2d6488780862cd2418c68b110d138602180170d16033c7b785c509c220c408b858b144a42ba465c043077922be32c85c10449224608a8f84910f3c8c2e3822b0be921fe6c083f51aed216e66f86d919ed0da61c8818981363f9a0c2c189030a0da4610484b906a12e212cc95d06422cfc2788258908b25ec42b83a5130520ee81684b88c1b13ac30647d381a23e9a024c021009114ae26084c71d0d149e293852b0d5116a649586590fa5168e1ef82fc892716a424985a289e722447f344039e363bec200840309e630a241cc1fd02de24340b880d314f91cc641c8a31056a2a0a1b5ca93149a0adc48a431986d61cc453982b51455078676681e106310dae39882b70562291a18cc3191d8a0dac6a5483987aa2442419c3ab0869172e33085ca868712bc1a1409181222f7a3a8c7511a5220cc70b47518ea20db41b78d308ea338d41b88d2e8e4f1d4439348278a4a25ba40ec41f07b920560ce818f1b61202e42c898c876f0edc6c54353901620541a98d30902b0dac1a88d2a901734b470f835f1c590d4e1a98e2490131a342f84807938211e23b2cdf91ae61d9436c47c98e321f223a8c751207234c23a8c357100d07e63ba907883eb07d40fc82030ea1201e1af8d288ff3173c7f447f1894e127c28a47db8b5a271a372c6e510fd1f56554897f040629423e4c9390812410a0fac1f5121d1bd637a8a8c8f8325ec5268203151d003e007897e8f7725c44cb82b711b91ece15b8a268ec71d8c4a947659faa38123b1c3f507e6385a398c8ff12760acc484472d902a38042ee8e048e1b35d437c8e068d3f41c43fe41f58ea207d447741f98ea207e44734091a15a00d4855809103dd09e648684f504f111de0cc84768cab428c40e44338c1e10ca14fc45b053d154e30787f0867b183c3ea417d82fa19520e5c5530679025604a81ca8c77032c3d9460f9746005a259c41f09420f82252c1590fb511962389062877307ec396429f856a29b214ecd1f003509be22783b9126d098e13183630e61098e73b834d1cf9089602180170449051e0a38a0504c629c212dc2eb0af9053634f814c83ef010c00b8838829b25c442d81fb12a1003e4e88a51001e284205cc1f71195023614880828087425c021808d1e4602e209cca15124e338c0cf8d98817302e402182d5019a1294021808d11e2330a05cc043017202348498cc28173023409c804305aa02e45ee8bff029a127425987c0829b27dc28b40b98272010c0a680b3017229e4369825b03aa0a7c55c425b829a15bc7ed81c1102d05360468da1008623c409c82d504b613ac5d784b2811b119414e808d00860b542e380b1010205343e480b7024a1f7413785958d1615bc00981a0853b010c046826f08ca010c04685c70d16053416a856f03421654403852b03a902362328043019a0b5414e808d0086033416a8465094b26cc05a826d1f190236307909308ca010c066813905aa075404684a5094e2f74259884a8c1f119409c804314f2033416a860f053b0a6c4d9829d0546074a307c0cd029a0b5404687dd04da1d72046c13303aa12947fd8887011912960a6863b091e01c407a4465829a02f2218c4311a623f5c69644318862384c1b88e2c88630dac1b28e188537075414d81da8793362c29e8e64876f064c73d41e78cde10c20e2cd1f101504e674480438272010c0e28081026601646ec8804838b04e402189e68273010c0f381c5027222520c1c995115e25c209cc1830f7604e40c141c588ca0f2404081c500860edc09984a4876f0f2405a83b688cb07140c185030a12119416b8ba30aa2183c3e74465838a3e9c0c183c90102010c567818502661d921e4d04d03050ede3868182838b0f240c1c043076e04cc0c18081038a119405a84a5894a2012232c183038a0edc0408043094a1ffc79843b78306071434585030a120edc16b85511f8e183c2bc8733185225e440643b78ec6060c23280b7076e020402187658fc620123b1c1c50306119405b83b700863e9c04081e7100a02143fc800f1011119642283b78d16060c05a85790a9623c423283b7038a140c040804303ce3e9c3b187e310751d8e4678cb304be1fe43ff4465904e07147d381830a12010c0f3818511ae074c3b183950eca071c23288de8ec71a2c1bc88f10af23c943ec8ce50ec5235e02181e7055e235c1ca88df94ea260c59c896c91af209c422c0431e61209e0c1868b016a15e42a581c500861d940c180810d160edc05a85791eee07147d38f050086079c0e78845010a209c49f884703be372c6e783631b9121160c1868b008602d42bc854b085607123b2c3790855060e0c187648c1f070c7ed442b8a061a2c30741838086079c2158845112905f600a817d03062e12422c04303ce071440f8fc7108a209a469cc0506e22d5a422c1c51e0a1a2c1db81d50a7611a43db442b838a3c1421546df8d1617d2215c04303aa10ac0e2881f1f8e079c413465591a60052215c94308561f420d1c1f50345183e00e883a838b07142bb860f108a020402180b706f220120e2c1c50ec9073646c8989056e25b20e2c1cd0c1e07440e283790ffd183e15d81cd8c1e15dc05b86550dbe010c0cd8a68811b02340e648719a0a) (ReplayFast.packedGroup 6 0xa2c3ea835d07b604e414687be813304cc3a58081008609fc1168379050609ec3e288b11366074c4f9826d013218f434b80d301e60a942eb826f14ee0304442876307d5034e1ea8319000e1622060c0430ab902663a58043077604cc040807913e609ec136827f04ba0e5421b846908c60304162837903a61f143f489b31162039c24c84231046110c01c80d30cda02643b381f511250f561ea843a809300ac02446e589f225c44a888dd13261eec38041478a3213e40a386e51c0113e627c897e8fcf01643f3848e905b217c0db47ff94a228441308aaa8feb2b2452e82611435126e4278da687c70524020801a87b73a4c6868d9509363a62151c2a307c504c6029801b0292016411b818b02621ffa134c85b00921fd20fac26907b63c2c0fa4187830e159c4c247f590b621346bb435d9a16381c4378d9282731d9c6898efb06ba04e449385631b3114c61b687f4809301240108530868b109c1a242a7854e0d7c7574583965a2d242c18b2081a7100c069482b930a14d44c4481580e20752077c0ef0ffd1c062a28700900f386429e8d7e8fef071c0e943eb9c2e14f46bd439787ee0fac71941ed9f3e26ac0f64117822e0e5a1dbc7f7102a0eda3fbce2b1af2065c6ff47e5825a3f7405247cf85d63e7a06cc0df01b222e2344ce3107de38da309c2b5147d184630988ee85730ae434444ad895a18423e5c017008620b23e4c0b710d91abe09386ae8b2b19844df411d823a1652320c1491269054626881508b3f19042cf4465859a119200cc68300311efe1fa8876875b39e473f8e731cca0eb469c47bd9a6a14f4692451382c625721e4c3c90a2639fa2b5cdaf1dc6357c2b58ede8ec3297c2f085e31dc900e677d863f0071026e788890d013512462488761134111060b284408f6705943fe422f845e1f8a398c89d149a081c54743918e760e42383c3ab07791bd60e081ea8b4300dc4ac44f9955213e4555449d84fe080a19ecb7f06473e4c19e409993d6026404e8322867b0cf455a849d187114e62099016888702c44c841eb85d607aa220c1e90ff90e8e29c8ef3074e0e8c45343fd867a24321f6c3ed122a2a1c2218a8a87db0fb4552844712310fb6220845712390e5e09088b08617164c1fe42059c2a386c1f68e1684070c2c10288a9040622320a5c14b02ce07a43e7438d8bba16821c5c7070dea0e8c1cb430b90ae25b4103898484df0c2c137894a86bb35d467a801f1aea383467a835d1c11026e1c6838b01361f92102c2050402296219ecf93156a0cf44dc81ea8d3f31ec6bc8e2b033233e22cbc2eb1e110d3e3fd8ffa85170d3c2cb87b305160ad41a7460d94b22b1c15b8920807324340b7888100720e4a2e1d0b5092514e677b8a8e831b198c0c644799ca60d6469943fd87c210841fe8538887711e421d45a7915a0e9c56345398b260f7a1f2c3e50a71165e3df8a5c88f30fc41f98e90880b033c202865108f116266cb86d91d1514e63de8ec707ce3ba221dce9f07ea3a2a137c43b0882115c4a0400784de001a23cc6590cc211e2297c07b015110d61b58a20854f0d641b88edc8437086c5358659054d032e06585388763010c1d88576877b1d4c21a418391aa2b020a3c14703050ec61d883bc8a572a7c1308a0e8a2739941f78e7889e723dc130892289cb04dc348848a85e31fdc47382f089c3380c6fc8d730872349a200c7cb0c71000e00181250b4e025c00d4341941a29341308a9084eb245413a8a34860701b42c442f18fee20ea163c3210646129c16342e78086005c4aa41c9913a29340fd89cc831b0e04092413f8b8622ba069c0d3027d061603289f082bb01d43e4413f8136270a065cf27060501de03b802f805e0dbc1b88e84805f34fc1b68d3c801f06b400788e12126032c0ac80151f1a00bc34881370356235a017cf8d001e424c51188e10aee032c09f8fd30d0a21d420190171df600bc7fb90010b2d04fe41c819b10c5032e007909314460b9c7f58895112215f400790931fd60b9c0c680430abe02e44a689571bf233cc6de8e0102ba14ac010802b1f5613f203bce6d1cd20dcc69a40518086005c3e5877e801f003c0288b8b00a2003c2818043002e3e3444882f1026e21f4072856f0196139484787ed003a010c00b801b0efe119c0e4852f068201da05cc0b90a25003e028813f093a003c44881370afa0aa4072400f85da1ba47c6889105e204dc36984f3001d04fe028813f08d629e42b782ed0d22010c00b85171f7e1004448882b0afa003e0c2898713021034007440189d2139c4e28cb90802201c0898421091504fe0f9805081a321ac09f405191220bc427084eb00a220c406881710ade3e7c467860c80a33c14028414d91761cc445f840d1191014627084eb05ce224402188e5093e134402888950b4605cc008808311f1014625080430eca01440a685a38aa21a7a0a6c8390b460532028c76510a2010c0b88f9f0bae06e446f82c500a224bc10089f5115523967df84e18086005c47286110a1213840c28a2891df071c15544e58466233c0e943d58632139420883d491cf071c25c48e5830a214246fc221046903462848043002e18443458a1d11e215e47d380d1150217d2306c68b0086005c3f685f510b2007430681708a27144c42b48c3844e181a297c06b039214ba306c1c30c191cc6208840b1185))) (q (ReplayFast.packedGroup 6 0x64c2618e4f10021b1c3c090cf1ca610e4090c76b1a65013e6c28df50096396c0c984c3009e340c72e85630612393c40086c50d3a1b0472880bf009e340c0d2804b1cb637d472e8563006a36140c984c309ea0c9c3cf8c7116fd013e0258d851cb637d43c586cb0d46064c027404b9bea36140908d3300460cf4681819100961b2c0a7404b9bea0484699833d1a0602846c281910d4606c40258e5083631cd46fa81211a660cf468180a1156a0dd40d88e551cba002c2b283ae83630d747278df5024234cc19e8d031b0a15cc72981b11cb90d766fa81211a660cf468180a11b0a064426788010d961a8c353871106ba1c2c72a804b1ca204ce0208132809700b4025435d9a663614729847900f90cf619e8f051c9e04846998d850872397219ecdf51b0a063c0708e3e824304841ae8d02824337d4090833d1ca10de66c2819102750cf60168d850322397409dc4c9178d0486020812109d60c9c09d81a7067904ee486813b09de073c784433d8f3e073c19e435d83520d3e01a805a8243307c09082348653130c0cc90ca863b107c49c431986f21a0c283850d08010c2e3288328853f18c4315886b1095029609680a4852b203c470426f8eaa0c1a102c205072e1a220e2c73b04de071213ac3df07c909be330837b072509a6244848b0d220efa129c8cb077509460d4906481a31aa406842419cd208446c6422f90222ed2111c1cf11bd085e75b8ea906b63aca0d1c36d0f5905d677c8e6907ce3a020b8c6531545056e1628546828f004402dc04900b504ce2748560826315c42b7830a8243012406c405184fe143c43a8691026e122c17a8043002e142c282805102420f7c098412180a2143c43a81f31e0a1a44850856f008605e409985930b160b54023814707ea04820a3cbab19b210e45bd413380a2143c43a869105ea142c282804310ea04dc24580170263075429d904d08ce0ef438380571f1904860bc8a87123222843ff807b0f790146287887503e63c1408290a10ade142c28281790086005c43a81370d22122c09084b90afe0bd47af81cf00f208cc04180510f9e089c24d806708ce0ef42c98047018a200436487870dde04c409983f50b4904ce00a8c330286307a098c04702620fd420680bd181104c629e80468243010c32f8017095e0f7c119876b00a21c1c2334105808603e653d81da81df2a3c44e83a11509030e18e8406817b23b44e940bb92f6258446c8857053e2622059c925010a245204cc2cd0592280204ac25102e10246093807b01f1023e3008464810b116c222891c8103248c52d8abb042a2b2202cc0950035014e329865b0c71012609980430092014c32b853f010213dc04c804500b23c1423d8519008e02ec85c84d1103202b41ef8a29002a0b5416b82d10186056c042840b07ce284c12f8c2c8103012409980530cae14fc0218099008a016405d90c110a2005416a82d705a2030c50c84110165014e02980490086020402c82410179021655389d11422068c5284081809204cc048828300a6010c13f8217011d01c682480f880a701c409980490132014c0ee80850fba3e22038c0bb013201c402480590bee08bc05e40718612026402c80bb1db60484029804900e208bc00d808101ae2154115848f01de01cc0ba8895052a04c2038c09900b202ec090805301ae21540a3810500361f740388175044e07620bac2530ff23fda0a3c09900b202ec0218edb0aba22543b24131949a2a441f68274824309a43fd40bb81c20262059c97f14a2274427c8aa70346284204cc09900923cc204cc22d06f2023e024808e812336a40724049812202cc02480990466242a04cc0590086146432b866513e617d2024c0b3012204840998043013e03941118f05008e0264458849b0a32175402483f5017501260238533002a01242c140bb802a2d241a58baa813304cc04c40b381220b5416b82d1008602cc02c80b5017643040a3813902620c24023413187ea04c209cc23303b504c616a82d1112a30ca05dc0e10167024405980bb00f2005416b82d10086027c18485b1018a15741a58b28816704cc048809982423eb2048c13900b2010c04880b301321d74120801b016a205442a4091813204cc048813901661cfc09885a100b202fc05a875d072a010c3fe8edb121a062c18c82bb04660b142fb872d0dca268c4bb88e312d211646788bb4826304e4059805901321d740998091019e217439f80d302ea405c3a0818b0b921f9c1f04091827202cc05a80990eba035c42a8319044e04c4184809082630164098896304a601c433085cf0b2e3fa2048c0990eba04e405a80b310aa0c641628233012209ba18cc379148a0742048c0590eba183c048426f813217dc09c80d71db6016402190ab028e062c3f18139091e0f7423383e48123006c0e0809083eb182c343863882730264448875d008604e4137824103e909be04c875d112204e444487dd04d31f0c3f141f58fba0d3a09ccffd1bb21f7204cc3090131034e84c8bc10e8103062d5832681330384021827f0266027c136827b13e61d2c04085b1045a0de40e987c50fd222c40148099018209a435c884d10fd03060e983b50a7604cc458804301a618f406085d70f820a2c1fd40d3876a04cc45884d706f2074c3f480291366120406085d703861f2445a8429084610144308043013e) (q (ReplayFast.packedGroup 6 0x241ab83091b4509ce024865e801300246ad8309054d002618480091d5d07be240863108d10026263804900aa020c68e8dab00d2007c6f784750a42375c0f7802d1d9e3ca427a86c30daa3fcc00441ef991a07bc06c8e74848b012446840a78b66029a11dc4c7219d087e26086c083470d8c0d141c9800219aa0c9c2d900bd030e2e680c2812f025c4ba417d85fe211a0a8c52517b5052e16b814a8197131c06541438092020a095c4bf071904460798615055503f61d3839b153903b669286f91a69017e024805e817327240db40a785020b140ae405f919a02e40f3805f01da07ec053906913ea3e6a076c05f014e41a453f8f9a817b042412240a7814e2124053814300bd029e46680b902561a442bc83b3072a072402f8017014e03b40fd811100f6273c4ea89dd088e0cb40c980bd135e0f343a78fec81db233405c812b0d2215e41ca83b3014e072400b8867115a227c0c980bd110603b411d88a481db233405c812b0d2215e41ca83b3014e0b3445640bd8a160b4c15f878305ce1fdc14f40a78392017c0be80a710ce227c39488a4814f116c15b81fb139e1e6c4ea405f919a02e414d812b111a017c41e85790d22295c05e8693014d02f652b82c714b9029e44688cd01720a6c095805f0af21a4452b812f0c9e3e6c41e8a5d0cde11fc3af86b7149a24144468a57025e297403d80fd144e0aec463808303b5017e05c829b1f36233409589bd002e0e5402f8a5d0d0a0b14302857505ce142c2828437097207243fb8a51144e104452b83b3059a293c0768a5480bf0e5414d8f9b137a0b3c05c88cd0cde017c52b817d0766072452a8a4f08de17fc2228549083a03b43958a2704e6193450085bb04d6321c05e405f920a233444683950f6a3ffc51382bb08aa0a6c7cd866f017204ac4de8087002e076c0e98079014e011430c827f05760b4c0db805f0ae2142c0a882f10f120a8c11a417d8392087c15782bb02fa22344828a2708b61e4c30086bb0f560a6c7cd866714a1087e0be88cd0172079c0e4888d043e049c482421f802e076c03c821f144e12dc482421f82561a447a680f30fd6087c30881930a16104c2e9417d82fa04460fd829b059a2774088827d135d0b361628218853702e40f388cc82fb2124094817c84fb185415d88c70812020c14d417d919a02e40be81e790a609f20bec8cd0d2204dc2458437116a02e47cd82cd03f605f44e889dd0b3a04440f389af04c21fac4d342cd9f3619ec4668691026e122c21b88b505ea02e443388a11092227c456859d08e6152413f81e711fa09643f58b8111063cdc05e41e7856e19ec08181e70dfe19143ce819309ee1792163c451149904460e482b31f3619ec09681fb0c0223a422d807b01d204442ce89d084e70b3433785bd0c99095e33b86711591065e6fb8e0d032e35d211cc2390cf219ec52b423995821a0452d421394ae0ea452c41ff86ea0f02025c02d009507be0ca8bc683bf26a402d41b18172096c10141938d220bea0bec905028707ec4744123823e095c4d541179f3e07bc02f8176818b188430f8e3a80ab000446040158b963fda000c07906120314000804914f5000603c830900aa011c0918117002a0b5416b82d102860fd46048001009208b43e682391865050e18480470a7a0f1c070817c824719a432b8575028603841e381228287050c7828043002a0564046800e828705e4091c043022e01e47828047018a126c40086c30d8e1b543c0876b0086157c00a8123219e30140418069135a2fa2091c01519262fe4041805d00d22f9c0ef8b9c822f0124091808d022d048e118801502b206bc5a18049061a011c0bc8079018a200436486ef045608cc3b581230662074a091c049002a19a409186570cca303478787a1202e21d408285d51dea305c0a18c2a82e7012400b87df100900260048029037607740b940958cb21944252809482f71a3c139883e82c3245451a82b11499057618c875a829f1a0c2d988030efe203c2ba412180f206e40ec407d80920f1202fc505036d013e1b884b0809706447a1402b899a007c0ca81528003064c024804b1b8e36140008bb30e261b3425a8df4801b01244af4001800239541a683650242394a005c0490ed500066fa804b1b8e36140bd8e5d09920004729800b0d861dcc25a8e4f1e0a15cc72d8e510ac61b02005c0011ca6002c6c28e5d0992012c6e3817b0daa1b3c39c89fd1ca215cc3b6837d1c9e3784013852100be06ec6998009001a3dd41098419058e125c1fc83d71cae107c72c83f10a61000672e800106ae064a000c00b1b0a3974264804b1b8e05ec01584b502a6393c0008f051cb61f843be8160805739740258dc71b0a05ec36387810fc2396c782804e8017361472e84c90096371c0bd802b1a66002c4cd86cb0d8e1a9c3c0814f1ca6166c03e414f9b0a39740258dc702f600ac699899b0d861a6c0ef8de10eda14ec7288375062d00ae0258dc703be37840158e53039e0572015ce5d0056396c2b1804b1b8e36140a781938612393a0a7c4c9071212d2015c04b1b8e077c6f081dd1b0a39742648f051c9e12d436387810056340c05a81cf02ba394c86783570abe07fc0a7402b8096371c72e802b06f1053e1e28869039e3e2a027c6f91c9d012e0258e5b1bea013c2b18e5c809f3974184804f013e36146fa804b1cb6) (ReplayFast.packedGroup 6 0x1172015c063053e31840cc80b508e611bc02480550a46020c06c8b33171e312402e8c250a3e00ac19d4063816a0a7c63084c518a20cd41e787390f22018c0d98c3680c7066414f80b5066a31441e7873d0e46318418381cf17c6018c624806b1e722ccc5c7801f01a90a7e02480b5053e0cdc5a3834306ae09c45954343816a0a7c19b81990ed62cea19bc3f5066d0a7e183829f03330c6c0cc8b5e866f11c42368b8713390a36199871f0f45066618d8b4f0636009c5bb80b503322c7c0ab899c83330c6c05a83f5066e2db45bb84c501c22d6c2f081990e121c3c38a8787066616941468b668333066405a4337804e0c6c5bb80b507de100a183c0b5060e0c241fa86da80573c840154307860e0c2436d4307866e02d42c284c5063619f434c802706860c1c0abc7130d9a055a1a1c343073a0d5c291843e8687009c2014337816a161435983f906121b6c1b6845d0eae1c3c44b869886370c6c05a8585066e1acc34c83f306850cde18d80b50b0a1a6419b86db07ea00942628371128a0c1a19bc38f073a060421f83370d310e3e1f483cf0e861b347968698863b11bc545431b86360c741c78371150d0d9e0bc880086870d0c47d8758863b0c2418e435f88e611c456a83cd15950c7605a8b8f071e0c6c1af8c4906ce1014628837318aa01e418e81d4880b008c201c0d5079d0d7e18d838f06be2a1a19bc473066d0c6e05a83f906360fd41848c5486370e3c05a840307ea0c242028c49219a0c6c40e858f202d10162398b8f066f0cdc47d872488070c241fa8334880311cc238887887f70d7c1b88c4887f30fcc05a438f871e0c24630438f804a0da605a83f508e211b45c38b9a86870dcc22e431b86fa2b7c1a190cc82670c6c099436784e22fca051c27101450cd61f48c5086373ccc189428d8afe43320ccc3f5065d02d605a8cda82ff0cdc783823a816b02d45d64133898e1afa05ac0b50612319c1468b7d06e204cc63f84ab062104ce1468b7d0612319c05a84c9071e10e419a817f033232645ec813319a90a361468c0a862311cc2388bd6851b0e3c1848c6706361b0c38a8333193202d42648191062231fc1be82711eea0db4664841f051a32f2199c35718390c6e05a801f0992302c0a9c19102a502d65a580b516fa0c6c633837106650c6e05a8b7d071e3c1466a831b193215cc63f8c0b0cba1b0c34d8312863702d45be835f066502d65e5838f016a0c6c3b58c98866709c4605431b871e02d4239846f08e2147c1ab83330e4a1c843668717100205e44af805b18fe00a401a831b09c62f62188c02708e611c40c8802d02a60c4418a40ed9f2a405c09b868d17160da443e404f8c360fcc1b3404b89c2013c3e88077009634d4692853d051a0fd469d84851a81012e43880ed0142012c2678439204239c2076cd8706e23642027c0ed07f202841fd8d871b123644016804e87f71be4025ce6d1cc2132402543f99a0a1be467043ed825a272a1f5c6910ae90f9623d85c10dbd0f6e16285a884370b144c7821b0b3e29aa1ebc049077d0f5639d8392879b033c09b837d0702034c09243c78a9e1a442bc43c18b6e16bc2a943bd8f6e09c214bc6711fdd036e07482968003000406d4173800205ca08bc001022d01be000806e8607000418140d180020342098c0010261030600080c081b3000406c43bb800220b21dac001155d0ebe00088b8831b00040c640038002000a1d0c001119d0e5e0008526871b0004413438b8002202a1c4c0010bdd0dee000862e86f300044db43698002226a1b2c0010bd50d8e000862286bb000439f4355800221521a8c00110690d3600087de80670004019433d80021aa20d0c001034104960008124866301a40a1407f80fe222a196c88707150c5e00080dd0fbd0b460df81d284e309c413f82d085af049c0948049111d0b4616b8271062e0b44193c1ad02ca183c44886e11f3d0c66000830300350c5e168860f04e2015c16b831703523f4c00d88bd05a10c5e168825b05ad0bee3d9865485e30bac2a942e797ea058c330865485af0124382873084e309c402487050dad0b562698fbe84e318d402182708197147c06542d388aa13fa138c27112f50b46382805e859f424c0008685102615d2166c36d16a1062e3b380e1031506c602481b08347068c76a83551dc10b1e257842b08d50a9e2a7907906d10a8e007864a84233c143e841f5857e07d20f5c0571189011e0b281ea80030c2400082a3008e234c1088b8485470b5c168805e8537015c00d427d89d61f4a13cc40304f107fe09482da83df012407781f3166907962a281e4837733cc6fc8dfb1c022e9c01684df1805060625986ea81ab13245918742801300241ab835f01aa0c246a640d580120d5c18483511d6a0a7c13e800906ae0c2468c801f05463b2c1a88eb50536132428f8f290d861b1c36a869b0e2a1e04119822b00923a34726808300d203546f681811d7903560f780470a3e020c02e806700d2050485781ff1bda0fe42108483037622e40ee80d507fe18cc7528f4b1ba907fe28f846908c6186420c85370676157c0ff42a380120d5c184827d0a3e1324023804900aa03640418d191cd60174034801f005617840ca8ded0d861b2c36486d50d461bbc0dd804d04ce0774752823716fe11d46ea429f816a015214dc00906b60d5c1848ec284fb)))) (q (q (ReplayFast.packedGroup 6 0x44e0aa8fe680970fd4702403d849e13ac1548119022606a406683bb002a047c0a4803d09a2154c25785ad0a2100f612784eb0552046408981a9019a0eec01e89c705f500f627582a9035205e4067803d049e071c85e81a309a6012a0e3c24f09d60aa408c8113035203341dd801502f2033c024803d02921fa44028f9300d63c1423083bf07be0f2413181ee8367129c24f81a28167293c1cd888c801300247754085810a02cc22484471525021654580851579068e28b80150a2106660708155802a15440ef80150246010c00b8635112215f47cf82d50382020c0ed84eb0552039409b82c5003611a40b68155112a01da0aac89500560902091c2830332140c00a81a30b8e1b7c1d08f9f1eae055409141a38332142428180150aa207b41d087ed038620320ccc68b1fa5065615b882483130c0c0ea41778dea1c62011c015004505ce03d827082a314d4138409388b6024c5da414f920209c209fc0150aed04ce1eb887c826302747f8411580f60fb2087c0a10695015639381510861007600e8015128e0a0400ec28300aa1a2c0218017095a17cc2848f050ade007421582c7021e04541c6852907023ed42e38f0914ed04561c9863f031100760218017050617cc129856f0a12053c256801d0742008c3a982530ade3c14021865f08ce3cf4134800f022a3c247f3401d8086005c2f9908f0ed6142402180170b8200742e385e9027e071c11140c18b8e29da02ac04300aa1a2c09980c1002a15bc06c813081831a2c02180c10be208c451141339e0a0c342f880c18cbe0302098c68b001e04c402086590715030632c85c5018104c628480150d16003c2fa836507f9045e018839281ab275c06a88a680a3197c192401580a204c400880cf0086005c28586eb002a045c13f800f01ba0c640ea41318086005400b801b00ae434208bc27f0a161bac0218015021f015400740698346085a00ac50f0a1628b40d48f8d002a1414021801700a21ba40ed81d5064e01a40bb8b7f00221d0480b85390542413432886610a5a40041b14069844e1e7a032c1370da50056021865f0086020c287850b145a06a4021801700ca01a4035811711860052085c2530396118a083c78f10e903b626883510a29035604383ec81a70e0c19040d18086005c3ec400380061dba063c0031a0d030e00190a8816b000c08740a380061eba031c0030ee1013614a88588057113c561891f08b22a9a001c02b0092005c119804d0036176c001404d8cbe000a010c0170035001602480548007013401080d1000a11cc23780490006018c45983771265018e01580030092005c09b80630b160f7c06780c3116a12a411988b117aa034c18b830303b1018e015804d000604dc031845f016a0f6406780c30e8216e479788b080c72f944d8842f01aa19647ca4003814601340318137116a031c1658002818717140764003819e030c024801707aa000c18f83aa818f00ac2cc86490216041c321847102822b540638ae717ca184c35e4063809a008601080630009028e0268021000a0c74031c35906e23252026c063009a028c099813106fa11c484c8a8881ab00ac2cc864908e6042c083864308e22bb44988af501aa290a099c04d014603462368a8c809b018c015848502620dfc1be813302e60014010837100c61204015835f07ce0c74637842508be01340688cb082e700ac2428021175232dc1f386d8826711c42368ab100c604c41be802b090a1d02098c02b0a7608cc0ec40d5856a1af205ac47308e22a5a051c021000a0dc41b78cc480c70014010858506e2028a026c00500420094099402389a215c419e83510a2d0086015804d000a00ac1868063004600845c7402380561664324847308de042c083864308da2a6454d8a950902117c5428917154201ec35e889f055e0adc7c18a4e804300ac010830d06fa3124630802309920fec60e8b230e49018e015830d17e6001462a8c6106e609c2010c02b00420c34621404d861a1b6a010c021009a02d438e86cd00c6318205ac47308e210041888315177e03545994063804233f2026c02118b60c4c38e86cd18b62fcc32e8b8e80430c340154005805600141868b5e800b00145b783f108e211b403188b6800b11bc238802116ea130402687450e921c5439c870f016a2db41f38305000a0f4205ac02b0b1643345b3833316ed01360108b75005611c423684170bc602d2010c02116c619f4015847108da1344274804d0e9a105420b83e70baa2db40988510809b00845b186cd02e613a433e802b09a20bfc02685170a2a17b4098800f074209e2026c6cd009905ce0108b630092257c026c367169d0086239847100422c7c02687450d361004189831516a62dd406ac0290352016a026c021163e03845ad80dd061e00ac024801708e211b420a841707ce178c5b68b750282162c5e084d1202e0d74866817300da1652010c02b00420c4438e86a5009a2d3c0ca80b584622d6a031c7490e1e0cbc5a7402b86120124015831b016a018c5af8c6118aa03540cc876b189106661ad872e81ab018c015819880c702d41fa8063009200ac06a8cc5173e009c146876b1911035606a8ba9004e0da206ac0b509960db406a87570e1e0c02031c0b500560c6c5b783f700c6009c5a741998e6e02d206ac36d08b9018e05a84cb06362ddc5b7836d04de) (q (ReplayFast.packedGroup 6 0x4ec13f802c8277007c00580bf130a067c68a402d9b3e002c75a8e65033a0bbc03586c30daa00b40a1406b80d6002c02f82c109b101ae00f800b121a061a00fc00b003e0124035813b0e0a192a09dc01f001618d402f406b803e002c02f806b050a3992035c25d05c9007e7518049002e367c0f0801f0c7601ac75a83291a2a072400d406b9b3e007c11e863b02f23a8c09d90cb1a2900b60ee81c100d600b209dc1a90dea07da016cdeb028a3aa200fc02d003e06642bb401f9b3e00b4005801f1cca063c4c2807d0acd00b600f8e651d6e002c7518d9f1a2a00b40c7813a803f367c751800b1d6e13240708d15003e06440168bc302a50786005907903c108f62648eb683ef012401041f58736411a0e9c9211092081c482416d8c16231c14d414980920efc64d406f8092005c03740f991fa01ec279890480a7038402482e901f2014c07083da80a7016c01a82910a32062c16289870e5a192c029881681f3012411980f8822f19fc04381168257098c03589428243021c12183ed02421bea07ac049136902de27581a300830b1402040b182aa017a020c041042208d2020c30b0032128424f824d11be076c0e98607167a05b414e40198bb20afc0ed84eb03ee1f1c31e860b093e006402982b903ea1e0c28c805f008203d4095404182920f1405b80b10c82198c462804105f107de30582bf0c7105762e38fa681eb069c5bf815d03b6074c0d980f51679020e0fb8043002a15bc826823d0cbe3f9c5a28082847b08f4011862d020908f6826804d036615bc3c182c503a6195459e404d8ade010c00b8685002a007402681230712004c7d3822b9e0a003a114c28307b506f614782f082073054081412f825e06f2095c12b001503f607e80ee8223211402188f480eb06e4088406d80da01d41c94227837e40747c982530af5089611e8f8d06f103b600a807d800a01f40248017026e03b402b81d501ae0c620f0c21704e103b6076851880fb0014112807d1e0a07840d4890103aa24f403a852d20ca23e20f0c07d1e0a089448081e1044e01241c387f10a320a445c98c1a844f089403e80491e0a24043f88291068e41e41228430844b01241d1827100fa002a111c01510060b3a10dc0151fe5045e08b8bba82431b7409081e2842f24f40ea41d9802a24340ec4211845a03640ed4209808629ea0f7c27f04f6080a0f6c45b105d02a602280a882e3196c3428171045218da032cf8d1122019205ec673017a41d20f2c45b02060adc82541df802614620d8c1b114d5076600a82a682b700540ad40d389da034a0a9c01f02a5073e0248016839709c421a40d9809203620e3c3ff1332256a030c98500c2215c46c897b04ae13544a641b18b9e086a0c0c3bf001505f61e2800a82af0bb431a83c482570e5419687470745047e29a8296804715bc01141178a8a1aac35886dd0f1a079482b856c822701ec441410b8226003a07dc1b311f103d664382bb04a903b643e8013800e012408b800708f6012400980170fe216cc076829101ba0d340ea82a50c2e10a408f401380920a0c00387f10522005c3f689c710b2207c06e834d023607c447c4007802a038406e805b0066004c1f2800700b600d428088df046a03cc47981d8800f0aec20d80150092257c070801307ca035c42e80dd07be142400b868b0b6a0a4402d803301ea072c782803502160abc28080e70baa001c4f48437084e075407d821105fa2a1a07dc1b900b600d40d88727122a0b5c07d86b50d6e1bc437e88db149a097c5da8a1e800f0f7c2348253166a09d4003856a82171b7c30c8fb905860af407a88b50396109c0858b35075a24045174013802a016c02480dd0066038428485030d16179c09584af072e0e3400982248257005c215411f97160f1208bc68d078901ce39d801b00e63c3a037c06f003501ce0398124819f25741f18f0280c320ac4bd405d89a2068a013c037022d002e005805d004e35e471584c300c238bc2ee80cf1be642cc3cc86cd05dd033e0058e2b00c238bc2ee8e2d00ba009c6bc82271c1618742e1803e80c30c340138e131af2002c29e805d8d3e03841db40279af2009c709851d07e20f9c714805d1c4d009e0138e2907e6047a013c12b1c4e002c01383b71af2060437584a107c20f7c20c80610092033c1d78a7b026e0406162846880c3387c7168d2d06a6266c030810082570fa408fc30d1c5d009e01380e119f1009e0058e2b1af20c3471785dd1c5a08b423b8e0b092e009c30e812a8017002c713811f07ce05f208fc00b1c4e35e40ab8dff023e38bc2c084cd0bc216943cb8f050e220cbc709411f9af2055c6ff800b1c4e13441158df3038e384c08f8e1d09d220a467c83871836068a0e3c4d10dd5055e0e38d79046238bc0058e270b02038467c80271dfa38b2013cd79099a007c5918798801735e40058e291c5a055c6ff81cf1c5e0fcc2f0861b09261e5c388817d004e08220e7c00b1c5213440ef83f1039d077e2688d791c5a002c71482cd039f1bac7094157801635e41188e2f1e0a038467c801f1c5238b41f98e1302ae0cba0e3c22d1c15002e005817d9e0a384a005c1c71c5e35e417f83f516a205f40058430838f35e41868e1300bb121470f8e2d0a3e05f4857841917661c2438a833900ba01840a18d2c823f0f2c7c7832e823322ac562820714b5) (ReplayFast.packedGroup 6 0x27944ed4003809223f444a8003137a00b43fa801914b200542a883eb0306241452c80150aee0e542a883eb204a013c513402d912a000c4de802d00322962016c015090d00662af8003137a012447e889500360d041d380af0301000e44a801914b2012400b8223120a012447e802d112a006452c8015010e296c50085bd0132006c3fa866f008e295c4f78a4f0a92000c52a87ff0682167422c80b301f2031c0558a270d56185407986dd03c606e41554047920a1fd400d804911fa021c83a83408033012447e8905008e289c00c87f50a360d02001c5ff01d6000a023c01b0132012447e8a0114b616f433b8545005a241407480030c02297416287ff009223f42a28a5b0cee28042de8099003600b448280e90006180c52a82190822060a001c0870146000c371823f0f61006644a825d0082012400b82231fe606b405c84d100310106024801702d900b6093812d120900a60438089139d008600d800a803f065c386401b8092006c31a80210036017c2a880410052076c1368655005a26ec00f402d8cbe1cca00fc01b00be154409180410caa0564010826d003d00a61168020803f0fac00f802d00521fba010c01b00be01040108f57037206fc0238051031602ea028c0b10035011e02f801b0aa205544dd402d8036010445389830402295a010c0210036017c2a8815507d500a600d8041112a011c01488ad1092040c4514029840204b44c381cd1302305481a402180be006c091804102aa0084016801f0052218a00fcefb003d011e00d804112ae080443d402d8b46006a014c201029900860918a5b14ae00842d18a008043055411b8efb1f46007e84990168037005c00d80470e0a017c101888d00a2280400f81190cee07bc2eb8a2705d6074c09380e9005a295c10980292046059452e82c5078202dc7f98021039211040e8402d80be175c513802d02ce0bec33085410ab6293c0a48cd7011229740478a52805b1bd414d81ac805300b40d7401f8e0a080c14087050036016451380511402223402f804703a6049c074801f00520c8c7c980ad149e294c044854306c22974338808e80531c14101805f0052059c00f81c3002e015a00fc01b0e0a22340e9812700b2289c014820300be143417581bd0aa6295c109801f095e408c7c9814b14b9016638285d700bd00a6382820305121c14101828100510146382805f0406058c17b826b0051011e00d870514b1006e16c81930406011c096820700d601a406f80a1158e19d4300801b00f2038c02886f10de61bec3d380590372037c09680c91241016616480b500c615042cb405181c6011c10382d90406064c00b8059014e15542ac805120b61f6c3f9405193c607a402840b58646416c50b87f30b7e02fa053c19305b2011c103806b00d20284563859703723e1c490405985b2011c0358069040e0284563860101be064c07b829903723e4c54e808903260b6410180e3008e01ac034820701be0284563860101ee0a640dc905b064604b433a82df0e060b2405a80a7156602b402c40f7808e081c16c806b00d203a449040e385b21272064c0e91f0e1bdc35d80f6815f156c17d40a7808e081c16c8203032603241738a1681430b6410180a705b2074c02382030326028405740df85622482023c27103260b6410185d7110609fc17380df1152074c00d8079023e22b405782210b5e164407180588037075416c820304fe064c00b81c1008e006a02bc5ad0b0d011e02b82fb13c6011a06fc129109102fe0568ab280b30b6408c82030326005c02c80bf00d204b410387f303a60ac407490350e061aec0b980f6817f0b6443d88fd1092005c0c982d90406016444181190b7a3f9409482b1206a1bec17d8541018610cc4564059837e0aec0238058815f0b1413f823505d60f02050c2d90232081c0c9820305ce285c2de87f3025a07ec100820f0bb20b1413f806901d20ac481a86ff0df6092437686f10192091c05786d103720c8c72f406b85760b440c94069944e081c51c405180fa06ba027c551002a0aec11340418e0a017c2a882fa8077289c51d826113f5007e138801507863bd400f82ff042e0bfc3b58a7b020201a2016c015005301f40d6401f8612002c00f8051017e345403581dd005a13a419181bf014212ec25084d11d723adc6cf819102a61b0c36486cf0f0e043c28c8041156a0c9401d8dd3005207c40af89c7046e0884723804f1d66037c156404180a2002c00f80bf1a2a00b4274806b0142367c0c8810f130a146475b84d1009207e4832817b00820544248410f8016007c02880bf1a2a00b40358d9f0322292409182f510a1028628a812303450146016813b1cca069c035801f09d241946e980a11a2a002c1188ee71b3e012408780511a8d04ee035814f1f26070400f825d07c604ea0a7c01f04ba2ad409dc01f005a01ac0d680a184a21e82035c01f005a0124005806b04ba1c14050801500fa1c140058049005a007c035825d014206b45bf82371b3e063c11e8d1502a61b2437782670baa13a402e8c6c814302fc48682a280d7399413f8e65003e24346e98d9f001602fc68a82311dce11d2016c5770016159c016806b1d6a061c005814f027605e46a381dd1b3e197436386e70416028468a81a502ed061e0358eb5027606dc00f8323038205160248017053500b675a800b0ace))) (q (q (ReplayFast.packedGroup 6 0x2a4a014c15b03ce2b2401482d90012006c02188ad025a0b6c38186b1027e0e5403a403f802a424c47080290cea013c01f83eb0356150403482af027e0e540f3802905b20024021801b109204844744069802a424c470803f035627bc02780290cea079c16c80090086006c16e86fb0dba01a40ea884911d2245c0dc884080d3005401f909311c206ac09f804f005219d41ca804300f221245e288e8807f013c0148675027e0e540f382d9001205e4021801b00d601e4040803f0bae021c034827f1bed021e00d80d480d30e5400d87b90c420314226830d100d00fe0148675009e01ac03c8081027e0e540f382d90012006c01f82b3010e28d201fc0290cea04fc1ca81e705b2002400a81790abe006c16e8e0f00d235d437d84bd007e1b1434e84fd092a137426d881b0186021e4218a36810304fc1ca81e700520b64004804300360abc16e88490e061ac403ac0a9043501ae09f839502b600a400d81db055e247c0158fd8809f00a409f839503ce0b64004804300360adc5da82d30e06013c45381ed1519013e00d8029176a1bec378813f072a005484988e103ce0b64004804307d606ac2a0804f00f2076c0ea82bb03723e1c0898a34809f0adc33a804f113a2f144e6404f803608545da86fb0dba1c0c09482b70cea116c0f281ed0f4a042443388a5110601d40f1402982b642844828043111a293403d8a5d08b6005400d813f11c2424c1ca8105055e0aec05e8a2714ae03a44f781ab00521aba020c0410836013c020887d072a248402488a9003629640438ac701022ed40358702810f08a4020404f80920e8c02740419242021c0208a58810f021c1768ac50ed22aa2043c27b0506021c52c408980920e8c0be4087924201060208a8e81030abc143860c80d707b4547406980363832033c98312da29d40e68fd880c70cb41298020804b07cc18482ed004a019c00a806280cf010c046829100ce055400980fa80cf00941768063a126288c00440258766010c2af8063002a0234148801303660d1c3e882711bf2380c6938dfd004a032a031c3b3072a0bb4348855f212615d451185a10a96006c6fd8df91c06380402f8179043e1de43bb87110f0226946938f5f047637f202fc01b00860114475818b130e25f44b6862910ad016644e8a85149a27345198549077101460688578809f012400d817c8083012416c801b00822afc1d1882108a60ac430687b9147206c400140419fca0124454807b05b2006c02080510562183451c81b100060fb4043804e80a301047f28049115201ec00d8bc5179a013e4ec808900a22a72020cac5009222a403d812905b2006c02080fd05b6013c0288703130a27643588087014a011413f86e91131014602488a900f63f9400d8aa908ae1e9482c8a38809f012445481371fca2b1416c817904ca013c04e80590212039c02886d30ee9016602488a900f604a400d81e5158e2aa422b87a50bb228e202bc07b03e9014600d9079151e0e5408a404f958a2964094801b04ca0b6c37f86ed02f214647f2818b02b224340278095202e2acc125826d142d013e52c8265009222a40278049115227640438a5900361ea43f2404f80f62a3a023c9231236103c48f40098032002443a4019826e000c066803b002a157c3e58043212605a41d78188801300ec001825d12ba05ac2e88015003208e4004821d0086223428989bd010e00542e8895d02d6006452b801b120a011c251812e808f2414021888d00f6293200cc9ef19ad002600c825d000600ec023807900760054470801b0016000c2e8855f0f9609745c0877b019e0e0c1be806713764004234802b039602042f18008808f006c005801517021dec1c1837d137611a40158a67039500ee027800304ba011c64380510f3e083c00d8057045e00ec33d8239140e2b2201dc04f000609740238c8700a2015c07482b10f3e083c021803b0036277c37d86f1052606e402c81fd11223e7a02cc00304ba011c1a7895c808f011c43a405192c2099451d4047809e011c001825d10ca015c028806480af2364132892280a3010c01d8395008a006c29786ad0d6e0ecc148855f0f9604dc1348317086e039c048404f808e000c12e804f076609645c08fa8809f24bc52b40478086008400c888d03e624a200cc0410092006401d804715820e945484047808200641328110803301040248019074501060248ca3008e010445540478006328c023867b00920e5400d804f115a212444e82b7176a04a422d86fd0f2a015c02888a90a6a189431386470bbe15a202bc049072a227c1cc813f1151013e02b804f072a10dc56b4057872a24541d3839b1242245c028c01513d9013e0248395009e0adc145836b14d623c42d3404f825a19ec00d82e10e061aec07f807b106e3f1454587eb1469011e0248ca3003600ec0208265131223640e68bb50e061aec4bd845b00f603fa020ca911592248c1ca8b5907362b141e38a9e8077215c13288aa805b027c07e4019872a04fa001c895009223f4001802d00320e5401d81830d0e0d041d3839b0fe614ac00a8f6080770e541d4839f0fe614ac00a86851ec1006600184f3008e00b4001804911fa005c44a825d00360d0407c82230fe63f943d2803b0bb2010408b8018808f000c279834108ae1ffa016c04900061fd400d84f3056e0d0407c80928033) (ReplayFast.packedGroup 6 0xa400080430612003c00880070076006c4f78a8d1522103c0dd4005801a0012009c395002d0046004837d0aed003600a874a801300541e94007801e00a401d8008800b00544a440018052016c01a8635003600142bb818b072a00040038577072a424c0148635004a0ecc1f5880904ba017a000c0050aee0e54014805b006a096c00d86350062011400a830d001a1a4401283b31f6200041a280170e4e0122006c577072a062c31a8029000f0ec43428066800b00a402d8035003618d40a38015000e3c14002805d04621534273802500c6009c07a8013004601fc0da8750800b038400a800703663c14014805b003600c40a3804f001a0094031854f004e01e41a480dd06aa00442168004802b00a400f80d9002a00743458907002a0074115868b00523cec01d85091f4e00fc2e385f50b1a014200ac015005200647828047001d00661048233003600a402c40158aa20cc42cb4013808a03b401580190056005417f80210026077c2af856f0ae2018c1ba802f1a4e2524701817f150e37f4016837d006500be01581df002a09c40418469005d00ce0d984d1012900b60258014804300ac00fc14702850066012807c802b0c2400d8df88023198c0c683850249002e1088002800b08143a88a8680070c2400286e9026e0394032806900162e2c2728fb31f62022c09e865300063ea4008817500820834556891916b20132008c3dd038e025a005c137000a01a4008806501ca0c240058015003e1a4431a8019001e00f40148fd302dd007e002813700d2002c00a806506121ba400f848d000604ac04f401f800a04dc034800b002a10dc03283090dd2007c17488b507ba006c00182fd150e2aac5288919009a2a940ff812900f603ac038401f87ae007c002813700d2002c00a80110dd2119c01080d3165e06bc0c5865500c1008619f8065012e18fc04781af0316018200fc005026e01a4005801500221ba423090bd07be007c2338097067e196c040401f8a32004437490bd026e01a40328f8d003e156c1dd401f88c2174c0c2806d06f6075a00ac6e9026e1a3443e809d138e00541eb80970452119a005c233000a04dc3038068800b04dc0708025000a00cc1aa82eb00de01d41eb808b026605242468c0d08ce19443278081001605042548cd680170f5c016807d0ec2015c005400581c200940028021181a3ec41eb8309006e007c035805300b600d42338427004e155c00d805480d700847d88005028a03c48268466806f038401080931819007e13880211f620c24070802500fa00dc01a806b011a119c0b082c5003d00de0108fb1181a0c24070802507ae01f40d78271023601f4006814700a6119c2138393010e1c6c44589028043046c07080d7000a04dc32886530d2a1a340108073090200dc80b839300de00d47f58309041a000c03b4037806e01ac09b80d70ca603840108073001a02441be84810d2a1a1c33680e7000a0c2404283bd0f6e2454526816105ae282c170407380f200dc0394021804a0f5c0168020813f21f4106409d844a13a427885f881330c240074011802204dc034402d805a0102047c55b1e890166396819b130d011e1398fe6805b00b40478399008d01260248058812b073c083406180920182049c04902ad01ce0e780728123073c0f5408f809203ba046c1cf1189022e0248268810f073c0e24081839e20ca03cc1cf072101d60e7873a80d7073c1d54069839e201202bc04910e5013e0e787c4809b012445040478092227a021c54f065500563508123095a3c1400a800f076a042c7d385c7023900fe0ae827c80771a2c5118f991fa6030200bc01704da013a015c01b19e5005e09a801714ae24bc01085c704ee010a00bc26d00520b6401585d5007619ec0238017003600840248feb1fee01340ac820f025a0b6c38186fb0d621b74378803f1306247c02b80691536022c4eb81550f5101a6096801b0a9e2a3403d83ed0212079456186850bf6068451b85fd0562036a01fc3b3007d015e00d891f0a5e2a32015c047002e00840158043803a010a027c02500c900ae066802b15810136066802b114d011e2e385d1004200fc1d98874807f0334031802b826e0094072401784da006c01f87b9086e005c23e80210056013481d85d1055e011c4108a60809b00ac21b868508fa3fdc0b881a10c120bcc208894a807f005c16c80290042097401d802b809a1e1200bc017003611f416c8029007600ac3dc401785b2006c0248681007e005c21e8fd909f60a2a00bc04f04ba008400d80490d0200fc0ca802908fa005c03485c700ad01a616c801b00ce097c47b40578d1617e436f85090a0615bc3a9833c809f0124340803f08fa0b6400d88430395010e09c86de807f22b4021804f00ae008443e803e80af0e54027802913120b6400d805704be286c4fc84fb00562b0c1458fd880af2a4c0278395025a006c17187030d62015c561844b1559015e00d87d71542015c492404f9526249402784571559013e00d8a93124a01ec3d28a3d0576013c096801b00520b6401d82e30df61b7437f86ed131210245aa8b4d041e27740dc810d0fd6286a027c01b025a2a4c01482d900760b8c38186b1124a015c550854f00f602143d28a3d009e04c44ee404f80862eec1ca81f3007f22b454983a5158500a6021815b007e22b4014892500f6)) (q (ReplayFast.packedGroup 1 0x1c04d81f300c5001e0008098800b001400680090052055400381d900263e9a003c001001a08ac002c009001a0004021801b0612001c002800d0012) (ReplayFast.packedGroup 0 0xb00360224006802900020264002800300c600e400980050052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23631 : (runProg 6 (evenMask 217) (s23631,get4 s23631 0) p23631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h36 h44 h74 h76 h82 h86 h88 h90 h100 h102 h108 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u90 (R u76 (R u74 Z488 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z497 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z499 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z501 74) 76) 90)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23631 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4476 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1199,(R (R Z5598 u36 36) u100 100),Z1199,Z1199⟩,⟨(R Z2236 u108 108),(R Z6388 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3128 63),(R Z7509 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u86 Z276 86),Z4838,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 Z1435 90),Z5751,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2494,Z6600,Z2494,Z2494⟩,⟨(R u63 Z3274 63),Z7674,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z697 u10 10),(R Z5134 u78 78),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1733 u36 36),(R Z5845 u106 106),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2673 u36 36),Z6808,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3617⟩,⟨⟨Z974,(R (R Z5271 u36 36) u100 100),Z974,Z974⟩,⟨Z2007,(R Z6172 u82 82),Z2007,Z2007⟩,⟨(R u49 Z2920 49),(R (R Z7214 u82 82) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4560 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1287 u73 73),Z5626,(R Z1287 u73 73),(R Z1287 u73 73)⟩,⟨Z2327,Z6450,Z2327,Z2327⟩,⟨Z3197,(R Z7542 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z365,(R (R (R Z4861 u36 36) u100 100) u106 106),Z365,Z365⟩,⟨Z1482,(R (R Z5767 u36 36) u100 100),Z1482,Z1482⟩,⟨(R u113 Z2527 113),Z6640,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,Z7733,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5154 u36 36) u78 78) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1812 u100 100),(R Z5962 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2707 49),Z6878,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3663⟩,⟨⟨Z990,Z5311,Z990,Z990⟩,⟨Z2040,(R Z6220 u82 82),Z2040,Z2040⟩,⟨(R Z2987 u26 26),(R Z7253 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4680,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1355,(R Z5676 u102 102),Z1355,Z1355⟩,⟨Z2353,Z6534,Z2353,Z2353⟩,⟨(R u63 Z3232 63),Z7581,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z404 u88 88),Z4891,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R (R Z5784 u36 36) u100 100),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2544 49),Z6692,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3465,Z7758,Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5183 u78 78),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1917,Z6016,Z1917,Z1917⟩,⟨Z2806,Z6981,Z2806,Z2806⟩,Z3704⟩,⟨⟨(R u86 Z1052 86),(R Z5457 u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2080 u102 102),Z6256,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z3045 127),(R Z7316 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4800,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1401,(R Z5719 u102 102),Z1401,Z1401⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6563 u118 118),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3257 127),Z7643,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R Z5070 u78 78),(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨Z1630,(R Z5803 u102 102),Z1630,Z1630⟩,⟨(R u49 Z2598 49),(R Z6752 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3540,(R Z7828 u118 118),Z3540,Z3540⟩⟩,⟨⟨Z940,(R (R Z5248 u36 36) u100 100),Z940,Z940⟩,⟨Z1935,Z6064,Z1935,Z1935⟩,⟨Z2871,(R Z7020 u118 118),Z2871,Z2871⟩,Z3761⟩,⟨⟨Z1141,(R Z5477 u102 102),Z1141,Z1141⟩,⟨(R (R Z2134 u73 73) u106 106),Z6310,(R (R Z2134 u73 73) u106 106),(R (R Z2134 u73 73) u106 106)⟩,⟨(R u44 Z3087 44),Z7422,(R u44 Z3087 44),(R u44 Z3087 44)⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4514 u36 36) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1204 u22 22),Z5605,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2241,(R Z6398 u88 88),Z2241,Z2241⟩,⟨(R u127 Z3153 127),(R Z7513 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4847,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u76 Z1440 76),(R (R (R Z5755 u36 36) u100 100) u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2502 u108 108),Z6615,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3294 127),Z7689,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5141 u78 78) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R (R Z1760 u66 66) u100 100) u102 102) u106 106),Z5857,(R (R (R (R Z1760 u66 66) u100 100) u102 102) u106 106),(R (R (R (R Z1760 u66 66) u100 100) u102 102) u106 106)⟩,⟨Z2684,(R Z6827 u118 118),Z2684,Z2684⟩,Z3632⟩,⟨⟨Z978,(R (R Z5276 u36 36) u100 100),Z978,Z978⟩,⟨Z2022,(R Z6186 u82 82),Z2022,Z2022⟩,⟨(R u113 Z2943 113),(R Z7229 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3829⟩⟩,⟨⟨⟨Z88,(R (R Z4574 u36 36) u100 100),Z88,Z88⟩,⟨(R u90 Z1321 90),(R Z5654 u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2331,Z6462,Z2331,Z2331⟩,⟨Z3203,(R Z7548 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z376,(R (R Z4865 u36 36) u100 100),Z376,Z376⟩,⟨Z1496,(R (R (R Z5771 u36 36) u100 100) u106 106),Z1496,Z1496⟩,⟨(R u113 Z2531 113),Z6651,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3380,Z7741,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5159 u78 78) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,(R Z5974 u88 88),Z1817,Z1817⟩,⟨(R u113 Z2743 113),(R Z6949 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3682⟩,⟨⟨Z1006,Z5439,Z1006,Z1006⟩,⟨Z2050,(R (R Z6227 u82 82) u118 118),Z2050,Z2050⟩,⟨(R Z2991 u26 26),(R Z7268 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R (R Z4758 u36 36) u78 78) u100 100),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1364,Z5704,Z1364,Z1364⟩,⟨Z2358,Z6539,Z2358,Z2358⟩,⟨(R u63 Z3239 63),Z7591,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4899,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5788 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),Z6699,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3493,(R Z7766 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5210,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1922 u102 102),Z6026,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2826 63),Z6995,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3729⟩,⟨⟨(R u86 Z1059 86),Z5462,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2084,Z6270,Z2084,Z2084⟩,⟨(R u127 Z3056 127),Z7333,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4804 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5724 u102 102),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),Z6572,(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨(R u127 Z3261 127),Z7648,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5092 u36 36) u78 78) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1655,(R Z5807 u102 102),Z1655,Z1655⟩,⟨(R u113 Z2623 113),(R Z6761 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3553,Z7839,Z3553,Z3553⟩⟩,⟨⟨Z951,Z5256,Z951,Z951⟩,⟨Z1939,Z6075,Z1939,Z1939⟩,⟨Z2881,(R Z7176 u82 82),Z2881,Z2881⟩,Z3765⟩,⟨⟨Z1168,(R Z5491 u106 106),Z1168,Z1168⟩,⟨(R u44 Z2139 44),(R Z6342 u118 118),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3106,Z7437,Z3106,Z3106⟩,Z4238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4540,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1251,(R (R (R Z5610 u36 36) u100 100) u106 106),Z1251,Z1251⟩,⟨(R u44 Z2254 44),Z6411,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3164 127),(R Z7523 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4852 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1465,(R (R (R Z5759 u36 36) u100 100) u102 102),Z1465,Z1465⟩,⟨(R u49 Z2510 49),Z6620,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3298 127),Z7696,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z5146 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1783,Z5861,Z1783,Z1783⟩,⟨(R Z2694 u100 100),Z6836,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3639⟩,⟨⟨Z982,(R Z5284 u102 102),Z982,Z982⟩,⟨Z2028,(R Z6198 u82 82),Z2028,Z2028⟩,⟨(R u113 Z2953 113),(R (R Z7236 u82 82) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4584 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 (R u74 Z1330 74) 90),Z5661,(R u90 (R u74 Z1330 74) 90),(R u90 (R u74 Z1330 74) 90)⟩,⟨Z2344,(R Z6486 u118 118),Z2344,Z2344⟩,⟨Z3215,(R Z7553 u88 88),Z3215,Z3215⟩⟩,⟨⟨Z383,(R Z4873 u102 102),Z383,Z383⟩,⟨Z1503,(R (R Z5775 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u113 Z2535 113),Z6663,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3397,(R Z7746 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z768 15),(R Z5166 u78 78),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1885,Z5990,Z1885,Z1885⟩,⟨Z2756,(R (R Z6957 u88 88) u118 118),Z2756,Z2756⟩,Z3690⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R Z5445 u102 102),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2055 u36 36),(R Z6238 u88 88),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3002,(R Z7275 u82 82),Z3002,Z3002⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z4767 u78 78),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1376,(R (R (R Z5710 u36 36) u100 100) u106 106),Z1376,Z1376⟩,⟨Z2362,Z6547,Z2362,Z2362⟩,⟨(R u127 Z3249 127),Z7604,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4903,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5794 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2569 113),(R Z6704 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3505,(R Z7774 u118 118),Z3505,Z3505⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5215 u106 106),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1927,Z6038,Z1927,Z1927⟩,⟨(R u127 Z2841 127),Z7001,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3735⟩,⟨⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R (R Z5466 u36 36) u100 100) u106 106),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2105,Z6282,Z2105,Z2105⟩,⟨(R u127 Z3063 127),Z7346,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4040⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4810,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u76 Z1426 76),(R Z5736 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6580,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7658 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5100 u78 78),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5825,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z6776,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3589⟩,⟨⟨Z965,(R Z5261 u106 106),Z965,Z965⟩,⟨Z1943,Z6088,Z1943,Z1943⟩,⟨Z2902,(R Z7185 u82 82),Z2902,Z2902⟩,Z3774⟩,⟨⟨(R Z1180 u88 88),Z5504,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2147 44),(R Z6362 u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3118 u108 108),(R Z7491 u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R (R Z4330 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4548,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1260 u26 26),(R (R Z5615 u36 36) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2295,Z6438,Z2295,Z2295⟩,⟨Z3177,(R (R Z7529 u88 88) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z343 79),Z4857,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1471,(R (R Z5763 u36 36) u100 100),Z1471,Z1471⟩,⟨(R u49 Z2518 49),Z6627,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3317,Z7720,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z5150 u36 36) u78 78) u100 100) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1789 u36 36),Z5915,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2698 u100 100),Z6845,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3647⟩,⟨⟨Z986,Z5299,Z986,Z986⟩,⟨Z2033,(R Z6207 u82 82),Z2033,Z2033⟩,⟨Z2965,(R Z7245 u82 82),Z2965,Z2965⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4630,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1343,(R (R Z5669 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2349,Z6510,Z2349,Z2349⟩,⟨(R Z3225 u118 118),(R Z7565 u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z397,(R Z4883 u106 106),Z397,Z397⟩,⟨Z1530,(R (R Z5780 u36 36) u100 100),Z1530,Z1530⟩,⟨(R u113 Z2540 113),(R Z6668 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3455,Z7753,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5176 u78 78) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1896,Z5998,Z1896,Z1896⟩,⟨(R Z2776 u22 22),Z6975,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3697⟩,⟨⟨Z1023,Z5452,Z1023,Z1023⟩,⟨Z2076,Z6248,Z2076,Z2076⟩,⟨(R Z3012 u106 106),(R (R Z7290 u82 82) u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3886⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4775 u102 102),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1392,(R (R Z5714 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2367,Z6558,Z2367,Z2367⟩,⟨(R u127 Z3253 127),Z7629,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R (R (R Z5063 u36 36) u78 78) u100 100),(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1606,(R (R Z5798 u102 102) u106 106),Z1606,Z1606⟩,⟨Z2594,(R Z6710 u118 118),Z2594,Z2594⟩,⟨Z3521,Z7807,Z3521,Z3521⟩⟩,⟨⟨Z917,(R Z5238 u102 102),Z917,Z917⟩,⟨Z1931,Z6054,Z1931,Z1931⟩,⟨(R u127 Z2850 127),Z7012,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3749⟩,⟨⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R Z5470 u36 36) u100 100),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2121,Z6291,Z2121,Z2121⟩,⟨Z3075,Z7380,Z3075,Z3075⟩,(R Z4158 u78 78)⟩⟩,⟨⟨⟨Z247,Z4827,Z247,Z247⟩,⟨(R u90 Z1431 90),Z5747,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6594 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),Z7667,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z693 u10 10),(R (R Z5118 u78 78) u102 102),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5840 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2665,(R Z6799 u88 88),Z2665,Z2665⟩,Z3613⟩,⟨⟨Z970,Z5267,Z970,Z970⟩,⟨Z2001,(R Z6096 u118 118),Z2001,Z2001⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z7208 u82 82) u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3799⟩,⟨⟨Z1189,Z5508,Z1189,Z1189⟩,⟨Z2189,(R Z6370 u88 88),Z2189,Z2189⟩,⟨(R Z3122 u108 108),(R Z7502 u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R (R Z4430 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4482,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1200,(R Z5599 u102 102),Z1200,Z1200⟩,⟨(R Z2237 u108 108),(R Z6390 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3140 63),(R (R Z7510 u88 88) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u78 78) u102 102),(R (R Z4839 u36 36) u100 100),(R (R (R Z295 u66 66) u78 78) u102 102),(R (R (R Z295 u66 66) u78 78) u102 102)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5752,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2495,Z6603,Z2495,Z2495⟩,⟨(R u127 Z3291 127),Z7677,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z5136 u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1735 u36 36),(R Z5846 u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2678,Z6817,Z2678,Z2678⟩,Z3618⟩,⟨⟨Z975,(R (R Z5273 u36 36) u100 100),Z975,Z975⟩,⟨Z2009,(R Z6174 u82 82),Z2009,Z2009⟩,⟨(R u49 Z2921 49),(R Z7217 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z5636 u106 106),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2328,Z6454,Z2328,Z2328⟩,⟨Z3200,(R Z7543 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z369,(R (R Z4862 u36 36) u100 100),Z369,Z369⟩,⟨Z1490,(R (R (R Z5768 u36 36) u100 100) u106 106),Z1490,Z1490⟩,⟨(R u113 Z2528 113),Z6644,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,Z7734,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5155 u36 36) u78 78) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1813 u100 100),Z5966,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2719 49),(R Z6879 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3665⟩,⟨⟨Z995,Z5312,Z995,Z995⟩,⟨Z2044,(R Z6222 u82 82),Z2044,Z2044⟩,⟨(R Z2988 u26 26),(R Z7254 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3868⟩⟩,⟨⟨⟨Z139,Z4710,Z139,Z139⟩,⟨Z1356,Z5681,Z1356,Z1356⟩,⟨Z2355,Z6535,Z2355,Z2355⟩,⟨(R u63 Z3235 63),Z7588,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z405 u88 88),Z4892,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1539 90),(R (R Z5785 u36 36) u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2545 49),(R Z6694 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3488,Z7763,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5189 u78 78),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1918 u102 102),Z6018,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2814 63),Z6992,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3706⟩,⟨⟨(R u86 Z1053 86),Z5458,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2081 u100 100),Z6262,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z3049 127),(R Z7317 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4801,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1403,(R Z5721 u102 102),Z1403,Z1403⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),(R Z6564 u118 118),(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,⟨(R u127 Z3258 127),Z7644,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u76 Z608 76),(R Z5071 u78 78),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1631,(R Z5804 u102 102),Z1631,Z1631⟩,⟨(R u49 Z2610 49),(R Z6753 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3543,Z7829,Z3543,Z3543⟩⟩,⟨⟨Z948,(R Z5249 u102 102),Z948,Z948⟩,⟨Z1936,Z6067,Z1936,Z1936⟩,⟨Z2872,(R Z7025 u118 118),Z2872,Z2872⟩,Z3762⟩,⟨⟨Z1153,(R Z5478 u102 102),Z1153,Z1153⟩,⟨(R Z2135 u73 73),Z6311,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u44 Z3091 44),Z7424,(R u44 Z3091 44),(R u44 Z3091 44)⟩,(R (R Z4214 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4516 u36 36) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1205 u22 22),Z5607,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 Z2243 44),(R Z6399 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3154 127),(R Z7515 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4848,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1447,(R (R (R Z5756 u36 36) u100 100) u102 102),Z1447,Z1447⟩,⟨(R Z2503 u108 108),Z6616,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3295 127),Z7693,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z5143 u78 78),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R (R Z1761 u66 66) u100 100) u102 102),Z5858,(R (R (R Z1761 u66 66) u100 100) u102 102),(R (R (R Z1761 u66 66) u100 100) u102 102)⟩,⟨Z2686,Z6829,Z2686,Z2686⟩,Z3633⟩,⟨⟨Z979,(R Z5281 u102 102),Z979,Z979⟩,⟨Z2024,(R Z6190 u82 82),Z2024,Z2024⟩,⟨(R u113 Z2946 113),(R Z7231 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4576 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 (R u74 Z1324 74) 90),(R Z5656 u106 106),(R u90 (R u74 Z1324 74) 90),(R u90 (R u74 Z1324 74) 90)⟩,⟨Z2338,Z6466,Z2338,Z2338⟩,⟨Z3209,(R Z7549 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z377,(R (R Z4866 u36 36) u100 100),Z377,Z377⟩,⟨Z1497,(R (R (R Z5772 u36 36) u100 100) u106 106),Z1497,Z1497⟩,⟨(R u113 Z2532 113),Z6659,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3392,Z7742,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5160 u78 78) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1871,(R Z5975 u88 88),Z1871,Z1871⟩,⟨(R u113 Z2744 113),(R Z6951 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3684⟩,⟨⟨Z1016,Z5440,Z1016,Z1016⟩,⟨(R Z2051 u36 36),(R Z6230 u82 82),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2992,(R Z7269 u82 82),Z2992,Z2992⟩,Z3878⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4759 u78 78) u102 102),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1366,Z5707,Z1366,Z1366⟩,⟨Z2359,Z6540,Z2359,Z2359⟩,⟨(R u63 Z3241 63),Z7593,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4900,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5789 u102 102) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),Z6700,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3495,Z7767,Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5211,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,Z6027,Z1923,Z1923⟩,⟨(R u127 Z2834 127),Z6997,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3730⟩,⟨⟨Z1063,Z5463,Z1063,Z1063⟩,⟨Z2095,Z6272,Z2095,Z2095⟩,⟨(R u127 Z3057 127),Z7336,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4806 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1422 90),Z5726,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2401,Z6576,Z2401,Z2401⟩,⟨(R u127 Z3263 127),Z7649,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5093 u78 78) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1656 u88 88),(R Z5813 u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2624 113),(R Z6765 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3557,(R Z7849 u118 118),Z3557,Z3557⟩⟩,⟨⟨Z952,Z5257,Z952,Z952⟩,⟨Z1940,Z6078,Z1940,Z1940⟩,⟨Z2883,(R Z7178 u82 82),Z2883,Z2883⟩,Z3767⟩,⟨⟨(R Z1176 u88 88),Z5496,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2141,Z6346,Z2141,Z2141⟩,⟨Z3108,Z7446,Z3108,Z3108⟩,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4542,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1254,(R (R Z5611 u36 36) u100 100),Z1254,Z1254⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6412,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3165 127),(R Z7524 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4853,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1468,(R (R (R Z5760 u36 36) u100 100) u102 102),Z1468,Z1468⟩,⟨(R u49 Z2511 49),(R Z6622 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3299 127),Z7699,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5147 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1786 u36 36),Z5862,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2695,(R Z6837 u118 118),Z2695,Z2695⟩,Z3641⟩,⟨⟨Z983,(R Z5295 u106 106),Z983,Z983⟩,⟨Z2029,(R Z6200 u82 82),Z2029,Z2029⟩,⟨(R u113 Z2955 113),(R Z7238 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4588 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 (R u74 Z1333 74) 90),Z5662,(R u90 (R u74 Z1333 74) 90),(R u90 (R u74 Z1333 74) 90)⟩,⟨Z2345,Z6490,Z2345,Z2345⟩,⟨Z3219,(R Z7556 u88 88),Z3219,Z3219⟩⟩,⟨⟨Z386,Z4878,Z386,Z386⟩,⟨Z1504,(R (R Z5776 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u113 Z2536 113),Z6664,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3399,Z7750,Z3399,Z3399⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5167 u78 78),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1892,Z5991,Z1892,Z1892⟩,⟨Z2761,Z6970,Z2761,Z2761⟩,Z3691⟩,⟨⟨(R Z1020 u82 82),(R Z5447 u106 106),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2064,(R Z6240 u88 88),Z2064,Z2064⟩,⟨(R u90 Z3004 90),(R Z7282 u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3882⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4769,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1388,(R (R Z5711 u36 36) u100 100),Z1388,Z1388⟩,⟨Z2363,Z6548,Z2363,Z2363⟩,⟨(R u127 Z3250 127),Z7611,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5058 u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5795 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),Z6706,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3510,Z7799,Z3510,Z3510⟩⟩,⟨⟨(R Z887 u22 22),Z5218,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1928,Z6039,Z1928,Z1928⟩,⟨(R u127 Z2846 127),(R Z7007 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3742⟩,⟨⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R Z5467 u36 36) u100 100),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2107,(R Z6286 u118 118),Z2107,Z2107⟩,⟨Z3068,Z7355,Z3068,Z3068⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4811,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1427,(R Z5737 u106 106),Z1427,Z1427⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6588,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),Z7660,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5101 u78 78),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5826,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6794 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3591⟩,⟨⟨Z966,Z5264,Z966,Z966⟩,⟨Z1944,Z6090,Z1944,Z1944⟩,⟨(R Z2906 u118 118),(R (R Z7203 u82 82) u88 88),(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z3793⟩,⟨⟨Z1181,Z5505,Z1181,Z1181⟩,⟨(R u44 Z2148 44),(R Z6363 u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3119,(R Z7494 u88 88),Z3119,Z3119⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4551,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u90 Z1262 90),(R (R Z5616 u36 36) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2300,Z6440,Z2300,Z2300⟩,⟨Z3194,(R Z7530 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z344 79),Z4858,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1478,(R (R Z5764 u36 36) u100 100),Z1478,Z1478⟩,⟨(R u49 Z2524 49),Z6628,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,Z7727,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5151 u36 36) u78 78) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1791,Z5939,Z1791,Z1791⟩,⟨(R Z2699 u100 100),Z6859,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3649⟩,⟨⟨Z987,Z5307,Z987,Z987⟩,⟨Z2034,(R Z6210 u82 82),Z2034,Z2034⟩,⟨Z2968,(R (R Z7246 u82 82) u118 118),Z2968,Z2968⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4634,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1344,(R (R Z5670 u36 36) u100 100),Z1344,Z1344⟩,⟨Z2350,Z6519,Z2350,Z2350⟩,⟨(R Z3227 u118 118),(R (R Z7566 u88 88) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4885 u106 106),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5781 u36 36) u100 100),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2541,Z6670,Z2541,Z2541⟩,⟨Z3456,Z7755,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5177 u78 78) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1897,Z5999,Z1897,Z1897⟩,⟨(R Z2777 u22 22),Z6976,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3699⟩,⟨⟨(R Z1046 u22 22),Z5453,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6250,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u63 Z3024 63),(R (R Z7292 u82 82) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z4777 u106 106),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z1393,(R (R Z5715 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2368,Z6559,Z2368,Z2368⟩,⟨(R u127 Z3254 127),Z7631,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z5064 u78 78) u102 102),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1617,(R (R Z5800 u102 102) u106 106),Z1617,Z1617⟩,⟨(R u49 Z2595 49),(R Z6711 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3525,(R Z7813 u118 118),Z3525,Z3525⟩⟩,⟨⟨Z922,(R Z5240 u106 106),Z922,Z922⟩,⟨Z1932,Z6055,Z1932,Z1932⟩,⟨(R u127 Z2852 127),Z7013,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3756⟩,⟨⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R Z5471 u36 36) u100 100),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R Z2130 u106 106),Z6292,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3084,Z7392,Z3084,Z3084⟩,Z4196⟩⟩,⟨⟨⟨Z262,(R (R Z4828 u36 36) u100 100),Z262,Z262⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5748,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6596 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),Z7670,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z5120 u78 78) u106 106),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5841 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2669,(R Z6802 u88 88),Z2669,Z2669⟩,Z3614⟩,⟨⟨Z971,(R (R (R Z5268 u36 36) u100 100) u102 102),Z971,Z971⟩,⟨Z2002,Z6098,Z2002,Z2002⟩,⟨(R Z2910 u88 88),(R (R Z7211 u82 82) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3800⟩,⟨⟨Z1190,(R (R Z5588 u36 36) u100 100),Z1190,Z1190⟩,⟨(R u44 Z2191 44),(R Z6375 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3123 u108 108),(R Z7503 u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩,Z4438⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4498,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1201,(R Z5601 u106 106),Z1201,Z1201⟩,⟨(R Z2238 u108 108),(R (R Z6394 u88 88) u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3151 127),(R Z7511 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z300,Z4841,Z300,Z300⟩,⟨(R u76 Z1437 76),(R (R (R Z5753 u36 36) u100 100) u102 102),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2496,Z6604,Z2496,Z2496⟩,⟨(R u127 Z3292 127),(R Z7683 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5138 u36 36) u78 78) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1736 u36 36),(R Z5849 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2680,Z6819,Z2680,Z2680⟩,Z3619⟩,⟨⟨Z976,(R (R Z5274 u36 36) u100 100),Z976,Z976⟩,⟨Z2015,(R (R Z6178 u82 82) u88 88),Z2015,Z2015⟩,⟨(R u49 Z2932 49),(R Z7226 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4568 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1318 90),Z5639,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2329,Z6455,Z2329,Z2329⟩,⟨Z3201,(R (R Z7544 u88 88) u118 118),Z3201,Z3201⟩⟩,⟨⟨Z374,(R (R Z4863 u36 36) u100 100),Z374,Z374⟩,⟨Z1493,(R (R (R Z5769 u36 36) u100 100) u106 106),Z1493,Z1493⟩,⟨(R u113 Z2529 113),(R Z6647 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3359,Z7738,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5156 u36 36) u78 78) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1814 u100 100),Z5968,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2738 113),(R Z6905 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3670⟩,⟨⟨Z1004,Z5432,Z1004,Z1004⟩,⟨Z2045,(R Z6223 u82 82),Z2045,Z2045⟩,⟨(R Z2989 u26 26),(R (R Z7255 u82 82) u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3873⟩⟩,⟨⟨⟨Z141,(R Z4756 u78 78),Z141,Z141⟩,⟨Z1362,(R Z5691 u106 106),Z1362,Z1362⟩,⟨Z2356,Z6536,Z2356,Z2356⟩,⟨(R u63 Z3237 63),Z7589,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4893,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R Z5786 u36 36) u100 100),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2546 49),(R Z6695 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3489,(R Z7764 u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5192 u78 78),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1919 u102 102),(R Z6022 u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2815 63),Z6993,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3725⟩,⟨⟨(R u86 Z1057 86),Z5460,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6264,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u127 Z3050 127),Z7322,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4802,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1412,(R Z5722 u102 102),Z1412,Z1412⟩,⟨(R (R Z2398 u78 78) u102 102),Z6566,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u127 Z3259 127),Z7645,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z5072 u78 78),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R Z1653 u88 88),(R Z5805 u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2621 113),(R Z6757 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3546,Z7831,Z3546,Z3546⟩⟩,⟨⟨Z949,(R Z5251 u106 106),Z949,Z949⟩,⟨Z1937,Z6068,Z1937,Z1937⟩,⟨Z2875,(R Z7032 u118 118),Z2875,Z2875⟩,Z3763⟩,⟨⟨Z1154,(R Z5480 u102 102),Z1154,Z1154⟩,⟨(R u44 Z2137 44),Z6314,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3093,Z7426,Z3093,Z3093⟩,(R (R Z4216 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4522,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1208 u22 22),(R (R (R Z5608 u36 36) u100 100) u102 102),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u44 Z2245 44),Z6402,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3162 127),(R Z7519 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4849 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1452,(R (R (R Z5757 u36 36) u100 100) u102 102),Z1452,Z1452⟩,⟨(R Z2505 u108 108),Z6618,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3296 127),Z7694,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z5144 u78 78),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u106 106),Z5859,(R (R (R Z1763 u66 66) u102 102) u106 106),(R (R (R Z1763 u66 66) u102 102) u106 106)⟩,⟨Z2688,Z6833,Z2688,Z2688⟩,Z3635⟩,⟨⟨Z980,(R Z5282 u102 102),Z980,Z980⟩,⟨Z2025,(R Z6194 u82 82),Z2025,Z2025⟩,⟨(R u113 Z2947 113),(R Z7234 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4578 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 (R u74 Z1326 74) 90),Z5659,(R u90 (R u74 Z1326 74) 90),(R u90 (R u74 Z1326 74) 90)⟩,⟨Z2339,Z6470,Z2339,Z2339⟩,⟨Z3210,(R (R Z7550 u88 88) u118 118),Z3210,Z3210⟩⟩,⟨⟨Z378,(R (R Z4867 u36 36) u100 100),Z378,Z378⟩,⟨Z1499,(R (R (R Z5773 u36 36) u100 100) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2533 113),Z6660,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3393,Z7744,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5161 u78 78) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1873,Z5978,Z1873,Z1873⟩,⟨(R u113 Z2745 113),(R Z6952 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3686⟩,⟨⟨(R (R Z1017 u82 82) u88 88),Z5443,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2052 u36 36),(R Z6231 u82 82),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u90 Z2995 90),(R (R Z7270 u82 82) u118 118),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4764 u78 78),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1369,(R (R (R Z5708 u36 36) u100 100) u102 102),Z1369,Z1369⟩,⟨Z2360,Z6542,Z2360,Z2360⟩,⟨(R u63 Z3247 63),Z7594,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4901,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5791 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),(R Z6702 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3496,(R Z7768 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5212 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1925,(R Z6034 u82 82),Z1925,Z1925⟩,⟨(R u127 Z2837 127),Z6998,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3732⟩,⟨⟨Z1075,(R (R (R Z5464 u36 36) u100 100) u102 102),Z1075,Z1075⟩,⟨Z2096,Z6278,Z2096,Z2096⟩,⟨(R u127 Z3061 127),Z7340,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4036⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4807,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5728,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6578,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3264,(R Z7650 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z634 15),(R Z5098 u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1657 u88 88),(R Z5817 u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2632 113),Z6767,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3575⟩,⟨⟨Z960,(R (R Z5258 u36 36) u100 100),Z960,Z960⟩,⟨Z1941,Z6079,Z1941,Z1941⟩,⟨Z2884,(R Z7181 u82 82),Z2884,Z2884⟩,Z3771⟩,⟨⟨(R Z1177 u88 88),Z5499,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2142,(R Z6350 u88 88),Z2142,Z2142⟩,⟨Z3112,Z7450,Z3112,Z3112⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4544,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1257 u26 26),(R (R Z5613 u36 36) u100 100),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),Z6414,(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨(R u127 Z3166 127),(R Z7525 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4855,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1469,(R (R (R Z5761 u36 36) u100 100) u106 106),Z1469,Z1469⟩,⟨(R u49 Z2514 49),(R Z6623 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3300 127),Z7708,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R (R Z5148 u36 36) u78 78) u100 100) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1787 u36 36),(R Z5887 u82 82),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2696 u100 100),Z6841,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3642⟩,⟨⟨Z984,(R Z5296 u106 106),Z984,Z984⟩,⟨Z2030,(R Z6202 u82 82),Z2030,Z2030⟩,⟨(R u113 Z2956 113),(R Z7242 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4593 u102 102) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R (R (R Z5663 u36 36) u100 100) u102 102),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2347,Z6494,Z2347,Z2347⟩,⟨Z3222,(R (R Z7562 u88 88) u118 118),Z3222,Z3222⟩⟩,⟨⟨Z392,Z4879,Z392,Z392⟩,⟨Z1510,(R (R Z5777 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u113 Z2537 113),(R Z6666 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,Z7751,Z3451,Z3451⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5173 u78 78) u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1893,Z5994,Z1893,Z1893⟩,⟨Z2767,Z6972,Z2767,Z2767⟩,Z3694⟩,⟨⟨(R Z1021 u88 88),Z5450,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2065,Z6242,Z2065,Z2065⟩,⟨(R u90 Z3006 90),(R Z7287 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3884⟩⟩,⟨⟨⟨Z173,Z4773,Z173,Z173⟩,⟨Z1389,(R (R Z5712 u36 36) u100 100),Z1389,Z1389⟩,⟨Z2364,Z6555,Z2364,Z2364⟩,⟨(R u127 Z3251 127),Z7617,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5061 u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5796 u102 102) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2575 113),Z6707,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3517,(R Z7801 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R Z888 u26 26),Z5219,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1929,Z6040,Z1929,Z1929⟩,⟨(R u127 Z2847 127),Z7009,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3745⟩,⟨⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R Z5468 u36 36) u100 100),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2108,(R Z6288 u118 118),Z2108,Z2108⟩,⟨Z3071,Z7359,Z3071,Z3071⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4812,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u76 Z1428 76),Z5739,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6590,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3268 63),Z7664,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),(R Z5116 u78 78),(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5827,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6795 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3594⟩,⟨⟨Z967,Z5265,Z967,Z967⟩,⟨Z1977,Z6091,Z1977,Z1977⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7204 u82 82) u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3794⟩,⟨⟨Z1187,Z5506,Z1187,Z1187⟩,⟨(R u44 Z2150 44),(R Z6366 u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3120 u108 108),(R Z7500 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z4554 u36 36) u100 100) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1265 90),(R Z5623 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2319,(R Z6442 u118 118),Z2319,Z2319⟩,⟨Z3195,(R Z7532 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1479,(R (R Z5765 u36 36) u100 100),Z1479,Z1479⟩,⟨(R u113 Z2525 113),Z6631,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,(R Z7728 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5152 u36 36) u78 78) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,(R Z5947 u118 118),Z1808,Z1808⟩,⟨Z2700,Z6860,Z2700,Z2700⟩,Z3651⟩,⟨⟨Z988,Z5308,Z988,Z988⟩,⟨Z2038,(R Z6218 u82 82),Z2038,Z2038⟩,⟨Z2977,(R Z7249 u82 82),Z2977,Z2977⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4638,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1345,(R (R Z5671 u36 36) u100 100),Z1345,Z1345⟩,⟨Z2351,Z6522,Z2351,Z2351⟩,⟨(R Z3228 u118 118),Z7568,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4887 u106 106),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1533 90),(R (R Z5782 u36 36) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2542 49),Z6671,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3458,Z7756,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z794 79),(R Z5179 u78 78),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1911,Z6006,Z1911,Z1911⟩,⟨(R Z2778 u22 22),Z6978,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3701⟩,⟨⟨(R Z1048 u22 22),(R (R Z5454 u36 36) u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6254,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u63 Z3025 63),(R Z7308 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3982⟩⟩,⟨⟨⟨Z194,Z4781,Z194,Z194⟩,⟨Z1394,(R (R Z5716 u36 36) u100 100),Z1394,Z1394⟩,⟨Z2369,Z6560,Z2369,Z2369⟩,⟨(R u127 Z3255 127),(R Z7632 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R (R Z5066 u78 78) u106 106),(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨Z1628,(R (R Z5801 u102 102) u106 106),Z1628,Z1628⟩,⟨(R u49 Z2596 49),(R Z6748 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3536,(R Z7815 u118 118),Z3536,Z3536⟩⟩,⟨⟨Z935,Z5243,Z935,Z935⟩,⟨Z1933,Z6062,Z1933,Z1933⟩,⟨Z2855,(R Z7014 u118 118),Z2855,Z2855⟩,Z3758⟩,⟨⟨Z1129,(R (R Z5472 u36 36) u100 100),Z1129,Z1129⟩,⟨(R (R Z2131 u73 73) u106 106),(R Z6294 u88 88),(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,⟨(R u44 Z3085 44),(R Z7404 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩,Z4202⟩⟩,⟨⟨⟨(R Z270 u22 22),Z4835,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u90 Z1433 90),Z5749,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2454,Z6598,Z2454,Z2454⟩,⟨(R u63 Z3272 63),(R Z7671 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z695,(R (R (R Z5128 u36 36) u78 78) u100 100),Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5842 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2670 u36 36),(R Z6803 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3615⟩,⟨⟨Z972,(R (R Z5269 u36 36) u100 100),Z972,Z972⟩,⟨Z2004,Z6099,Z2004,Z2004⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z7212 u82 82) u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z3810⟩,⟨⟨Z1191,(R Z5589 u102 102),Z1191,Z1191⟩,⟨Z2229,(R Z6378 u88 88),Z2229,Z2229⟩,⟨Z3124,(R Z7504 u88 88),Z3124,Z3124⟩,Z4454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4502,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1202,Z5604,Z1202,Z1202⟩,⟨(R Z2240 u108 108),(R (R Z6395 u88 88) u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3152 127),(R Z7512 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4845,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u76 Z1439 76),(R (R (R (R Z5754 u36 36) u100 100) u102 102) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2501 u108 108),Z6608,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3293 127),(R Z7685 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5139 u78 78) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1737,Z5853,Z1737,Z1737⟩,⟨Z2682,Z6826,Z2682,Z2682⟩,Z3620⟩,⟨⟨Z977,(R (R Z5275 u36 36) u100 100),Z977,Z977⟩,⟨Z2016,(R Z6182 u82 82),Z2016,Z2016⟩,⟨(R u113 Z2940 113),(R Z7228 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4572 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 (R u74 Z1320 74) 90),(R (R Z5653 u36 36) u100 100),(R u90 (R u74 Z1320 74) 90),(R u90 (R u74 Z1320 74) 90)⟩,⟨Z2330,Z6460,Z2330,Z2330⟩,⟨Z3202,(R Z7546 u88 88),Z3202,Z3202⟩⟩,⟨⟨Z375,(R (R Z4864 u36 36) u100 100),Z375,Z375⟩,⟨Z1495,(R (R (R Z5770 u36 36) u100 100) u106 106),Z1495,Z1495⟩,⟨(R u113 Z2530 113),(R Z6648 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3378,(R Z7739 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5158 u78 78) u102 102) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1815 u100 100),Z5970,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2739 113),(R Z6947 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3680⟩,⟨⟨Z1005,(R (R Z5433 u36 36) u100 100),Z1005,Z1005⟩,⟨Z2046,(R (R Z6226 u82 82) u118 118),Z2046,Z2046⟩,⟨(R Z2990 u26 26),(R Z7256 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3874⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4757 u78 78),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1363,(R Z5692 u106 106),Z1363,Z1363⟩,⟨Z2357,Z6538,Z2357,Z2357⟩,⟨(R u63 Z3238 63),Z7590,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4898,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1553,(R (R Z5787 u36 36) u100 100),Z1553,Z1553⟩,⟨(R u49 Z2547 49),(R Z6696 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3491,Z7765,Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5209,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1920 u102 102),(R Z6023 u118 118),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2824 63),Z6994,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3726⟩,⟨⟨(R u86 Z1058 86),Z5461,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2083,Z6266,Z2083,Z2083⟩,⟨(R u127 Z3051 127),Z7331,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4803 u36 36) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5723 u102 102),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),Z6567,(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,⟨(R u127 Z3260 127),Z7646,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z618,(R Z5091 u78 78),Z618,Z618⟩,⟨(R Z1654 u88 88),(R Z5806 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2622 113),(R Z6760 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3547,(R Z7832 u118 118),Z3547,Z3547⟩⟩,⟨⟨Z950,Z5254,Z950,Z950⟩,⟨Z1938,Z6071,Z1938,Z1938⟩,⟨Z2878,(R (R Z7174 u82 82) u88 88),Z2878,Z2878⟩,Z3764⟩,⟨⟨Z1155,Z5484,Z1155,Z1155⟩,⟨(R u44 Z2138 44),Z6318,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3099,Z7427,Z3099,Z3099⟩,(R Z4226 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4538,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1235,(R (R Z5609 u36 36) u100 100),Z1235,Z1235⟩,⟨(R u44 Z2248 44),Z6410,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3163 127),(R (R Z7520 u88 88) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4850 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1464,(R (R (R Z5758 u36 36) u100 100) u102 102),Z1464,Z1464⟩,⟨(R u49 Z2509 49),Z6619,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3297 127),(R Z7695 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z5145 u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1765,Z5860,Z1765,Z1765⟩,⟨Z2691,Z6835,Z2691,Z2691⟩,Z3637⟩,⟨⟨Z981,(R Z5283 u102 102),Z981,Z981⟩,⟨Z2027,(R Z6195 u82 82),Z2027,Z2027⟩,⟨(R u113 Z2952 113),(R Z7235 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4580 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1327 90),Z5660,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2342,Z6482,Z2342,Z2342⟩,⟨Z3213,(R Z7551 u88 88),Z3213,Z3213⟩⟩,⟨⟨Z379,(R Z4872 u102 102),Z379,Z379⟩,⟨Z1500,(R (R Z5774 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u113 Z2534 113),Z6662,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,Z7745,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5164 u78 78) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1874,Z5982,Z1874,Z1874⟩,⟨(R Z2750 u118 118),(R Z6955 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3689⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R (R Z5444 u36 36) u100 100),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2053 u36 36),Z6234,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u90 Z2998 90),(R Z7274 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4766 u78 78),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1375,(R (R Z5709 u36 36) u100 100),Z1375,Z1375⟩,⟨Z2361,Z6543,Z2361,Z2361⟩,⟨(R u127 Z3248 127),Z7596,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4902,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5792 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6703 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3498,Z7773,Z3498,Z3498⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5213 u102 102),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1926,(R Z6035 u82 82),Z1926,Z1926⟩,⟨(R u127 Z2840 127),(R Z6999 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3733⟩,⟨⟨(R u86 Z1110 86),(R (R Z5465 u36 36) u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2104,Z6280,Z2104,Z2104⟩,⟨(R u127 Z3062 127),(R Z7341 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4809,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1424 90),(R Z5735 u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6579,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),Z7651,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5099 u78 78),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5824,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z6775,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3585⟩,⟨⟨Z964,(R Z5259 u102 102),Z964,Z964⟩,⟨Z1942,Z6087,Z1942,Z1942⟩,⟨Z2891,(R Z7184 u82 82),Z2891,Z2891⟩,Z3773⟩,⟨⟨(R Z1179 u88 88),Z5503,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2144,(R Z6354 u88 88),Z2144,Z2144⟩,⟨Z3115,Z7465,Z3115,Z3115⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4546,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1259 u26 26),(R (R Z5614 u36 36) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),Z6422,(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,⟨Z3175,(R Z7527 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z341 79),Z4856,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1470,(R (R Z5762 u36 36) u100 100),Z1470,Z1470⟩,⟨(R u49 Z2515 49),(R Z6624 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3316,(R Z7710 u118 118),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5149 u36 36) u78 78) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1788 u36 36),Z5891,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2697 u100 100),Z6844,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3644⟩,⟨⟨Z985,(R Z5297 u106 106),Z985,Z985⟩,⟨Z2032,(R Z6203 u82 82),Z2032,Z2032⟩,⟨(R u113 Z2958 113),(R Z7244 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4606 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1341,(R (R Z5668 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2348,Z6495,Z2348,Z2348⟩,⟨(R Z3224 u118 118),(R Z7563 u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z394,Z4882,Z394,Z394⟩,⟨Z1516,(R (R Z5779 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u113 Z2538 113),(R Z6667 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,(R Z7752 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5174 u78 78) u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1894,Z5996,Z1894,Z1894⟩,⟨(R Z2775 u22 22),Z6974,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3696⟩,⟨⟨(R (R Z1022 u82 82) u88 88),Z5451,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2066,Z6246,Z2066,Z2066⟩,⟨(R u90 Z3009 90),(R (R Z7288 u82 82) u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3885⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4774 u36 36) u100 100),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1390,(R (R Z5713 u36 36) u100 100),Z1390,Z1390⟩,⟨Z2366,Z6556,Z2366,Z2366⟩,⟨(R u127 Z3252 127),Z7622,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R Z5062 u78 78),(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5797 u102 102) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6708,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3519,(R Z7806 u118 118),Z3519,Z3519⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z5237 u36 36) u100 100),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1930,(R Z6046 u88 88),Z1930,Z1930⟩,⟨(R u127 Z2849 127),Z7010,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3746⟩,⟨⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z5469 u36 36) u100 100),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2109,Z6290,Z2109,Z2109⟩,⟨(R u44 Z3074 44),Z7374,(R u44 Z3074 44),(R u44 Z3074 44)⟩,(R (R (R Z4152 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨Z244,Z4826,Z244,Z244⟩,⟨(R u76 Z1430 76),Z5740,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6592,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),(R Z7665 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z692 u10 10),(R (R (R Z5117 u36 36) u78 78) u100 100),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5839 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,(R Z6796 u88 88),Z2647,Z2647⟩,Z3595⟩,⟨⟨Z969,Z5266,Z969,Z969⟩,⟨Z1978,(R Z6095 u118 118),Z1978,Z1978⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R Z7205 u82 82) u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,Z3795⟩,⟨⟨Z1188,Z5507,Z1188,Z1188⟩,⟨Z2153,(R Z6368 u88 88),Z2153,Z2153⟩,⟨(R Z3121 u108 108),(R Z7501 u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z4556 u36 36) u100 100) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1268 90),(R Z5624 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2326,Z6446,Z2326,Z2326⟩,⟨Z3196,(R Z7539 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z353,(R (R Z4860 u36 36) u100 100),Z353,Z353⟩,⟨Z1481,(R (R Z5766 u36 36) u100 100),Z1481,Z1481⟩,⟨(R u113 Z2526 113),Z6639,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,Z7729,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5153 u36 36) u78 78) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1809,Z5955,Z1809,Z1809⟩,⟨(R u49 Z2706 49),Z6866,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3661⟩,⟨⟨Z989,Z5309,Z989,Z989⟩,⟨Z2039,(R Z6219 u82 82),Z2039,Z2039⟩,⟨Z2986,(R Z7250 u82 82),Z2986,Z2986⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4678,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1349,(R Z5674 u102 102),Z1349,Z1349⟩,⟨Z2352,Z6530,Z2352,Z2352⟩,⟨(R Z3229 u118 118),Z7577,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R Z403 u88 88),Z4890,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u86 Z1535 86),(R (R Z5783 u36 36) u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2543 49),Z6672,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,(R Z7757 u118 118),Z3460,Z3460⟩⟩,⟨⟨Z811,(R Z5180 u78 78),Z811,Z811⟩,⟨Z1912,Z6014,Z1912,Z1912⟩,⟨(R Z2779 u22 22),(R Z6980 u118 118),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3703⟩,⟨⟨(R u86 Z1051 86),(R Z5455 u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6255,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u63 Z3037 63),(R Z7313 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3992⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4783,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1399,(R Z5717 u102 102),Z1399,Z1399⟩,⟨Z2377,(R Z6562 u118 118),Z2377,Z2377⟩,⟨(R u127 Z3256 127),Z7634,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R Z5069 u78 78),(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨Z1629,(R Z5802 u102 102),Z1629,Z1629⟩,⟨(R u49 Z2597 49),(R (R Z6750 u82 82) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3538,Z7819,Z3538,Z3538⟩⟩,⟨⟨Z938,Z5247,Z938,Z938⟩,⟨Z1934,Z6063,Z1934,Z1934⟩,⟨Z2859,Z7018,Z2859,Z2859⟩,Z3759⟩,⟨⟨Z1130,(R Z5473 u102 102),Z1130,Z1130⟩,⟨(R (R Z2133 u73 73) u106 106),Z6302,(R (R Z2133 u73 73) u106 106),(R (R Z2133 u73 73) u106 106)⟩,⟨Z3086,Z7413,Z3086,Z3086⟩,Z4210⟩⟩,⟨⟨⟨(R Z272 u22 22),Z4837,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u90 (R u76 Z1434 76) 90),Z5750,(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨Z2478,Z6599,Z2478,Z2478⟩,⟨(R u63 Z3273 63),Z7672,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z696 u10 10),(R (R Z5131 u78 78) u106 106),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1712,(R Z5843 u106 106),Z1712,Z1712⟩,⟨(R Z2671 u36 36),(R Z6805 u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3616⟩,⟨⟨Z973,(R (R (R Z5270 u36 36) u100 100) u106 106),Z973,Z973⟩,⟨Z2006,(R Z6170 u82 82),Z2006,Z2006⟩,⟨Z2912,(R (R (R Z7213 u82 82) u88 88) u118 118),Z2912,Z2912⟩,Z3811⟩,⟨⟨Z1192,(R Z5591 u106 106),Z1192,Z1192⟩,⟨Z2230,(R Z6386 u88 88),Z2230,Z2230⟩,⟨(R u63 Z3127 63),(R Z7505 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4458⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23631 ok23631)
