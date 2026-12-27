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
private def s37561 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2023647) (lf 846751500763267080) (lf 57349)) (node (lf 15101075617) (lf 12215148598) (lf 1044956066809086000) (lf 15101075617)) (node (lf 614467) (lf 11677564974) (lf 614467) (lf 614467)) (node (lf 1153045214564941984) (lf 107758515421204) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 9731907717) (lf 3522847) (lf 8117450174931155845132) (lf 9731907717)) (node (lf 1044936279962468488) (lf 1008926174237950042) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912858300615) (lf 1080969471202000960) (lf 114912858300615) (lf 114912858300615)) (node (lf 132506789404841) (lf 1004411579695415334) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 82209907429036952849072140) (lf 3457357) (lf 1099005860212703252) (lf 82209907429036952849072140)) (node (lf 16308986035) (lf 9298122862643030704144) (lf 16308986035) (lf 16308986035)) (node (lf 51132995625029) (lf 1135030259721961548) (lf 51132995625029) (lf 51132995625029)) (node (lf 1990771) (lf 909832140437930040) (lf 1990771) (lf 1990771))) (node (node (lf 14698127515) (lf 3539325) (lf 7453331373773036159014) (lf 14698127515)) (node (lf 67623924949035) (lf 8264925063722461151272) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407790235) (lf 945830694914506760) (lf 138003407790235) (lf 138003407790235)) (node (lf 141303956283625) (lf 945870277333106768) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1597575) (lf 8657838145) (lf 7674755336560062316552) (lf 1597575)) (node (lf 56628540203047) (lf 12886237248) (lf 8117477220718175928376) (lf 56628540203047)) (node (lf 1026937276495052932) (lf 8265105211006091182126) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925351) (lf 127550328922132) (lf 1925351) (lf 1925351))) (node (node (lf 13624500363) (lf 3260715) (lf 103358119837716) (lf 13624500363)) (node (lf 102816082649227) (lf 7822176171160722800656) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535523155985) (lf 16107044940) (lf 44535523155985) (lf 44535523155985)) (node (lf 2056427) (lf 936842187357421610) (lf 2056427) (lf 2056427))) (node (node (lf 1543675923) (lf 3211609) (lf 107756703318052) (lf 1543675923)) (node (lf 31339772796951) (lf 7084333436405832597532) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510330785989) (lf 8043744303011894837332) (lf 121510330785989) (lf 121510330785989)) (node (lf 16309182643) (lf 891820491177246788) (lf 16309182643) (lf 16309182643))) (node (node (lf 85837127663781805736280076) (lf 13087408144) (lf 1044928579018031146) (lf 85837127663781805736280076)) (node (lf 35738222026781) (lf 7822284270745919422504) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605853) (lf 1004393985764278284) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255135803) (lf 1099000918718709842) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4630814725) (lf 3260675) (lf 882782497342259212) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 14228676692) (lf 7748542341442337062972) (lf 8486322021408760414342)) (node (lf 50032947060747) (lf 131953610063926) (lf 50032947060747) (lf 50032947060747)) (node (lf 7852564517) (lf 105015977410596) (lf 7852564517) (lf 7852564517))) (node (node (lf 10537246853) (lf 3211577) (lf 120952453464084) (lf 10537246853)) (node (lf 96218744414351) (lf 8855256889685120040976) (lf 96218744414351) (lf 96218744414351)) (node (lf 123159329751184) (lf 119861129461846) (lf 123159329751184) (lf 123159329751184)) (node (lf 7584211023) (lf 111057050353712) (lf 7584211023) (lf 7584211023))) (node (node (lf 1243039678521843730) (lf 3408225) (lf 936852081955274788) (lf 1243039678521843730)) (node (lf 9076653869361651925158) (lf 9150449837458353291292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 12818571284) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028053) (lf 1044942872669577284) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 778255) (lf 13087506460) (lf 1044932977064558640) (lf 778255)) (node (lf 16980123837) (lf 1008898681950797864) (lf 16980123837) (lf 16980123837)) (node (lf 139103053766869) (lf 936825694683004940) (lf 139103053766869) (lf 139103053766869)) (node (lf 14020088513050675216444) (lf 74770012078088) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11208302727) (lf 3522833) (lf 1044912086343614476) (lf 11208302727)) (node (lf 31338833158153) (lf 119857706909772) (lf 9002956971651933814852) (lf 31338833158153)) (node (lf 51132458688525) (lf 138550948364346) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911047) (lf 120959097602084) (lf 16040911047) (lf 16040911047))) (node (node (lf 13892706443) (lf 3195205) (lf 945859281344233492) (lf 13892706443)) (node (lf 62125695639569) (lf 131951059927056) (lf 62125695639569) (lf 62125695639569)) (node (lf 120410819158163) (lf 1008919572671742028) (lf 120410819158163) (lf 120410819158163)) (node (lf 62129856913489) (lf 882810542271004722) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12416376969) (lf 3482023) (lf 828753594659766310) (lf 12416376969)) (node (lf 12416639145) (lf 7896134290838605381660) (lf 12416639145) (lf 12416639145)) (node (lf 51133398278219) (lf 860280996443275272) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130743) (lf 1098987173548294214) (lf 16712130743) (lf 16712130743))) (node (node (lf 8191210140627507527822) (lf 92369916100648) (lf 909834881834975280) (lf 8191210140627507527822)) (node (lf 1564847) (lf 8264961095818015064110) (lf 1564847) (lf 1564847)) (node (lf 778327) (lf 105014500835348) (lf 778327) (lf 778327)) (node (lf 1056863) (lf 891787497707962376) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 155655) (lf 1827007) (lf 990866690986606600) (lf 155655)) (node (lf 417827) (lf 1008906383028650038) (lf 7674692309255023198258) (lf 417827)) (node (lf 1663171) (lf 119858445107246) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 122608834625556) (lf 876645) (lf 876645))) (node (node (lf 1138699) (lf 3260709) (lf 7674737324360576057356) (lf 1138699)) (node (lf 32438747488267) (lf 1117015863829921888) (lf 32438747488267) (lf 32438747488267)) (node (lf 114912858267791) (lf 8855392024062220468288) (lf 114912858267791) (lf 114912858267791)) (node (lf 136904835899561) (lf 1004418176765280294) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 114908697059469) (lf 3490127) (lf 882796790993436708) (lf 114908697059469)) (node (lf 12685090995) (lf 9298167898639304491024) (lf 12685090995) (lf 12685090995)) (node (lf 46734814781461) (lf 8265096221399022469198) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896979) (lf 990896933730746424) (lf 7986896979) (lf 7986896979))) (node (node (lf 14698111115) (lf 3473791) (lf 7453367402570055188518) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 7084369471799921393704) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029609626) (lf 1004423672310235144) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410315284712) (lf 1044949469739343952) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1335443) (lf 17249050817) (lf 8560226073697495678984) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 927847087293972544) (lf 8117513249515194957880) (lf 88859811084653856798556166)) (node (lf 12027664488512300269574) (lf 9150593962542034059310) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1990891) (lf 134155384815636) (lf 1990891) (lf 1990891))) (node (node (lf 42333143932939) (lf 3506479) (lf 91262686642196) (lf 42333143932939)) (node (lf 1400973) (lf 9297915697060171284496) (lf 1400973) (lf 1400973)) (node (lf 62128917192781) (lf 117661569302606) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943787) (lf 1044940128319766570) (lf 16040943787) (lf 16040943787))) (node (node (lf 5570224147) (lf 3359067) (lf 115454224236580) (lf 5570224147)) (node (lf 65424633258023) (lf 8855220867485170778140) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269653364932) (lf 9150566961834990714964) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13724936103172250681444) (lf 909834883244310596) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 846764701413228684) (lf 963859940119330832) (lf 7674692304856976687146) (lf 846764701413228684)) (node (lf 1423172670715281436) (lf 9298023796645367906344) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 68725987057741) (lf 76972189679628) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980598971) (lf 1098999263142862940) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 107761535877253) (lf 3350935) (lf 747674507178983436) (lf 107761535877253)) (node (lf 31338833174565) (lf 14631067738) (lf 8560280145480326545468) (lf 31338833174565)) (node (lf 129207314800843) (lf 9150539923744552026166) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638241477) (lf 122608700391460) (lf 15638241477) (lf 15638241477))) (node (node (lf 1140973575) (lf 3506491) (lf 882806686598234132) (lf 1140973575)) (node (lf 1071961176664260774) (lf 864770298393133072) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131956429430928) (lf 123159932829786) (lf 131956429430928) (lf 131956429430928)) (node (lf 7449731119) (lf 114355585286192) (lf 7449731119) (lf 7449731119))) (node (node (lf 1237015) (lf 3539297) (lf 909834881834975268) (lf 1237015)) (node (lf 1515577) (lf 117658213859356) (lf 1515577) (lf 1515577)) (node (lf 1108007568553853078) (lf 107764958093380) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114389) (lf 1099000917779185732) (lf 16712114389) (lf 16712114389))) (node (node (lf 1319055) (lf 981874339434151964) (lf 909828284765110320) (lf 1319055)) (node (lf 1548445) (lf 8265096200508301541416) (lf 1548445) (lf 1548445)) (node (lf 123709890928797) (lf 1004418175020449804) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980598973) (lf 891787497707831304) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 11208417415) (lf 3277077) (lf 7305739392490930634764) (lf 11208417415)) (node (lf 57728186064937) (lf 138549404860492) (lf 8560226109981379395658) (lf 57728186064937)) (node (lf 51132458639373) (lf 9298167921729048674362) (lf 51132458639373) (lf 51132458639373)) (node (lf 15503777959) (lf 127550328922148) (lf 15503777959) (lf 15503777959))) (node (node (lf 7600842263877932630150) (lf 3162439) (lf 936856480001851412) (lf 7600842263877932630150)) (node (lf 11216124826914795094032) (lf 1080943082922934288) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 133605092909203) (lf 1080980466318344268) (lf 133605092909203) (lf 133605092909203)) (node (lf 13577312605488242360368) (lf 909832140035276850) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12349341846) (lf 3195253) (lf 909818389160394790) (lf 12349341846)) (node (lf 1581241) (lf 8265105201110486532124) (lf 1581241) (lf 1581241)) (node (lf 104576584825608357357961242) (lf 860288693024784392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 936859779543466058) (lf 16577781943) (lf 16577781943))) (node (node (lf 4362346513) (lf 1080971124227833896) (lf 1098986069003108400) (lf 4362346513)) (node (lf 96718788228421268288241712) (lf 837765193303277614) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1827031) (lf 12818186260) (lf 1827031) (lf 1827031)) (node (lf 909407) (lf 1044909887320260616) (lf 909407) (lf 909407))))) (node (node (node (node (lf 1106053) (lf 8658067569) (lf 7231970428395444469768) (lf 1106053)) (node (lf 1315073083908046852) (lf 12483584058) (lf 7305793459875714990136) (lf 1315073083908046852)) (node (lf 11953868503918561476612) (lf 138550143057966) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 942183) (lf 114355585286164) (lf 942183) (lf 942183))) (node (node (lf 9597722763) (lf 3211559) (lf 8560199054298754662412) (lf 9597722763)) (node (lf 10994736881380117200906) (lf 1135043456478969976) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092566125297862) (lf 8265123235300205346880) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080992019110461608) (lf 1098969576328912934) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 114909770817677) (lf 3342673) (lf 990883183660941348) (lf 114909770817677)) (node (lf 12617973938) (lf 6862945485923151052828) (lf 12617973938) (lf 12617973938)) (node (lf 6241820693) (lf 8265105228598277226574) (lf 6241820693) (lf 6241820693)) (node (lf 16577896691) (lf 882810542942093372) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944730714125) (lf 102265520676922) (lf 8117477210822571278374) (lf 15944730714125)) (node (lf 138001260109979) (lf 7084387486198430908456) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555817037) (lf 1098953083654496264) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153058410315186360) (lf 990907379560972370) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1409359877) (lf 17248952545) (lf 828739301008375820) (lf 1409359877)) (node (lf 127005338443943) (lf 1080971125838446656) (lf 7674728343549600366652) (lf 127005338443943)) (node (lf 127008023109831) (lf 105565330604086) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990819) (lf 93464864047140) (lf 1990819) (lf 1990819))) (node (node (lf 9887797105876965343236) (lf 3195187) (lf 846770192460890132) (lf 9887797105876965343236)) (node (lf 26941189349415) (lf 95667175669776) (lf 26941189349415) (lf 26941189349415)) (node (lf 12396716473473078771788) (lf 136353267253326) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1974507) (lf 105015977410608) (lf 1974507) (lf 1974507))) (node (node (lf 14161207443) (lf 3539291) (lf 846774590507466788) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 7822239228152575868956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364932) (lf 8265123247394833252438) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13724936103172250566740) (lf 1004417079266902084) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 990895282651873420) (lf 1116982327450206224) (lf 8117504234619358806058) (lf 990895282651873420)) (node (lf 12953559227) (lf 117659019165736) (lf 12953559227) (lf 12953559227)) (node (lf 51132995575837) (lf 846753702135431180) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846250171) (lf 1099005867393450088) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2617319431) (lf 3178765) (lf 8560036924712169029644) (lf 2617319431)) (node (lf 26940786663433) (lf 16107462768) (lf 7674755369545411149892) (lf 26940786663433)) (node (lf 1053955576127045770) (lf 105565599039546) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1892455) (lf 111063492804644) (lf 1892455) (lf 1892455))) (node (node (lf 3154239495) (lf 3375425) (lf 945857082320945172) (lf 3154239495)) (node (lf 35737416622121) (lf 8855301925681393827856) (lf 35737416622121) (lf 35737416622121)) (node (lf 102157552558725185994768402) (lf 131956428636256) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194287) (lf 120952655151152) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237127) (lf 3178857) (lf 936859778536783908) (lf 1237127)) (node (lf 66524816023593) (lf 136349911810076) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120967255) (lf 630578720997998600) (lf 8120967255) (lf 8120967255)) (node (lf 9298276040563618513108) (lf 945864779774967878) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1269903) (lf 783718705078321192) (lf 1098979471933243440) (lf 1269903)) (node (lf 1564735) (lf 8265105207707556298792) (lf 1564735) (lf 1564735)) (node (lf 1008927827197329564) (lf 1044940126306500620) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17249050813) (lf 1044909887320129544) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 1122313) (lf 3391773) (lf 8560117989505461846028) (lf 1122313)) (node (lf 89464347826477860678582280) (lf 1135020366734786638) (lf 9003002015344788996178) (lf 89464347826477860678582280)) (node (lf 1695823) (lf 116561118134336) (lf 1695823) (lf 1695823)) (node (lf 66528037642281) (lf 105014500917286) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 26939175837705) (lf 3293511) (lf 1098987168514752532) (lf 26939175837705)) (node (lf 63225878470707) (lf 8043708236831480463376) (lf 63225878470707) (lf 63225878470707)) (node (lf 8929188018558074372242) (lf 1008923970718318668) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194345) (lf 1004423675128807474) (lf 16175194345) (lf 16175194345))) (node (node (lf 1269787) (lf 3449251) (lf 1098969576328527910) (lf 1269787)) (node (lf 2039993) (lf 9298275991627431346204) (lf 2039993) (lf 2039993)) (node (lf 138003542139091) (lf 1004410478170505224) (lf 138003542139091) (lf 138003542139091)) (node (lf 8121131113) (lf 990902981514461258) (lf 8121131113) (lf 8121131113))) (node (node (lf 10805813393) (lf 11678277678) (lf 1044946171204288560) (lf 10805813393)) (node (lf 141300197728441) (lf 9297996778346138517550) (lf 141300197728441) (lf 141300197728441)) (node (lf 8657838173) (lf 97862910623764) (lf 8657838173) (lf 8657838173)) (node (lf 2105583) (lf 6936723444023752441864) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1597573) (lf 8658034785) (lf 9002857859474782650376) (lf 1597573)) (node (lf 1315106069256880132) (lf 954870335869190202) (lf 8117450199120411656248) (lf 1315106069256880132)) (node (lf 125358554259650) (lf 8043708253324154880046) (lf 125358554259650) (lf 125358554259650)) (node (lf 1925349) (lf 122609640030228) (lf 1925349) (lf 1925349))) (node (node (lf 11476787339) (lf 3424553) (lf 8560280119092047478796) (lf 11476787339)) (node (lf 15772016811) (lf 6862945479326081286160) (lf 15772016811) (lf 15772016811)) (node (lf 8781650092016033906830) (lf 14227767372) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1925227) (lf 882810541734133802) (lf 1925227) (lf 1925227))) (node (node (lf 936836693155233932) (lf 3277139) (lf 846770192460890148) (lf 936836693155233932)) (node (lf 16376103090) (lf 7822176177757792567324) (lf 16376103090) (lf 16376103090)) (node (lf 64327672045637) (lf 9150566958536455831630) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880275) (lf 945860937725395004) (lf 16577880275) (lf 16577880275))) (node (node (lf 51131384569877) (lf 819744752043212816) (lf 8560280133385698639910) (lf 51131384569877)) (node (lf 9224227824150620029082) (lf 9297996775047603634216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605909) (lf 122604941901836) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615707) (lf 1044950569250971730) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 2483134469) (lf 3162371) (lf 1098955282677137420) (lf 2483134469)) (node (lf 127005338427527) (lf 1597516) (lf 9002893916859104002108) (lf 127005338427527)) (node (lf 1035945575395639430) (lf 12214435894) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852597349) (lf 105015306240036) (lf 7852597349) (lf 7852597349))) (node (node (lf 10537246859) (lf 3326259) (lf 107756703318036) (lf 10537246859)) (node (lf 61026049810471) (lf 8264925050528321617936) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709085573265) (lf 123159530176596) (lf 123709085573265) (lf 123709085573265)) (node (lf 2072817) (lf 122608700391472) (lf 2072817) (lf 2072817))) (node (node (lf 945853788618670227) (lf 3293533) (lf 1044936275599491108) (lf 945853788618670227)) (node (lf 135802102669491) (lf 9150422815860589019164) (lf 135802102669491) (lf 135802102669491)) (node (lf 7986667591) (lf 9150666042126304673878) (lf 7986667591) (lf 7986667591)) (node (lf 139104664576213) (lf 990899682979577924) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 778273) (lf 837759151358033948) (lf 909824986230177840) (lf 778273)) (node (lf 12685107357) (lf 136350717116456) (lf 12685107357) (lf 12685107357)) (node (lf 105181121531399715726983196) (lf 891789698409218060) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 68727329235005) (lf 7674476113383164837896) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4764917767) (lf 3375377) (lf 882782497342357516) (lf 4764917767)) (node (lf 57727112241161) (lf 16912769148) (lf 8117504248913009967172) (lf 57727112241161)) (node (lf 51132727140427) (lf 116560715481146) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040927463) (lf 114355585286180) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731956871) (lf 3506497) (lf 882808885621522452) (lf 9731956871)) (node (lf 62126769446959) (lf 116557896908816) (lf 62126769446959) (lf 62126769446959)) (node (lf 120410953392339) (lf 138554572243056) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040911023) (lf 134153237332016) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429642899) (lf 3285391) (lf 1044956066809085988) (lf 14429642899)) (node (lf 12953526455) (lf 981870486714155036) (lf 12953526455) (lf 12953526455)) (node (lf 189124053745748) (lf 122604673466376) (lf 189124053745748) (lf 189124053745748)) (node (lf 7986667575) (lf 1004423676470984774) (lf 7986667575) (lf 7986667575))) (node (node (lf 1564823) (lf 864783498371137576) (lf 936852081955274800) (lf 1564823)) (node (lf 516143) (lf 9298275998224501112872) (lf 516143) (lf 516143)) (node (lf 1135030266232471708) (lf 1098955282677751820) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16980353213) (lf 74770012209160) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1188972292932182022) (lf 3359007) (lf 8560136003903971360780) (lf 1188972292932182022)) (node (lf 128105521160329) (lf 1117009266760155220) (lf 128105521160329) (lf 128105521160329)) (node (lf 43435743043599) (lf 131954281152576) (lf 43435743043599) (lf 43435743043599)) (node (lf 13282196222757368004648) (lf 1004406082137194534) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 44533509398537) (lf 3244363) (lf 1098992666072973332) (lf 44533509398537)) (node (lf 12550856883) (lf 8855391997673941401616) (lf 12550856883) (lf 12550856883)) (node (lf 6241820755) (lf 1008926169741606988) (lf 6241820755) (lf 6241820755)) (node (lf 16175145169) (lf 882810542673657912) (lf 16175145169) (lf 16175145169))) (node (node (lf 6107389979) (lf 3391869) (lf 7674674288259443916838) (lf 6107389979)) (node (lf 1531963) (lf 95668786282536) (lf 1531963) (lf 1531963)) (node (lf 138003542139035) (lf 909801897895477256) (lf 138003542139035) (lf 138003542139035)) (node (lf 8121032761) (lf 1044946171204460618) (lf 8121032761) (lf 8121032761))) (node (node (lf 1581217) (lf 1008901980485607470) (lf 1044949469739221040) (lf 1581217)) (node (lf 1153027620231151776) (lf 7896071250339426730030) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 141302345474257) (lf 105015977410580) (lf 141302345474257) (lf 141302345474257)) (node (lf 2056431) (lf 8560036922513145774088) (lf 2056431) (lf 2056431)))))) (node (node (node (node (node (lf 155653) (lf 2023615) (lf 882780298319101960) (lf 155653)) (node (lf 303139) (lf 100066497495094) (lf 1098999263142838320) (lf 303139)) (node (lf 680003) (lf 113261375242286) (lf 680003) (lf 680003)) (node (lf 9445746397716005126304) (lf 122608700391444) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 11342520453) (lf 3178789) (lf 8560172032700990390284) (lf 11342520453)) (node (lf 1044936279962468488) (lf 1080983768276009050) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405666967755) (lf 7896134310629814681664) (lf 131405666967755) (lf 131405666967755)) (node (lf 136904835915945) (lf 1004413778718703654) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 82209907429036952849072136) (lf 3359055) (lf 91262686642212) (lf 82209907429036952849072136)) (node (lf 16308920467) (lf 8265123208911926280208) (lf 16308920467) (lf 16308920467)) (node (lf 64327672045651) (lf 1117024657037197388) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986913395) (lf 936849883938816056) (lf 7986913395) (lf 7986913395))) (node (node (lf 12550627475) (lf 3359103) (lf 7674692302657953431590) (lf 12550627475)) (node (lf 94902964506261946789871642) (lf 8855220874082240544808) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956933029675210) (lf 1004418174752014344) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283577) (lf 1004418179583852624) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1204363) (lf 17249050873) (lf 8560199052099731406856) (lf 1204363)) (node (lf 56628540137479) (lf 13087801408) (lf 8117504242315940200504) (lf 56628540137479)) (node (lf 1630279) (lf 8855401021365870575662) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 127558314950676) (lf 1990887) (lf 1990887))) (node (node (lf 7453250302387237781643) (lf 3309867) (lf 111055640756244) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 8264898028930557345808) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192783) (lf 16643981388) (lf 62128917192783) (lf 62128917192783)) (node (lf 1925323) (lf 945849386612178986) (lf 1925323) (lf 1925323))) (node (node (lf 1812111379) (lf 3277145) (lf 108856349163556) (lf 1812111379)) (node (lf 31339772698647) (lf 95667980976156) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206611) (lf 8265105231896812109908) (lf 134705007206611) (lf 134705007206611)) (node (lf 9224480056519836713138) (lf 891820484734795844) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 121506572230797) (lf 89619861962768) (lf 6936777505910978658346) (lf 121506572230797)) (node (lf 68723839311931) (lf 8265006128515753967656) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555767885) (lf 860280996711710732) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980599027) (lf 1044956072647655516) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 909804095509135372) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 14362001443) (lf 8117477222917199183932) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 136351656640566) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 6778560549) (lf 103360468844580) (lf 6778560549) (lf 6778560549))) (node (node (lf 702640716170477700) (lf 3277113) (lf 127550328537108) (lf 702640716170477700)) (node (lf 131403384971431) (lf 102264245534736) (lf 131403384971431) (lf 131403384971431)) (node (lf 131955422773392) (lf 123159664394326) (lf 131955422773392) (lf 131955422773392)) (node (lf 7584210991) (lf 122609103093808) (lf 7584210991) (lf 7584210991))) (node (node (lf 1243039678052057092) (lf 3473761) (lf 945859281344233508) (lf 1243039678052057092)) (node (lf 9076653869361651925142) (lf 10469605404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951430) (lf 122606687084582) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980582645) (lf 1044957722250641476) (lf 16980582645) (lf 16980582645))) (node (node (lf 86441664369572614215221262) (lf 89620667269148) (lf 846777889042399280) (lf 86441664369572614215221262)) (node (lf 12953559197) (lf 1080956277062467624) (lf 12953559197) (lf 12953559197)) (node (lf 121510733455517) (lf 1004417075508805644) (lf 121510733455517) (lf 121510733455517)) (node (lf 14020102025498824769596) (lf 801715503818244104) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 13355786375) (lf 3178773) (lf 1098955282677366796) (lf 13355786375)) (node (lf 57728185999397) (lf 123156241842252) (lf 9003002007648207601732) (lf 57728185999397)) (node (lf 51132727140421) (lf 7896134307331279798330) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040911015) (lf 120952655151140) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745222791) (lf 3260741) (lf 990895278289027092) (lf 11745222791)) (node (lf 62126769446929) (lf 136349106503696) (lf 62126769446929) (lf 62126769446929)) (node (lf 133604958691475) (lf 963886874261880908) (lf 133604958691475) (lf 133604958691475)) (node (lf 62129454063665) (lf 882803389875388466) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12416458889) (lf 3506545) (lf 846767993437683750) (lf 12416458889)) (node (lf 136901614297257) (lf 8043735265026314502172) (lf 136901614297257) (lf 136901614297257)) (node (lf 67626206978123) (lf 105012487651336) (lf 67626206978123) (lf 67626206978123)) (node (lf 16577880279) (lf 1098987168514957382) (lf 16577880279) (lf 16577880279))) (node (node (lf 2214830097) (lf 981877088682983464) (lf 936856480001851440) (lf 2214830097)) (node (lf 1581121) (lf 8855256906177794457646) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 122606686879764) (lf 778319) (lf 778319)) (node (lf 1007735) (lf 909801896485879816) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 155659) (lf 9445859000902036996286) (lf 1044909887320358920) (lf 155659)) (node (lf 1368227) (lf 1080963977066709046) (lf 7231970454783723536440) (lf 1368227)) (node (lf 1728707) (lf 123156980039726) (lf 1728707) (lf 1728707)) (node (lf 942181) (lf 111063492804628) (lf 942181) (lf 942181))) (node (node (lf 2885787659) (lf 3309861) (lf 7674755338759085572108) (lf 2885787659)) (node (lf 10994520702000933650442) (lf 1135030262339436640) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 131405532717255) (lf 9150539929242110165056) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905372803241) (lf 1004423674323501094) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 114908697059465) (lf 3539279) (lf 891803990382395428) (lf 114908697059465)) (node (lf 16443187379) (lf 9150666003643397701648) (lf 16443187379) (lf 16443187379)) (node (lf 64327135158293) (lf 8855392031758801862734) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896947) (lf 1044940129259290680) (lf 7986896947) (lf 7986896947))) (node (node (lf 14698373275) (lf 3506559) (lf 7674728331454972461094) (lf 14698373275)) (node (lf 103916399648939) (lf 100066832859176) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956382669815962) (lf 1044940126038065160) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854497302812360888) (lf 1044957723055947856) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 7158066364012550996100) (lf 17249018097) (lf 9003056017858387312648) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 981890282822516800) (lf 8560280143281303289912) (lf 88859811120682653817520134)) (node (lf 12027736546106338197510) (lf 9298167915131978907694) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925315) (lf 105014500835364) (lf 1925315) (lf 1925315))) (node (node (lf 42333143965709) (lf 3522863) (lf 846767993437601812) (lf 42333143965709)) (node (lf 1548429) (lf 6715398548333900709904) (lf 1548429) (lf 1548429)) (node (lf 53331750395921) (lf 119860592590926) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846250187) (lf 1098971775352168490) (lf 16846250187) (lf 16846250187))) (node (node (lf 5570256915) (lf 3391835) (lf 120952453464100) (lf 5570256915)) (node (lf 65424633258007) (lf 9297942725255005323292) (lf 65424633258007) (lf 65424633258007)) (node (lf 120960574963908) (lf 9298140914424935563348) (lf 120960574963908) (lf 120960574963908)) (node (lf 13724936103172250681428) (lf 1004413780731969604) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 990879889489084556) (lf 981874338628845584) (lf 8117414162626811232298) (lf 990879889489084556)) (node (lf 1423205656064114716) (lf 11274911784) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 53332555702301) (lf 860285394758287372) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846315739) (lf 1099000919389798492) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1105927) (lf 3211529) (lf 7231871351402665394188) (lf 1105927)) (node (lf 22542605918217) (lf 14631329882) (lf 9003002003250161090620) (lf 22542605918217)) (node (lf 120410416439435) (lf 9298113876334496874550) (lf 120410416439435) (lf 120410416439435)) (node (lf 2007269) (lf 108864469516324) (lf 2007269) (lf 2007269))) (node (node (lf 3154255887) (lf 3522875) (lf 891813885987192852) (lf 3154255887)) (node (lf 1071961176664260750) (lf 7822284257551779889168) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 131956025983066) (lf 1728595) (lf 1728595)) (node (lf 16175194347) (lf 115461539381296) (lf 16175194347) (lf 16175194347))) (node (node (lf 5838659591) (lf 3162467) (lf 936856480001851428) (lf 5838659591)) (node (lf 35737953558569) (lf 119857237147676) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798001593970114710) (lf 120959097626716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549861) (lf 1004413780866187334) (lf 16980549861) (lf 16980549861))) (node (node (lf 1564833) (lf 1008895937198424092) (lf 936849882931986480) (lf 1564833)) (node (lf 2072765) (lf 8855392010868080934952) (lf 2072765) (lf 2072765)) (node (lf 139103322218653) (lf 990896930777956364) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050869) (lf 909801896485748744) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 13355901063) (lf 3293461) (lf 7453313345080875483148) (lf 13355901063)) (node (lf 57727649128457) (lf 981897979403911246) (lf 9002956974950468698186) (lf 57727649128457)) (node (lf 12249052440094493458500) (lf 9298276008120105762874) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 9076870068535266164902) (lf 134153237332004) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187857) (lf 3211591) (lf 945863679390810132) (lf 1187857)) (node (lf 11216124835161333628944) (lf 1116971880478769168) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 133605361344659) (lf 1117009263874179148) (lf 133605361344659) (lf 133605361344659)) (node (lf 13577380161132323012656) (lf 1004413779524010034) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 12349259912) (lf 3277173) (lf 936839987327270950) (lf 12349259912)) (node (lf 16711688377) (lf 8265123215508996046876) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357895706) (lf 860290892048072712) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577650871) (lf 1004417079669555274) (lf 16577650871) (lf 16577650871))) (node (node (lf 6509830161) (lf 1134999476013858856) (lf 936857579513495600) (lf 6509830161)) (node (lf 96718788228421268288241696) (lf 7822257252446690033710) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1827023) (lf 6375735316) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 1098953083654012936) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1138821) (lf 8658067553) (lf 7674692286165279014920) (lf 1138821)) (node (lf 1315106069458231330) (lf 13087752250) (lf 7453367412465659838520) (lf 1315106069458231330)) (node (lf 11953940561512599404548) (lf 954858784151928878) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 942187) (lf 122609505796116) (lf 942187) (lf 942187))) (node (node (lf 10403029131) (lf 3227943) (lf 8117504218126684389388) (lf 10403029131)) (node (lf 90068884532267569981440010) (lf 6198808649475800924176) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8191291231262545068174) (lf 8855446067257749012544) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1117020816129425576) (lf 1099000915765919782) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 114909770817673) (lf 3162451) (lf 1044926379994693668) (lf 114909770817673)) (node (lf 134153036562610) (lf 7084306414808068325404) (lf 134153036562610) (lf 134153036562610)) (node (lf 7852433477) (lf 8855401038958056620110) (lf 7852433477) (lf 7852433477)) (node (lf 16846332147) (lf 882808887433527356) (lf 16846332147) (lf 16846332147))) (node (node (lf 18143888187405) (lf 10939367491) (lf 8560199068592405823526) (lf 18143888187405)) (node (lf 138001260044443) (lf 102265856147496) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057755) (lf 1099000913752653832) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410180968632) (lf 990907373118521426) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 2483101701) (lf 17248952513) (lf 846753699786293260) (lf 2483101701)) (node (lf 100616656707719) (lf 1116998271643877440) (lf 7748515319844572790844) (lf 100616656707719)) (node (lf 1035945575865442498) (lf 7822284278442500816950) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1597603) (lf 12818186276) (lf 1597603) (lf 1597603))) (node (node (lf 9887797112474035109892) (lf 3227955) (lf 1098971775351734292) (lf 9887797112474035109892)) (node (lf 61026184060971) (lf 783705505100316688) (lf 61026184060971) (lf 61026184060971)) (node (lf 12396644407632502292496) (lf 138552290541646) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2072811) (lf 103360468844592) (lf 2072811) (lf 2072811))) (node (node (lf 12013756563) (lf 3178845) (lf 882806686598234148) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 9150404801462079504412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134155184283844) (lf 8855446079352376918102) (lf 134155184283844) (lf 134155184283844)) (node (lf 139104933028083) (lf 945863686705791044) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 990895282853224588) (lf 1134996725959720976) (lf 828760191729549360) (lf 990895282853224588)) (node (lf 1548475) (lf 119858042454056) (lf 1548475) (lf 1548475)) (node (lf 68725718556701) (lf 882810539720867852) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846119099) (lf 630578715964833800) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4764803079) (lf 3244301) (lf 801717702841729036) (lf 4764803079)) (node (lf 57727649128487) (lf 16107724912) (lf 7748542345840383574084) (lf 57727649128487)) (node (lf 1053962173196812426) (lf 8265006138411358617658) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7047274567) (lf 111057050353700) (lf 7047274567) (lf 7047274567))) (node (node (lf 5301723143) (lf 3408193) (lf 990893079265738772) (lf 5301723143)) (node (lf 26941189333009) (lf 9150449830861283524624) (lf 26941189333009) (lf 26941189333009)) (node (lf 102158438002440724053245970) (lf 136354475212896) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943823) (lf 122610311200816) (lf 16040943823) (lf 16040943823))) (node (node (lf 1499287) (lf 3211625) (lf 1044946171204288548) (lf 1499287)) (node (lf 11511308769138242404392) (lf 138548935098396) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8120967253) (lf 74771018711048) (lf 8120967253) (lf 8120967253)) (node (lf 2023543) (lf 1004418178912763974) (lf 2023543) (lf 2023543))) (node (node (lf 1564827) (lf 878297596123529256) (lf 882808885621522480) (lf 1564827)) (node (lf 532543) (lf 8265123222106065813544) (lf 532543) (lf 532543)) (node (lf 9298167940976811344028) (lf 1044912086343999500) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980549853) (lf 1098953083653881864) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 9740061023700435124228) (lf 3473693) (lf 7305757406889440149516) (lf 9740061023700435124228)) (node (lf 101716168335497) (lf 963886879429279828) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523139655) (lf 117660629778496) (lf 44535523139655) (lf 44535523139655)) (node (lf 13282196226605860044900) (lf 860285396503117862) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 44531361882121) (lf 3342663) (lf 945866977925742612) (lf 44531361882121)) (node (lf 11289668611578869858322) (lf 8855364976076177129488) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8929206032956583854226) (lf 1080981565829988428) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16175194321) (lf 1044940128856637490) (lf 16175194321) (lf 16175194321))) (node (node (lf 1946378259) (lf 3187075) (lf 6936777503711955402790) (lf 1946378259)) (node (lf 12953526441) (lf 6715398561528040243240) (lf 12953526441) (lf 12953526441)) (node (lf 121510733439131) (lf 891817738707189768) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528306077753) (lf 990902975072010314) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12953329821) (lf 13087653934) (lf 1098989367538040880) (lf 12953329821)) (node (lf 869299194305118368) (lf 105564793733166) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6510321697) (lf 122607492284436) (lf 6510321697) (lf 6510321697)) (node (lf 2105567) (lf 7231871349203642138632) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1138823) (lf 8658034753) (lf 7674728314962298044424) (lf 1138823)) (node (lf 1368103) (lf 1008908582051905594) (lf 8560172056890246201400) (lf 1368103)) (node (lf 116561454579844) (lf 8265096203806836424750) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990885) (lf 120952655151124) (lf 1990885) (lf 1990885))) (node (node (lf 13624270987) (lf 3162411) (lf 91262015537172) (lf 13624270987)) (node (lf 12550758539) (lf 7084306408210998558736) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 14362001484) (lf 1712209) (lf 1712209)) (node (lf 7449960491) (lf 882798991828877354) (lf 7449960491) (lf 7449960491))) (node (node (lf 936836693155233928) (lf 3293523) (lf 97859890708516) (lf 936836693155233928)) (node (lf 16376103096) (lf 9150341751067296202780) (lf 16376103096) (lf 16376103096)) (node (lf 51132995510293) (lf 9298140911126400680014) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880243) (lf 990895278490615868) (lf 16577880243) (lf 16577880243))) (node (node (lf 51131384569869) (lf 837759150552727568) (lf 828755793683021866) (lf 51131384569869)) (node (lf 9224227824150619963546) (lf 105564391079976) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398294557) (lf 105012755988492) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615675) (lf 1044957723190165586) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 747674506507878412) (lf 4630618117)) (node (lf 6715398561535624495238) (lf 13825761358) (lf 7453376421863937851452) (lf 6715398561535624495238)) (node (lf 8486466157489704943750) (lf 116560447045686) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258181) (lf 122607492284452) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321394720901) (lf 3424567) (lf 111055640854548) (lf 86321394720901)) (node (lf 91277957943850287122169870) (lf 8855220860888101011472) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132505178595473) (lf 131955623329876) (lf 132505178595473) (lf 132505178595473)) (node (lf 2072805) (lf 108858027065392) (lf 2072805) (lf 2072805))) (node (node (lf 46731190509587) (lf 3342685) (lf 1098979471933243428) (lf 46731190509587)) (node (lf 135802102669479) (lf 105563585773596) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839052823) (lf 9298239994716249522262) (lf 5839052823) (lf 5839052823)) (node (lf 16980549875) (lf 990899676537126980) (lf 16980549875) (lf 16980549875))) (node (node (lf 221207) (lf 878304192388087836) (lf 936846584397054000) (lf 221207)) (node (lf 16980091067) (lf 138549740404776) (lf 16980091067) (lf 16980091067)) (node (lf 123709890978005) (lf 1004411577950584844) (lf 123709890978005) (lf 123709890978005)) (node (lf 14020102025499227619420) (lf 8117197971152999383048) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 4765048839) (lf 3408145) (lf 909804095509233676) (lf 4765048839)) (node (lf 31339370061861) (lf 16913031292) (lf 8560226106682844512324) (lf 31339370061861)) (node (lf 44535388921869) (lf 123157785346106) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577798375) (lf 115461539381284) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745239183) (lf 3522881) (lf 891816085010481172) (lf 11745239183)) (node (lf 62125695688721) (lf 117657408552976) (lf 62125695688721) (lf 62125695688721)) (node (lf 133605092925651) (lf 138555109113976) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040714415) (lf 134148203995184) (lf 16040714415) (lf 16040714415))) (node (node (lf 12282159239) (lf 3375473) (lf 1099005860212703268) (lf 12282159239)) (node (lf 12416639145) (lf 1008892084881031196) (lf 12416639145) (lf 12416639145)) (node (lf 189124053827670) (lf 105012487553032) (lf 189124053827670) (lf 189124053827670)) (node (lf 16712130803) (lf 1044943978019749958) (lf 16712130803) (lf 16712130803))) (node (node (lf 1826967) (lf 878307491728326696) (lf 990895278289027120) (lf 1826967)) (node (lf 1581247) (lf 7084369475098456277038) (lf 1581247) (lf 1581247)) (node (lf 1826911) (lf 12818087956) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345000124) (lf 828737101985251336) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1188972292932182020) (lf 3408159) (lf 7453367388276404027404) (lf 1188972292932182020)) (node (lf 101166412513416) (lf 1117009268907638868) (lf 101166412513416) (lf 101166412513416)) (node (lf 100949364644900102929465358) (lf 136352327729216) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13282196226605860044840) (lf 882810541465698342) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 82208726765350394861289480) (lf 3260747) (lf 1098993765584617492) (lf 82208726765350394861289480)) (node (lf 12282388627) (lf 8265105194513416765456) (lf 12282388627) (lf 12282388627)) (node (lf 5704933445) (lf 1117012562409111628) (lf 5704933445) (lf 5704933445)) (node (lf 17248952529) (lf 882806688410271800) (lf 17248952529) (lf 17248952529))) (node (node (lf 10537361555) (lf 3416479) (lf 8560118003799113007142) (lf 10537361555)) (node (lf 33539064487979) (lf 783718699239850024) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855819) (lf 1004413776705437704) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775554793) (lf 1044957722653294666) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1843361) (lf 1080971124630487086) (lf 1098992666072973360) (lf 1843361)) (node (lf 1153027620231119008) (lf 8265006131814288850990) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123709890896033) (lf 103360468844564) (lf 123709890896033) (lf 123709890896033)) (node (lf 2056415) (lf 9002758780282980319240) (lf 2056415) (lf 2056415)))))) (node (node (node (node (node (lf 286725) (lf 1958111) (lf 909801896485978120) (lf 286725)) (node (lf 319523) (lf 927841589735833654) (lf 1099005860212703280) (lf 319523)) (node (lf 1614019) (lf 116559910174766) (lf 1614019) (lf 1614019)) (node (lf 1153045214564843680) (lf 108864469516308) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 11342585993) (lf 3195173) (lf 9002893890470824935436) (lf 11342585993)) (node (lf 127555698237576) (lf 1135026963804553306) (lf 127555698237576) (lf 127555698237576)) (node (lf 114912858300559) (lf 8043708263219759530048) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905372803301) (lf 945860936248999974) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 82209907429036952849055752) (lf 3408207) (lf 828753594659684388) (lf 82209907429036952849055752)) (node (lf 133602945163411) (lf 8855446040869469945872) (lf 133602945163411) (lf 133602945163411)) (node (lf 51132995624981) (lf 7896161339924160348238) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852679251) (lf 945860937456959544) (lf 7852679251) (lf 7852679251))) (node (node (lf 14698111123) (lf 3383707) (lf 8117414160427787976742) (lf 14698111123)) (node (lf 94905178124558541550665770) (lf 9150368779262130241576) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8191345281055680184474) (lf 990896930509520904) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905641238713) (lf 990906273606893648) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1335435) (lf 17249050865) (lf 9002920909869565952008) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 105564055633984) (lf 8560226100085774745656) (lf 88858040197222780681601030)) (node (lf 56630687883271) (lf 8265123225404600696878) (lf 56630687883271) (lf 56630687883271)) (node (lf 1892547) (lf 134153237331988) (lf 1892547) (lf 1892547))) (node (node (lf 1155085) (lf 3359023) (lf 127550328438804) (lf 1155085)) (node (lf 12684976269) (lf 8855193839290336739344) (lf 12684976269) (lf 12684976269)) (node (lf 53331750412305) (lf 16912449612) (lf 53331750412305) (lf 53331750412305)) (node (lf 1925291) (lf 1004418177033715754) (lf 1925291) (lf 1925291))) (node (node (lf 3422724115) (lf 3293529) (lf 111055640854564) (lf 3422724115)) (node (lf 65424767508519) (lf 7822203199355556839452) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 8855401042256591503444) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 1004411581708681284) (lf 2007157) (lf 2007157))) (node (node (lf 121508719730843) (lf 927831143100301328) (lf 6936804527508742930474) (lf 121508719730843)) (node (lf 68723570860061) (lf 8855301938875533361192) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057749) (lf 765688908842614796) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599019) (lf 1044956066809110620) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13221568645) (lf 3293443) (lf 936825693676011532) (lf 13221568645)) (node (lf 1384489) (lf 14362632278) (lf 8117504244514963456060) (lf 1384489)) (node (lf 99740291179273090748661770) (lf 138550679928886) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1908965) (lf 107764957872164) (lf 1908965) (lf 1908965))) (node (node (lf 1171471) (lf 3359035) (lf 134148203610132) (lf 1171471)) (node (lf 131403384971407) (lf 8264979093723850162192) (lf 131403384971407) (lf 131403384971407)) (node (lf 1080987069898670224) (lf 131955757547606) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7449960495) (lf 114354578513968) (lf 7449960495) (lf 7449960495))) (node (node (lf 10182981046450943836164) (lf 3490145) (lf 990895278289027108) (lf 10182981046450943836164)) (node (lf 9076653869361651826838) (lf 113260167282716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999917328870719638) (lf 105015977697340) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641205973) (lf 1098986074036666436) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1319067) (lf 107212853313564) (lf 882806686598234160) (lf 1319067)) (node (lf 16980123837) (lf 1134999473396219944) (lf 16980123837) (lf 16980123837)) (node (lf 139103053766813) (lf 945860934504169484) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599029) (lf 828737101985120264) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 11208351879) (lf 3195157) (lf 6936804511016068513804) (lf 11208351879)) (node (lf 57727112224777) (lf 131952334995532) (lf 9003056050843736145988) (lf 57727112224777)) (node (lf 44535388872717) (lf 8265096210403906191418) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781959) (lf 122610311200804) (lf 16577781959) (lf 16577781959))) (node (node (lf 13892706439) (lf 3293509) (lf 1044938474622779412) (lf 13892706439)) (node (lf 11215908654132681310224) (lf 138548129792016) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 133605361377491) (lf 981901273039798348) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161132323209296) (lf 1004410480989077554) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 101165808402568) (lf 3539313) (lf 882796790993518630) (lf 101165808402568)) (node (lf 16711622839) (lf 8265096193911231774748) (lf 16711622839) (lf 16711622839)) (node (lf 51133398212635) (lf 74773166424072) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577880247) (lf 1099000917913403462) (lf 16577880247) (lf 16577880247))) (node (node (lf 4362346525) (lf 1008898686447255592) (lf 990899676335603760) (lf 4362346525)) (node (lf 35738222010417) (lf 7084387489496965791790) (lf 35738222010417) (lf 35738222010417)) (node (lf 1843423) (lf 105014769303572) (lf 1843423) (lf 1843423)) (node (lf 1007727) (lf 936823494652755976) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 286739) (lf 2105473) (lf 7674674271766769500168) (lf 286739)) (node (lf 1400995) (lf 1135007172595253302) (lf 7305757431078695960632) (lf 1400995)) (node (lf 1613893) (lf 131953073193006) (lf 1613893) (lf 1613893)) (node (lf 827459) (lf 111057050353684) (lf 827459) (lf 827459))) (node (node (lf 5033271307) (lf 3326245) (lf 7748542315054057996300) (lf 5033271307)) (node (lf 10994736881380318601250) (lf 1117024659922944112) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 113813078204559) (lf 8265105220901695832128) (lf 113813078204559) (lf 113813078204559)) (node (lf 1117024664621465828) (lf 1044957720237375526) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 88520417976457) (lf 3244369) (lf 909818389160312868) (lf 88520417976457)) (node (lf 16443220147) (lf 6420223628153316507676) (lf 16443220147) (lf 16443220147)) (node (lf 6241820741) (lf 9150539936938691559502) (lf 6241820741) (lf 6241820741)) (node (lf 8255332435) (lf 1044936275599810616) (lf 8255332435) (lf 8255332435))) (node (node (lf 8043618171440365453450) (lf 3539327) (lf 8560172046994641551398) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 7822239234749645635624) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 1098953083654234120) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284664) (lf 1098992666073096272) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1089541) (lf 17249018081) (lf 76968230027276) (lf 1089541)) (node (lf 100617059377319) (lf 1008911880586788928) (lf 7305793462074738245692) (lf 100617059377319)) (node (lf 12027736550504384708614) (lf 102266795671606) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925283) (lf 122606686879780) (lf 1925283) (lf 1925283))) (node (node (lf 42333143932933) (lf 3244337) (lf 1044926379994693652) (lf 42333143932933)) (node (lf 12617859212) (lf 6862972500923845558288) (lf 12617859212) (lf 12617859212)) (node (lf 62127843418129) (lf 123159127523406) (lf 62127843418129) (lf 62127843418129)) (node (lf 15772246187) (lf 105015306240048) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570453523) (lf 3473755) (lf 127550328537124) (lf 5570453523)) (node (lf 65424633159703) (lf 7084369465202851627036) (lf 65424633159703) (lf 65424633159703)) (node (lf 134155184283858) (lf 8855446078252865290324) (lf 134155184283858) (lf 134155184283858)) (node (lf 13724918087124272316500) (lf 936856487451033668) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 990895282853224602) (lf 1008895936393117712) (lf 9002857878166480322602) (lf 990895282853224602)) (node (lf 1423205656265465884) (lf 113260972589096) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 68725987057693) (lf 860288693293219852) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315707) (lf 1099005865245966440) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1006706695) (lf 3293449) (lf 7674593209172499939340) (lf 1006706695)) (node (lf 57727112241189) (lf 15033720928) (lf 7453376426261984362564) (lf 57727112241189)) (node (lf 1053962173398212802) (lf 8265105215404137693238) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1876165) (lf 108858027065380) (lf 1876165) (lf 1876165))) (node (node (lf 5301739535) (lf 3277117) (lf 909828284765110292) (lf 5301739535)) (node (lf 1071961176664227982) (lf 7896071233846752313360) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618231379) (lf 136354072559706) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194343) (lf 115455096930352) (lf 16175194343) (lf 16175194343))) (node (node (lf 5838921751) (lf 3260771) (lf 1044942872669356068) (lf 5838921751)) (node (lf 66524816023607) (lf 123155772080156) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510272597) (lf 127556167467103) (lf 6510272597) (lf 6510272597)) (node (lf 16980549845) (lf 1004417079401119814) (lf 16980549845) (lf 16980549845))) (node (node (lf 1826977) (lf 1080953531236483100) (lf 990893079265738800) (lf 1826977)) (node (lf 16980091037) (lf 9150539916047970631720) (lf 16980091037) (lf 16980091037)) (node (lf 139103053717661) (lf 990868890211549196) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719069) (lf 936823494652624904) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13356032135) (lf 3326229) (lf 7674674273965792755724) (lf 13356032135)) (node (lf 57728185999369) (lf 1008919577168183374) (lf 8560280156475442823248) (lf 57728185999369)) (node (lf 12249052440094493458444) (lf 12885524544) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1908841) (lf 134148203995172) (lf 1908841) (lf 1908841))) (node (node (lf 9346855575561) (lf 3227975) (lf 990899676335603732) (lf 9346855575561)) (node (lf 1466419) (lf 7822347307946563190800) (lf 1466419) (lf 1466419)) (node (lf 8929206034056162730178) (lf 1135023662652096588) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 111225898279995991730552880) (lf 1004417078058942514) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 101165808402568) (lf 3309941) (lf 990883183661023270) (lf 101165808402568)) (node (lf 1515689) (lf 9298140883638609985564) (lf 1515689) (lf 1515689)) (node (lf 104576584825607806998102042) (lf 882810539452432392) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9150697582724241866934) (lf 945866978798223434) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6510092321) (lf 864786796906020910) (lf 936859778536783920) (lf 6510092321)) (node (lf 96718788228421268288176160) (lf 8264979110216524578862) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1843297) (lf 14965669908) (lf 1843297) (lf 1843297)) (node (lf 2105595) (lf 747672308155727880) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1204357) (lf 8658067521) (lf 8117414143935113560072) (lf 1204357)) (node (lf 10773348921001831055364) (lf 102265520750650) (lf 7674728341350577111096) (lf 10773348921001831055364)) (node (lf 11953940565910645915652) (lf 1008901980485681198) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 106994141370981130044981282) (lf 115461539381268) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476770955) (lf 3309863) (lf 8560226075896518934540) (lf 11476770955)) (node (lf 12550791339) (lf 85771570872336) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092566125297806) (lf 9298167925027583557696) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1117024664621465768) (lf 93464864096298) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 720655664502898824) (lf 3195219) (lf 1098969576328445988) (lf 720655664502898824)) (node (lf 134153036562610) (lf 92369446043676) (lf 134153036562610) (lf 134153036562610)) (node (lf 5704818709) (lf 9150548944137946316878) (lf 5704818709) (lf 5704818709)) (node (lf 16443662547) (lf 1004411581171810364) (lf 16443662547) (lf 16443662547))) (node (node (lf 33537050976269) (lf 734172510832263184) (lf 8117504232420335550502) (lf 33537050976269)) (node (lf 7010609527555859234970) (lf 837761894768394280) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555816989) (lf 105012755857420) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056315) (lf 1004423677276291154) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630585349) (lf 17248821441) (lf 936825693675880460) (lf 4630585349)) (node (lf 127005875314855) (lf 1135012670153392192) (lf 8117450201319434911804) (lf 127005875314855)) (node (lf 963883583311200390) (lf 8855301946572114755638) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8929278100447367282850) (lf 6375735332) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 86321394720907) (lf 3277107) (lf 101158828245012) (lf 86321394720907)) (node (lf 61026184060967) (lf 7822203192758487072784) (lf 61026184060967) (lf 61026184060967)) (node (lf 12396716473473078771728) (lf 117661971955796) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16980517093) (lf 107764957872176) (lf 16980517093) (lf 16980517093))) (node (node (lf 14161240211) (lf 3244381) (lf 936849882931986468) (lf 14161240211)) (node (lf 93696104730988573316399126) (lf 102265050841116) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 9150593984532266614870) (lf 1761367) (lf 1761367)) (node (lf 136905641320661) (lf 945863680263340100) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 270363) (lf 756694358065217564) (lf 846774590507466800) (lf 270363)) (node (lf 12685107357) (lf 123156577386536) (lf 12685107357) (lf 12685107357)) (node (lf 68725718491165) (lf 882782499154460684) (lf 68725718491165) (lf 68725718491165)) (node (lf 9298289549712696230074) (lf 630578717038575624) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 2617368583) (lf 3293453) (lf 828739301008605196) (lf 2617368583)) (node (lf 31338833174537) (lf 16644333688) (lf 8117477227315245695044) (lf 31338833174537)) (node (lf 8634058124478159274122) (lf 12482871354) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7047274535) (lf 122609103093796) (lf 7047274535) (lf 7047274535))) (node (node (lf 5301985295) (lf 3440961) (lf 1044936275599491092) (lf 5301985295)) (node (lf 62125695688745) (lf 9664299024) (lf 62125695688745) (lf 62125695688745)) (node (lf 102158438020455122562727954) (lf 138553498501216) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943791) (lf 127556167467056) (lf 16040943791) (lf 16040943791))) (node (node (lf 1761431) (lf 3309929) (lf 990906273405468708) (lf 1761431)) (node (lf 1405189058262908968) (lf 954848888547278876) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1549304248956272724) (lf 105012487421960) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8121147479) (lf 990900782491205702) (lf 8121147479) (lf 8121147479))) (node (node (lf 1826971) (lf 819747502097350696) (lf 891816085010481200) (lf 1826971)) (node (lf 516155) (lf 9298140890235679752232) (lf 516155) (lf 516155)) (node (lf 1135030266232520860) (lf 1044957718492545036) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980549821) (lf 747672307484622856) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 9740061023700435124228) (lf 3490077) (lf 7674692288364302270476) (lf 9740061023700435124228)) (node (lf 128105521160359) (lf 1008922875703066708) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028331806791) (lf 119859653066816) (lf 61028331806791) (lf 61028331806791)) (node (lf 108807751488355205487820840) (lf 1004400584578973734) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 26940249612301) (lf 3162443) (lf 1098989367538040852) (lf 26940249612301)) (node (lf 11289920813158002606098) (lf 7896161305839299887120) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8929206034056095482002) (lf 1117010363385823308) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132507192074449) (lf 1044957721042681906) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3959660571) (lf 3219847) (lf 6936804525309719674918) (lf 3959660571)) (node (lf 16711688377) (lf 6862972514117985091624) (lf 16711688377) (lf 16711688377)) (node (lf 138003542139083) (lf 1004411577682149384) (lf 138003542139083) (lf 138003542139083)) (node (lf 8121131065) (lf 1004423676739420234) (lf 8121131065) (lf 8121131065))) (node (node (lf 15100813469) (lf 1008901980485435427) (lf 945870276460675120) (lf 15100813469)) (node (lf 1153027620231151800) (lf 864786791067549742) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510223393) (lf 105015708942356) (lf 6510223393) (lf 6510223393)) (node (lf 2105535) (lf 7453232278088559411208) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1204359) (lf 8657969249) (lf 8560172030501967134728) (lf 1204359)) (node (lf 30239724216359) (lf 1080966176089964602) (lf 9002893914660080746552) (lf 30239724216359)) (node (lf 125357547602052) (lf 8855392014166615818286) (lf 125357547602052) (lf 125357547602052)) (node (lf 1876163) (lf 122610311200788) (lf 1876163) (lf 1876163))) (node (node (lf 11476885643) (lf 3195179) (lf 3221520404) (lf 11476885643)) (node (lf 15772115115) (lf 92368640737296) (lf 15772115115) (lf 15772115115)) (node (lf 53331750412365) (lf 14630469708) (lf 53331750412365) (lf 53331750412365)) (node (lf 7181262891) (lf 1004410480452206634) (lf 7181262891) (lf 7181262891))) (node (node (lf 936836693155217544) (lf 3342675) (lf 101158828245028) (lf 936836693155217544)) (node (lf 1499191) (lf 9297915703657241051164) (lf 1499191) (lf 1499191)) (node (lf 64327672045589) (lf 9150593980134220103758) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315731) (lf 1044940129527726140) (lf 16846315731) (lf 16846315731))) (node (node (lf 85837127537679366701088780) (lf 864780748316999696) (lf 846770192460939306) (lf 85837127537679366701088780)) (node (lf 9224227823600260169882) (lf 864783492532666408) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605901) (lf 76972189581324) (lf 68725718605901) (lf 68725718605901)) (node (lf 8255332443) (lf 1098993770618060882) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 2483200005) (lf 3195139) (lf 76969035464716) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 13826023502) (lf 7674737350748855124028) (lf 8486322024707362447522)) (node (lf 1663051) (lf 117659958689846) (lf 1663051) (lf 1663051)) (node (lf 7047258149) (lf 105015708942372) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731940485) (lf 3506487) (lf 114354578391060) (lf 9731940485)) (node (lf 91277957943850287122137102) (lf 7084369458605781860368) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132506252353681) (lf 136353669906516) (lf 132506252353681) (lf 132506252353681)) (node (lf 138554573144292) (lf 122608834625584) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 1243008891726479364) (lf 3318163) (lf 882808885621522468) (lf 1243008891726479364)) (node (lf 135801968418983) (lf 7896071240443822080028) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 9150666047623862812768) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662549) (lf 1004423676336767044) (lf 16443662549) (lf 16443662549))) (node (node (lf 221199) (lf 864780749122306076) (lf 945853783786012720) (lf 221199)) (node (lf 1581245) (lf 927833887450169384) (lf 1581245) (lf 1581245)) (node (lf 139103322218715) (lf 909804096918732812) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658288700) (lf 74769206771720) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9597689991) (lf 3457297) (lf 936825693676109836) (lf 9597689991)) (node (lf 26940786647049) (lf 113260637044812) (lf 9002947964452679057476) (lf 26940786647049)) (node (lf 51132458688581) (lf 131953878499386) (lf 51132458688581) (lf 51132458688581)) (node (lf 15638257863) (lf 115455096930340) (lf 15638257863) (lf 15638257863))) (node (node (lf 13892722831) (lf 3547567) (lf 909830483788398612) (lf 13892722831)) (node (lf 35737416572945) (lf 119856431841296) (lf 35737416572945) (lf 35737416572945)) (node (lf 118211795902611) (lf 954876376337989708) (lf 118211795902611) (lf 118211795902611)) (node (lf 8855513644349823500462) (lf 134155384815664) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429642887) (lf 3408241) (lf 765703199339659302) (lf 14429642887)) (node (lf 1515703) (lf 1116978477548535836) (lf 1515703) (lf 1515703)) (node (lf 189124053827668) (lf 860278797419986952) (lf 189124053827668) (lf 189124053827668)) (node (lf 16712130791) (lf 1044943972181205062) (lf 16712130791) (lf 16712130791))) (node (node (lf 1564815) (lf 11275624488) (lf 1044938474622779440) (lf 1564815)) (node (lf 1564859) (lf 100067235512366) (lf 1564859) (lf 1564859)) (node (lf 794719) (lf 6375637012) (lf 794719) (lf 794719)) (node (lf 1056891) (lf 846751500763168776) (lf 1056891) (lf 1056891)))) (node (node (node (lf 9731907719) (lf 3473695) (lf 7674728317161321299980) (lf 9731907719)) (node (lf 127555698237606) (lf 1008923975214694486) (lf 127555698237606) (lf 127555698237606)) (node (lf 100949364644900102929432590) (lf 138551351017536) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13282196226605860028456) (lf 882796792805621798) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 82209907356971112272592904) (lf 3342667) (lf 1044956066809085972) (lf 82209907356971112272592904)) (node (lf 16308953267) (lf 8855401004873196158992) (lf 16308953267) (lf 16308953267)) (node (lf 7852433491) (lf 1135026961187029068) (lf 7852433491) (lf 7852433491)) (node (lf 141303419314385) (lf 1004410481391730744) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10537361547) (lf 3473789) (lf 7231970444888118886438) (lf 10537361547)) (node (lf 67624059232299) (lf 7600842277067709333544) (lf 67624059232299) (lf 67624059232299)) (node (lf 120410684874907) (lf 936823495659749384) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554745) (lf 1098989367538212938) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12953329809) (lf 837769597188259894) (lf 1044950569250865200) (lf 12953329809)) (node (lf 565315) (lf 8855301942174068244526) (lf 565315) (lf 565315)) (node (lf 1153045214564942032) (lf 122608163454996) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2056383) (lf 9002776794681489833992) (lf 2056383) (lf 2056383)))))) (node (node (node (node (node (lf 90119) (lf 1958079) (lf 936823494652854280) (lf 90119)) (node (lf 352291) (lf 981884785264377910) (lf 7231970451485188653106) (lf 352291)) (node (lf 1630403) (lf 117659421818926) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 108858027065364) (lf 843877) (lf 843877))) (node (node (lf 756683911430455428) (lf 3227941) (lf 7453376395475658784780) (lf 756683911430455428)) (node (lf 1400875) (lf 1080987066810892384) (lf 1400875) (lf 1400875)) (node (lf 131405666967751) (lf 8265096213702441074752) (lf 131405666967751) (lf 131405666967751)) (node (lf 132506789388457) (lf 945847187588923430) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 79724190736521) (lf 3457359) (lf 846767993437601828) (lf 79724190736521)) (node (lf 8929061901273685835922) (lf 9150593946049359642640) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135158341) (lf 8043735292514105196622) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679219) (lf 1004418177973239864) (lf 7852679219) (lf 7852679219))) (node (node (lf 12550627467) (lf 3408255) (lf 8560136018197622521894) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 9297942731852075089960) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 990866691188293640) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956185273) (lf 1004423677142073424) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1597579) (lf 17249050849) (lf 8117504215927661133832) (lf 1597579)) (node (lf 88859811120685952419553314) (lf 107215269232704) (lf 9002947957855609290808) (lf 88859811120685952419553314)) (node (lf 12027736550504854511682) (lf 8855446057362144362542) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1892515) (lf 134148203995156) (lf 1892515) (lf 1892515))) (node (node (lf 42332338626571) (lf 3457327) (lf 134148203511828) (lf 42332338626571)) (node (lf 1548459) (lf 9150341744470226436112) (lf 1548459) (lf 1548459)) (node (lf 62127843434513) (lf 116562057658446) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943819) (lf 1004423674591936554) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570207763) (lf 3342681) (lf 114354578391076) (lf 5570207763)) (node (lf 30239992635415) (lf 8264925057125391384604) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206597) (lf 8265123246295321624660) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727597867093) (lf 909834889686761540) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 121506840682637) (lf 954852740864573456) (lf 7231970447087142141994) (lf 121506840682637)) (node (lf 68723839311901) (lf 9150449844055423057960) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555767837) (lf 105012756086796) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599003) (lf 1044957723861254236) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 1044912086343516172) (lf 13221601413)) (node (lf 26940786663461) (lf 14362894422) (lf 8560226102284798001212) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 7896134305132256542774) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443580645) (lf 107758515421220) (lf 16443580645) (lf 16443580645))) (node (node (lf 1140973579) (lf 3391803) (lf 846777889042399252) (lf 1140973579)) (node (lf 855780147877691534) (lf 105562780467216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1080987069898670224) (lf 136353804124246) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7449927727) (lf 114362027737136) (lf 7449927727) (lf 7449927727))) (node (node (lf 1243039678521843716) (lf 3514795) (lf 1044938474622779428) (lf 1243039678521843716)) (node (lf 9076653868811560468630) (lf 116558702215196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 122608700391487) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114405) (lf 1098986069003329604) (lf 16712114405) (lf 16712114405))) (node (node (lf 1319063) (lf 927831143905607708) (lf 891813885987192880) (lf 1319063)) (node (lf 139101174472861) (lf 8043708250025619996712) (lf 139101174472861) (lf 139101174472861)) (node (lf 139103322218709) (lf 945832893937762316) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599005) (lf 846751500763037704) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 13355835527) (lf 3227925) (lf 7231952416195958210572) (lf 13355835527)) (node (lf 31339370061833) (lf 136352529055820) (lf 8117504252211544850506) (lf 31339370061833)) (node (lf 51132727140365) (lf 8265105217603160948794) (lf 51132727140365) (lf 51132727140365)) (node (lf 16577781927) (lf 127556167467044) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892968591) (lf 3342661) (lf 1098981670956531732) (lf 13892968591)) (node (lf 11216124835161333678120) (lf 963849490866470928) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 120410953375891) (lf 1008922871206674508) (lf 120410953375891) (lf 120410953375891)) (node (lf 13577380161132323209264) (lf 1004411580500721714) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10738647176) (lf 3178869) (lf 891803990382477350) (lf 10738647176)) (node (lf 12953526441) (lf 9298113862040845713436) (lf 12953526441) (lf 12953526441)) (node (lf 104576584825608357357961290) (lf 860285394489851912) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577781975) (lf 936859785985917002) (lf 16577781975) (lf 16577781975))) (node (node (lf 6509830173) (lf 1080956280485314600) (lf 1044942872669356080) (lf 6509830173)) (node (lf 70922862534705) (lf 102266258800686) (lf 70922862534705) (lf 70922862534705)) (node (lf 1827035) (lf 122606955347988) (lf 1827035) (lf 1827035)) (node (lf 1007711) (lf 990866690986508296) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658067577) (lf 8560117987306438590472) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 864793393975787578) (lf 7674692312553558081592) (lf 1466531)) (node (lf 11953940565911115702338) (lf 136351119769646) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 876647) (lf 122609103093780) (lf 876647) (lf 876647))) (node (node (lf 5033517067) (lf 3162407) (lf 8117477196528920117260) (lf 5033517067)) (node (lf 10994736874783047434250) (lf 1135039058432458864) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405532684431) (lf 8855401031261475225664) (lf 131405532684431) (lf 131405532684431)) (node (lf 9150666052579048063144) (lf 1098983323579875366) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 114908697043081) (lf 3260753) (lf 936839987327189028) (lf 114908697043081)) (node (lf 16443220153) (lf 6715371533333206204444) (lf 16443220153) (lf 16443220153)) (node (lf 7852499029) (lf 8043744299713359953998) (lf 7852499029) (lf 7852499029)) (node (lf 7718199347) (lf 1098979471933562936) (lf 7718199347) (lf 7718199347))) (node (node (lf 1286173) (lf 89619861889040) (lf 7674755353052736733222) (lf 1286173)) (node (lf 138001260109995) (lf 9297978760649094119464) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555817045) (lf 1098983321566609416) (lf 53332555817045) (lf 53332555817045)) (node (lf 1121531563521933496) (lf 1099000918584492112) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 872488965) (lf 17249018049) (lf 76969035333644) (lf 872488965)) (node (lf 96218610196615) (lf 1080969474624847936) (lf 7453367414664683094076) (lf 96218610196615)) (node (lf 98531217821735768159698950) (lf 7822257256844736544822) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990851) (lf 105014769303588) (lf 1990851) (lf 1990851))) (node (node (lf 9887580933094851559428) (lf 3162419) (lf 1098969576328445972) (lf 9887580933094851559428)) (node (lf 1433647) (lf 7084333429808762830864) (lf 1433647) (lf 1433647)) (node (lf 62128917192721) (lf 131955220676686) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980517099) (lf 105015708942384) (lf 16980517099) (lf 16980517099))) (node (node (lf 12013723795) (lf 3490139) (lf 134148203610148) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 100066027552796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134154714497220) (lf 9298167936022699835476) (lf 134154714497220) (lf 134154714497220)) (node (lf 13724936101522781798484) (lf 936856481008582724) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 8117414157133615939724) (lf 1080953530431176720) (lf 7674728333653995716650) (lf 8117414157133615939724)) (node (lf 12953559227) (lf 116559507521576) (lf 12953559227) (lf 12953559227)) (node (lf 68725718556749) (lf 828739303625916428) (lf 68725718556749) (lf 68725718556749)) (node (lf 16846250203) (lf 1099005860212703327) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1543577607) (lf 3326217) (lf 8117315066942334484492) (lf 1543577607)) (node (lf 31339370061863) (lf 15033983072) (lf 7674737355146901635140) (lf 31339370061863)) (node (lf 981897982089117834) (lf 9298276005921082507318) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443547845) (lf 122608834625572) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301723147) (lf 3350935) (lf 936849882931986452) (lf 5301723147)) (node (lf 8781505959233624260750) (lf 8265006115321614434320) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222141603906) (lf 138553095848026) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194319) (lf 120959097602096) (lf 16175194319) (lf 16175194319))) (node (node (lf 1237139) (lf 3342691) (lf 1098986069003108388) (lf 1237139)) (node (lf 66524279136297) (lf 131951865233436) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120885333) (lf 860264503768612872) (lf 8120885333) (lf 8120885333)) (node (lf 16443547861) (lf 945864786217418822) (lf 16443547861) (lf 16443547861))) (node (node (lf 1269911) (lf 1134996726765027356) (lf 1044936275599491120) (lf 1269911)) (node (lf 16980091037) (lf 9298113868637915480104) (lf 16980091037) (lf 16980091037)) (node (lf 1135030266232520916) (lf 1004423672578670604) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17249050845) (lf 990866690986377224) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 7305658333200028598407) (lf 3375389) (lf 8117396131735627300876) (lf 7305658333200028598407)) (node (lf 89464347826477860678582308) (lf 1080977171206242382) (lf 9003056057440805912656) (lf 89464347826477860678582308)) (node (lf 12249052440094493409292) (lf 113262583201856) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 66527500738601) (lf 134155384815652) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 26939175854089) (lf 3260743) (lf 1098986069003108372) (lf 26939175854089)) (node (lf 32439284424723) (lf 7896134284241535614992) (lf 32439284424723) (lf 32439284424723)) (node (lf 8043744303020015894674) (lf 981902372551442508) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577380161131920359472) (lf 1004418177570586674) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 12349341832) (lf 3252619) (lf 1044926379994775590) (lf 12349341832)) (node (lf 16711622825) (lf 9298167905236374257692) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439179) (lf 882780300131205128) (lf 121510733439179) (lf 121510733439179)) (node (lf 2039929) (lf 1004418179181199434) (lf 2039929) (lf 2039929))) (node (node (lf 1319069) (lf 878307492130979886) (lf 990902974870536240) (lf 1319069)) (node (lf 96718788228421268019740704) (lf 8855274920576303972398) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 6510321745) (lf 105015306240020) (lf 6510321745) (lf 6510321745)) (node (lf 2105591) (lf 6789149491433807593480) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1335429) (lf 8658034801) (lf 8560136001704948105224) (lf 1335429)) (node (lf 10773348921001831055364) (lf 927843788759089210) (lf 7748515317645549535288) (lf 10773348921001831055364)) (node (lf 97926681115943859833552900) (lf 1080959575597350958) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 115455096930324) (lf 1892581) (lf 1892581))) (node (node (lf 13624254603) (lf 3326247) (lf 9002956940865608237068) (lf 13624254603)) (node (lf 11745452171) (lf 6420223621556246741008) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125265038) (lf 13825065036) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1117024664621449384) (lf 1004400584847409194) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 936828446616682632) (lf 3227987) (lf 93461709930532) (lf 936828446616682632)) (node (lf 16376070322) (lf 756690504405811228) (lf 16376070322) (lf 16376070322)) (node (lf 7852433429) (lf 9298122896727891165262) (lf 7852433429) (lf 7852433429)) (node (lf 16443662515) (lf 936852082962071612) (lf 16443662515) (lf 16443662515))) (node (node (lf 51129237020685) (lf 756694357259911184) (lf 8560226090190170095654) (lf 51129237020685)) (node (lf 9224227824150620029098) (lf 7822257249148155150376) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398294605) (lf 76972189450252) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389615723) (lf 1044950575089516626) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1409392645) (lf 9482761497348356702400) (lf 1044912086343385100) (lf 1409392645)) (node (lf 127005875364007) (lf 1335372) (lf 8560172059089269456956) (lf 127005875364007)) (node (lf 1035941177349128326) (lf 9298023804341949300790) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1876069) (lf 14965669924) (lf 1876069) (lf 1876069))) (node (node (lf 9731940491) (lf 3309875) (lf 103358119936020) (lf 9731940491)) (node (lf 25841409253391) (lf 7895990169053459496976) (lf 25841409253391) (lf 25841409253391)) (node (lf 132506252353743) (lf 119860995244116) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974501) (lf 107758515421232) (lf 1974501) (lf 1974501))) (node (node (lf 14161436819) (lf 3277149) (lf 990893079265738788) (lf 14161436819)) (node (lf 101717107957927) (lf 8264979100320919928860) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839151175) (lf 9298167937122211463254) (lf 5839151175) (lf 5839151175)) (node (lf 16712114419) (lf 1004418178778546244) (lf 16712114419) (lf 16712114419))) (node (node (lf 270351) (lf 819744752848519196) (lf 882803388063301680) (lf 270351)) (node (lf 16980091067) (lf 131952670539816) (lf 16980091067) (lf 16980091067)) (node (lf 105180088500219139439820828) (lf 1004410478438940684) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2072701) (lf 6936606350433440595976) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617434119) (lf 3326221) (lf 846753699786522636) (lf 2617434119)) (node (lf 57728185999399) (lf 16644595832) (lf 8560199085085080240196) (lf 57728185999399)) (node (lf 44535388921925) (lf 113262180548666) (lf 44535388921925) (lf 44535388921925)) (node (lf 6912794663) (lf 114362027737124) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731956875) (lf 3473729) (lf 1098979471933243412) (lf 9731956875)) (node (lf 35737416622097) (lf 113259361976336) (lf 35737416622097) (lf 35737416622097)) (node (lf 102158438020456222074355730) (lf 136355548954736) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040911055) (lf 127550328922160) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282159251) (lf 3342697) (lf 1044949469739221028) (lf 12282159251)) (node (lf 1405189058732695592) (lf 963856087936237596) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 189122443133012) (lf 74773166194696) (lf 189122443133012) (lf 189122443133012)) (node (lf 8121147447) (lf 990900776048754758) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237135) (lf 837761900606865448) (lf 909830483788398640) (lf 1237135)) (node (lf 516151) (lf 8855446054063609479208) (lf 516151) (lf 516151)) (node (lf 1135028616763703452) (lf 1098983321835044876) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104664395965) (lf 765686706262540296) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1188972292462395396) (lf 3522845) (lf 7748479264659274694668) (lf 1188972292462395396)) (node (lf 128104447402121) (lf 1080980469741125716) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028197556295) (lf 123158187999296) (lf 61028197556295) (lf 61028197556295)) (node (lf 13282160193960349040680) (lf 1004403883113906214) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 44533509398541) (lf 3195211) (lf 990906273405468692) (lf 44533509398541)) (node (lf 11289920815357025861650) (lf 8265096187314162008080) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1744981) (lf 1135024762163740748) (lf 1744981) (lf 1744981)) (node (lf 17248952553) (lf 1099000916571226162) (lf 17248952553) (lf 17248952553))) (node (node (lf 6107144219) (lf 3375485) (lf 7231952430489609371686) (lf 6107144219)) (node (lf 16711622825) (lf 7084333443002902364200) (lf 16711622825) (lf 16711622825)) (node (lf 121510733373595) (lf 909832137216704520) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034793) (lf 1044946177043005514) (lf 8658034793) (lf 8658034793))) (node (node (lf 1319057) (lf 1008901984982138926) (lf 990906273405468720) (lf 1319057)) (node (lf 9445602264933595545760) (lf 7822284274044454305838) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 106390194929471084095471648) (lf 101161445556244) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056439) (lf 7674593206973476683784) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1335431) (lf 8657969217) (lf 9002902895471056437256) (lf 1335431)) (node (lf 30239724199943) (lf 1135009371618508858) (lf 8117459206319666413624) (lf 30239724199943)) (node (lf 1026937276495052932) (lf 9150539919346505515054) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876131) (lf 127556167467028) (lf 1876131) (lf 1876131))) (node (node (lf 13624369291) (lf 3244331) (lf 101158828146708) (lf 13624369291)) (node (lf 15771984011) (lf 756683907336044560) (lf 15771984011) (lf 15771984011)) (node (lf 62127843434573) (lf 15033172044) (lf 62127843434573) (lf 62127843434573)) (node (lf 1958123) (lf 1004411579963850794) (lf 1958123) (lf 1958123))) (node (node (lf 1204243) (lf 3178841) (lf 103358119936036) (lf 1204243)) (node (lf 31339772796967) (lf 6862972507520915324956) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 9150666037728258162766) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 1098981670956818492) (lf 16846315699) (lf 16846315699))) (node (node (lf 85837127663781805736280084) (lf 10939924496) (lf 936842186350526506) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 7600923341861002149928) (lf 1548349) (lf 1548349)) (node (lf 51133398229021) (lf 747674510333100044) (lf 51133398229021) (lf 51133398229021)) (node (lf 8255332411) (lf 1098993765584724050) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 828739301008506892) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 14228414548) (lf 7674755365147364638780) (lf 8486285992611741450374)) (node (lf 50033081294923) (lf 123157516910646) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852564549) (lf 101161445556260) (lf 7852564549) (lf 7852564549))) (node (node (lf 10537279629) (lf 3522871) (lf 115454224236564) (lf 10537279629)) (node (lf 91277957943849737030778894) (lf 100065222246416) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131956429430990) (lf 138552693194836) (lf 131956429430990) (lf 131956429430990)) (node (lf 1957999) (lf 111063492804656) (lf 1957999) (lf 1957999))) (node (node (lf 10182981046450943836164) (lf 3375457) (lf 891816085010481188) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 8265006121918684200988) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 105012756471820) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028069) (lf 1044942878508122180) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 778267) (lf 10940022812) (lf 990889780730806320) (lf 778267)) (node (lf 12953559197) (lf 954855485617045544) (lf 12953559197) (lf 12953559197)) (node (lf 123709890977949) (lf 1004413776973873164) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020102025499227422780) (lf 747672307484491784) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 10134560903) (lf 3490065) (lf 990868890009862156) (lf 10134560903)) (node (lf 57727649128485) (lf 117658683621452) (lf 8117513256112264724548) (lf 57727649128485)) (node (lf 42336231399437) (lf 136351925076026) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257831) (lf 122609640030244) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745222795) (lf 3178821) (lf 936852081955274772) (lf 11745222795)) (node (lf 62126769446953) (lf 123154966773776) (lf 62126769446953) (lf 62126769446953)) (node (lf 133605361361107) (lf 963883575726948428) (lf 133605361361107) (lf 133605361361107)) (node (lf 1974385) (lf 860290894866645042) (lf 1974385) (lf 1974385))) (node (node (lf 14429905047) (lf 3457393) (lf 801731996492890150) (lf 14429905047)) (node (lf 16711622839) (lf 1134992876326453276) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 1004393985495842824) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 1044957722384859206) (lf 16712130775) (lf 16712130775))) (node (node (lf 1826959) (lf 13087604776) (lf 1098981670956531760) (lf 1826959)) (node (lf 1564855) (lf 7822239238048180518958) (lf 1564855) (lf 1564855)) (node (lf 778331) (lf 14965571604) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 882780298319003656) (lf 1056879) (lf 1056879)))) (node (node (node (lf 11342520455) (lf 3490079) (lf 7748515293456293724172) (lf 11342520455)) (node (lf 127554691580040) (lf 1008923977362178134) (lf 127554691580040) (lf 127554691580040)) (node (lf 100949364644899552838074382) (lf 963875879145537600) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905372803303) (lf 1004410480183771174) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 82209907429028706310520840) (lf 3391821) (lf 1098999263142838292) (lf 82209907429028706310520840)) (node (lf 12550824083) (lf 9150548910053085855760) (lf 12550824083) (lf 12550824083)) (node (lf 5704933397) (lf 1117015860944044108) (lf 5704933397) (lf 5704933397)) (node (lf 1153054011731804368) (lf 1004411580903374904) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12550643867) (lf 3506557) (lf 7305757421183091310630) (lf 12550643867)) (node (lf 32439015923739) (lf 7822203205952626606120) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003407855771) (lf 945860934235734024) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775456441) (lf 1099000918181838922) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15100813457) (lf 864791194952532022) (lf 1098993765584617520) (lf 15100813457)) (node (lf 581699) (lf 9298023799943902789678) (lf 581699) (lf 581699)) (node (lf 1013431976714698912) (lf 107764957872148) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2023663) (lf 828737101985349640) (lf 2023663) (lf 2023663)))))))
set_option maxRecDepth 524288 in
private def p37561 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfd61ed83f487e70f6c1f946018bca18022c5c5e70b15161e2f385868b0b179c2c245898bce1622940c409250117fe2f285fe8bfb17942fe46038bca180a9d3c40727554dee1b293a68c67102c9bd40218c66008299cc1f326714b1e2f492c6a5a70f7c96953c1808e4a6a9dfc6d10dfd4ef608d8065047d0b2e11d82410cc60b2a9a2c03f082925c69a28414913325c444c53bb82aa4e2c0b348bb92e222ea9dcc06503c125464a882f4a76f07dc08d53b58e5a4ece20a88e512d94ec60929390a75f07e41fc53ad90d625b29d5c06d0cd210ea3d1c20f0f521e8c18353a981c6037c015441587fa10529d3c3df0ec2054c1a153a58b8e18029d1d0c123b6065482f50eb89fa145c28990ea89e3102c27853a187c2036c95d539f83124e7606b81e0a7371914349487791ba21da9ccc7a9072d107e022841ea72b197c34946cb8d9a1b2c31a4fcf87be054c19f4fb3a72a3f3c0cc819b1f653f3e7e781951f754e5e32f868ea72b3f1c7db819720294e4e87784ff24c14e461fe803f02864d1420a44f18e4213c29c7c40b080a14ba9c6c17d017206a29c5c5e9250a4df43b38548a3ff47a4862850923fd4e260fd816889e304dc278538788121ab431a40218c4a008412053858bca07ec413860087330f741cc538383f618029c0d37703de073c0d6537fa6f24df60308240a6f7179c2f484eca6f3199c331880a85eb082417a537783de05929bac7a907314bde41292f687ef20a41fb5373881613c29b8c955109b24f4426536f8416197c11e536d87b607e41e083f6a54f032c1eb86c3103a12bc98386ed114b4a9c452536b81960af21cdc3dd07354da61ee87a907354d9e0f880bf02310b361f082cca6cb0f6c0f983f2a6c718ec33c536185924d7e36c86d50c694d7629b855888230ff4208535b840e022c14843fb906a0fea9acc63b08294956233846508b649529abcc0f18f60b5c57153558fee1fb43c8535382aa151a9a8c1c5039e059a9a7c207011e0a42472c93d11c94d360e281cf02d94d2e093803d0a164d269649347a586050a435c93d10d54d16473886d919e21b29a1c6210c461ed2942c669250912562f284b901ba12529a0c3db106a08041fb533f906a08041fc533d8d860f6416d80cb057525764bc897b12b94cee06d8118a6730f1c99bc82907f14cd640a83eaa667177440e84af0bed4cc60fe83f8a65f226c441532d8e0e145c092814305ea0474431532ba626208c4055329880e17ac2f4843a8c0b20d430247878efe1e1c40553278a2e050a457c08f051d04764b988ae822f04740e48116a64b0b5416f8aae8c0b1794100860482df18d439986bc82d705ac0e3816ea64704dc27a433187ae0cc2990c84b11c14c7e01a802f20f94bee1e992faa63b0cdc942430580564a3c1828342a637025c22752fd87a6207497e930711a24c664c288a490e325044bd8870a62f05540b65315a54e240a989c7a50f4618d2988d12722d6092c803423f841608fa987c09708a14a161059284a61b0f6c1fd530b837a0402984c1770ad54c1e361821d05794ace2f580e725654c1604b8452a6071eac26f8586a60317740f692fb0bee4bfe46c8945928e251297ec3d706964bee0f683eea5f30f743d892f78d96202a97ac5e50b921802979c5e707ba1ecc40541b384020fea0d8c1b1038a06ca978c51f024a051210bc63d042d4bbe32b805b08594bb60fb816ca5d7027431386250c420a8c974c18300554b9e12592e5842a4b8e03a92e1910a212e4ba884a8f27043c043478f8f261fbc3c752df9076237a96ec25f04294b6e27b81428433080c01c8218a5b3063c0a252d78406086296ac1f902d121a60f781689087238c421886902894b4e3b5815f068523d647a897311bd4b460cb80b2883b009c009841ca59f18fc01f851f082d4b3637b86f110154b2e285812702894b263208218a58f1dac0af8546a58b0514961c88925832564434487b838624ac4bd887aa57f1dec3c0880aa57b011c20e52bb8da20b3295cc5e50c09211e20486ad0142114241fc6391096213441f884712d2255439686110cf14ade3d88396a53f03bc94f802d25692546457897312cd223e4a8888ea56b1014326841ca5671b6c24a52b187c20b2a957c5eb0db61262956c06b00554aae0a9835d02c9225e2f584949093212444b52a9912a23c649e88f0a54f26144ad48e992e623d241dc83b11d1001600280010caa08a2952c8e912a325cc4a8490192c2240244dc973113523de47588f6a54705540f0491990862462950c6530855254e41f8952916b210c45a48eb907e23aa458c7710cf12246448897511614a7e01a803322414a764ba8890a5371014324841c858f0f841635299880a107294bc89112ea227294ac973111d227e4b7889ea527250c42ec96110b94a460ac815d00554a3e0ad815700554a360a8814f00550fe61ed83f8a5171e9c0c08586a513032c16b8102a50f191437f528580da0902941c8c5130a25da1f6c3d307d948863fa87f1052e0b2a909d2132432117c910521388c211a4909528182fa060422942158406085293ed27d24f249fe64f84af15a949f6650927b99a212ac57052798952127c656527780ca01a40f05275808e1082816c3fd0a2a10427dacfb524ea00bc019902ca4eb3ed47de80391f653ed60188037007a3ed2939c1ed07d5) (ReplayFast.packedGroup 6 0x17daa30c2950fda1fc41cd81d12841517ea1087f9073551763cd8388a8b720c430152a38bd24a8aa2cc81528a9515e41986fea8ab0fb4a29c7bf28a325ac469544f845a0d140eb92baa89b020c0b5544b906a50e2a24c4d926a5011e023841aa83f207ca0f5447837a5092a22c88d11cd510e98c8858a88316f4300543f8f4210fc2b5543d81aa11f2a1dc7b30b1550e60fc943786e64c32a1ac2ab022d50ce35b8634a86302f405b802aa85f162c2c484d90bb14e7e3cd85ad10264e7aa16c085285707dc08a542982a60d0aa13c2d7019650961f693f10201508e36182d9283d508614a92b0a83f4fd4a0ec9650dd5506e494886ea8331efc43bc8771301505e12580faa82b036c9b354138392075c0b3541182a60d12a07c061047d50369cf85f6a6174c2c0d0540b8cbe08faa04c64d0831501e0fa85cb0c0550160fa92b8a8071b3c06e86ff250e4f2c24b5401830216229ffc4d90b054ff63348438a7f71e642b553f9919e25fa9fbc7d50a651f7e0f781aa8ddf1ffc2a446e98dde1f7c37453f583ca4fce40f83eca7e3217c46c53ef81b64ac29f6c5cb27ad4fae41083eca7d3065c86153e781b64f429f2c82107da4bfe97f85f6a7c7054c0b453e192be1bb29efd1e508ca417a9eec1a110e217da4b2c8db12c94f6e0ff8600a7b307fc95c53d783ea180202fc05f010d4f562fb8945928a258a9e9c0db052a4f4636892b0a79f1b6c95853cd8d920af29e5c65d0d2547fe87591fea793192420c53c78206218437653c590ba21ca9e1c91911c54eee22f914aa74b075c0b6539f8f7e25ac4a05393a6664a4c081538b84b244b21fdc3db07f54dfe0f9930c80bf017402f81e0a6d707e49865361838625329acc1010dd621864308964a6971b3c24b53358c7e4ed2996c79912f14c9e0668102a64b1b3c37f5309a24218fc89749498da20b22465c8cb12910c161ef830482df192c0b742cb84160b2a983c20b27754c061f09360a5fb082c9bf52f784124cb2973c03325cd4bc6105938aa5bb43ac9c952a785c24a9a964c031264d4a8616f92fca5130b54983527387a64c02816c5e5274926362f3939e931700d49ac47a58f4a4bda4c4c3d926d5261e1709324930b0f4c99a497b84064d2a457c69d115d25e62ef9308836720c40d9497587fe4a824b9c03d259125be32092d6842f080c10b4961807e4bc23c9c0430f25251e31e92dc85e708241794211840608421f7c3d307dd0aee1ec82ba851b081c1464291840e0a42149c20705250a3e103828e888f1004223493d83d24a222fbc5dd0bed109e1ff8426885b0ffc216433387ae0cca115c2050455089e1028226845308141144225840a089215ec3d9057911162008444866b0f5c19a432f87ae0cba1c2c3d507090afe1ec82be8427080c109428b840e0a2a17bc20905ed24be1e9927287d70f4c1f543e987a60fa2209c3fd0825237601f902c881f0ff4207441787fa105a269c40309a510a61ff842888570ffc215442f87fe10ba267c403099d135e20184d689a3100c268456b8bbe15aa23dc5e308f5159e2ef856690f3237443c48db91ba236a465c8dd119522fe46e88be91572374455486191ba21820e1c947038521d64a388749213251c48448cf928e24ba42fc94710bd2236467888c90af233c42b484f919e213a45cc8cf1171003e49e800e927324f449c4925927a249242ac93d10a9246e49e891a92bf25844af490792c2241a453c961114d25ae4bd8978925725ec49548ff92f623fa463c97b118d252e4c2894a908b26144224929930a24a2481c985120523164c288c492b325644b5493792b224da491c959124523364ac88cc91872564461493592de24d2486c96f121923e64b788f8915b25bc456485392de214a490c975124123064ba88c0910325cc440483992e620e2489c97312251fae4c487ea930726343f5494f930e1faa4a6c98b0fd5252e4c187ea8c2b253430a48819296185243fc94f0c29070e43f81c290fb21f40e148799102070a422c8790385003e422800e90832104007483d907a003a41cc839001d0e0e1ea8382870f0f541c3438987aa0e222b6c5df0ad915a62ef856888ff178c23f447d8bc611f2221c4010885135620184d4a7330f749cc441f880a107a1fbc3db07ed0fee10083faa70717949c1537d84164df293ac40524e94d4e2f49352a70f08349c3537587ba4dd29d5c36926d94c76334931ca66707ac99952fb90424bea9a7c69d269d4c6e204931aa6471c84991530588124c12967c3fd259d4bd60fa92f4a61f102498752ef87fe4bba95ec40525794c0e2f39302a5770f8495d52b787ba4ada945c5c525150b261f082c8859f0f8416744998bd612622c1c5e70b05106e202841a884310142104419880a106222ac40908a9113e204844e889b102422644938bd6124a248c5eb0921125e2f5849686830f7c1a0434587be0d121a3c3df068d13b620584ec873b0f741ce439787ba0e5a1cac3dd072909061058240847b082c11e42438416090a27ac40b09e913be20584ee8477082c11d4439880e10e22a5c5e90a9515262f485488a8f17a42a3433f87be0cfa1a1c3df0685488606f9220860f083c18342a3841a0a8a21dc407087510de20384368867101c2194435880e10d2228c40908a1114e204845289e7102c27945438bd2150a2a2c5e90a89)) (q (ReplayFast.packedGroup 6 0x11442388974abe756dc1ef83e10ca2194c12180611ae557c696b95ef9116239420955e580a65792ae2c0532b8957b61ee83e12bd71ab405082a2abd3014ca9f55c38c9a570aaf3d4770ced5796019953eab8b571444555e38cf2255c44695caabc321ac0a255df8d3a1112aeec2e305b62fd2aedc015084157665648ab305b22ba2aebc62108a157562b08b58aba7004494c55d18c460c1aae1d5c3253156fe31c95beab9f10b430884d2ab9b246447754798c7a51e410b55cb8066085aae4c5e301aa070aae3d2c1028557164268076ab870114ade55c18c7a0494abe55bf8e0e5682adec1d90396059aaddc00f11152c2e5858cad09422b7aadcc307062d56de1ef83e12b6b19a403682429bc31a8c9824d5d9aba3782ad9c01b018556c60208643082e239c44692d6ab5f010432195aaab5b120442355aba9424b5a747c7d30ea139ce32984269abb35747398e8eab5315bc9824e7b80c610e2739cd5d09ee145473d8e2b8c9e10626aece731c5600f49a38d5cab4f21ac0a14e718e020bda6aece2b007a4b5c31b86431cf655bc6ae8e2b1ce25552ad2c64f2add568e9a392d69d1f145c74755a18ee2145c396559f8a3e1052742c64f1d091ca644489590e515676ab78166ab371c543a84e858a4e49d2739c127024a3a14acb8e72ab3300f40a1559787ba0f7cacac1370e420c1aac9c6a30d795646324956eab1f22ac4c1558d8976046aac5c143275a1cb2ac4c08b0165561e1bd82f6ab0b214c4435583807a56060a192c3042d55fe01e957d82864b0c10a557b8fea200c3c855798ca64d8aabbc65d087155d6387812d09a555ce96b872d2ae32564444556f808a4a62ab6c64f083d55ae383872c9ce3097473855698c92107aab3c37102d155961ef83e12ac7018411d54e58d865392a4ec4b729394d2e25d934a87ab0f543cd894aaac3207c0f482e32849557e020840f288a0852aadc623086e556aaaec20d04160b22aadc4e90a9551fe38f947eaab31e6c3df5557860604e438a8316a99300ac9d494c8aaab00f410855538156078c0d055518c9e4af2aa7d2b1059a0a641188634aa9b1fc495c554b83fe12f4a4e55498392225aaa3c6a50d7955160e7858aa9070354a41554382aa059aaa0c1f907e554fe03b953da5c20852a9dc051006a01dc9908410a55b0784a8492acaa73062c3d98586aa6f208c3a0878caa6b20b43c6553381ae036401555318b9220b49eb552f82fa05eca96c08100fa00aa9f8d3f107dd54ae0ba95298f360e1aa93c3bb26d15496416952389864ae21fcc3c307f1528e0f584a529450cce3ac814d066554862d681a0aa3f16d4a0c551d8e4a0c62a86c1fd2a19546e130912caa3316b4a0c55178c861052a8ac36b105e4c32807d00f2a2a44e412e91ceaa2b09ac132911ca01f3ffc807825f1fb5544e1de9492a8330e94a0c5511a5221522a87c4a3169d53c60f394f0aa1b0ef41f9550b8f325032a84c13502620782a83c4e10ba92db62d485ab0b222db2a82c4d90a852d9e2d485ab0b462d9aa81c3bd07f154061b387f1261953fe1e09336a9fb05fc1da81a8a9f707d42e485fea9f320543cc859d28a953de1ee817f03c153d63f687ad0f624a1c31a54f38db6039c24b53eb8712347e46388d29a0707b49f54b0b893a12ac56b4b07960e34f493c8cfe960f2c1c681849d1a3d2c1e2548ca295d753cc5838b0b09522baaa79d4f3095612bc68154f39a7a12b467f533d83d24cf440f931911a20fbaa78c1750f4216541c494cb0341256e0f18811015651aa34bc94b12b51a5634a86170d2d4c2e0f1885f10ea4c2aa77d2930201527e40e81eb293d22f60a68759038622f4198487d90fa0402a76c4d90a8d536636d94d8a9d70b1c0eb8346a9d320d430054e78f321efaa72c2db0dd5538e0ab833ea9c3241c4a154df82be152245fc331117e260aa06c813281953769d482cca9b7102c2048584a9b3039c166490b82d6020c946816890f321e448554d7829a1d649b054d5830a0782a69c071020553463f687f10b12533e0e88896a99b21dc0d054cb90ea2322a0cc1750f3650640d054c9852e4ac2a63c22d05920b1c3ff94c583ae0d12a61c4d9258d52661d89498a9830a549e7c0e7279d52fe42b88e6a97b086c3368282a8b707d4a2d548187ba5202a5dc1d1023552e6022841aa96f199421c54b5830216fc0d753e583da4f92a59c0d7023152c60ff8827257152be8148fe5049a3fdaa56c5f725265192a55c92b128152a6467856aa94f0fb4a52c1a110ea2362a51c0cd02015286a228414a93f1b040669358a80f209ca03549d90624ae2a4dc6cf28ad5266a30829507f207140e4945ea92f07c4040802b292b05ec0d4549390664cc29f6c82727d951760ba945ca5131b0c94488a50dd552460bd817d0055523e0aa8548a8bb0e94a2e533783fa4cda43ec85d10f92416495890492b7256c375548d83de4d440d4548b902a0e8ca125489a0be416422e905aa90f1d8c4055485887e520e364847aa9031eb41cc947f8e36202aa3ec1f328f720cc1fc42bb8d920aeaa3cc67928ef254c4425475a5021262a39c03b016551c6a38846908c24782a38d1e508be47baa37c7b1073551b644192d6a8d7032c3619358a8d30a54a1081d126d1519e1d3881507d94e7e0f19463074a4e7aa32c0cb05ae0402a31c5ad1026) (q (ReplayFast.packedGroup 6 0x25ec04b84091d6a565c10787fd07ba074c1ef83e107b63d1418686470e2e0c2c78883071df23784351801507ca161c31a80c316ee1f4c34185c30ea1581e15883e505c957de12382491d5d0b9e15882e6abe70f741f095f6ab3f1dcc3964d85abe6565c6c28e1509f60104458824d2943528410b4d85abe60104458824d042e222c472959f1b0957f6afe8dc4ac07581c1834d85808222c41268217111621acb018d850a2a581e08f8142ac07222c43595fd824e14240a155f3916209341098db31106221c442889b252a22b44a995f31ada010c4588655049a56dc74c95fd0cea3ad44588655049a0ac411482e905ce089c02580eb069a021c1b68ef8abfb56dc74c88b10caa093410286df1d6a1b8c1588f2d045222bc087805b1e4e3c8424084c2abe7220c94a8db3116219541268051045256dcaf7ce992bc70ac475a55b787ba0f8435295f6aaf71b8c33b4d4f9a9e00d40178db29a9f35b401d8d4ea643194c33b4af38dfe046437180f715e523de47b8444a5c34b84aaa4fa38e2a4dca7adc127028535761ee83e118912c96af782149163357459288b09c0b18a41514d8b824e36161ee83df2b2e0c1c38b8f9c9ae704940938e392b2e396a6b5c08b011a3a64af68f26964b0f7c1f0936f04ea09dc5924d67806a1054990807498930ab435282a2983f1f64ac94b2583b2072c0b6498b8df21a32458d5c3116225d64ba863d0c7639124bacf3f0c86399a458d5c31aba56dc60f88b11e7e3d6c02089752c02362c029953f1b16097476a49759e1625d412282612aca362a4bac0412b6e3d6c10a888b109a25d4b018d8a92eb010410a888b11ca0f7c1f080610486185c311957b082a13dc289850d1f5a3a3c7d148b19aba570c60f87f5100622c43b789750f16192c3a18b2518922c941ef83e100820854afe888512a6359c038898b0ca20a1411e4d67ab6e0f7c1f095f31ae619d403086df0486358631086bc964b091413182652aca35a24bacd5d2b8625d43b783dd07be0f84b00836f047608f4afc801b0c4219441518b25131609946c78d671ac21d241878d551ad614541bd8c58931701044c54b2587c235741ef836f047a185cb0095c31e8a35b43a18265189125d63b787f507be200c1f087250f1658041b7823d0ca225d46b682652bc525d6020897513170854442895326c522c66ae95c3183e2c9445883fd008225d410a888b109a23946c2898b0a3e580c6ae95b71c09361660f804112ea085444289530e4a0f7c1f095f31b0a0184b0082430c2e188418d86770dbe3d861e586bc9b0b56dc6b987712bf925d602083fd04060f741ef83e1048a099411d823d2aca57e4af9801b0c42359c15187071ac24b5c441883b11021a744ba48b1ab8635746c28213110a254c6ae95b72b863c8432988b0964b3574ae18c1f164a13dc7b09289808256aa7b0d5c31aba3d14325874d1892361612282652aca35b2624cd5d2b6e570c790865304060f7c1f082131106222c442889b107621344a986790cee1b7c40b86bd0c421a8c35282431e4e3a640258061115e10ac6b686c308e600cc4528074964b3574ae18c1f18922c94675c957111a084a624c3df07c20914132823d2aca57e46c786170c4635b46b387511aaa1f4c0928d850a364e42592cd5d2b86307cadb8c491e42194c33c867719d635b40198b2499d73574ae1960119d52c966ae95c3183e084c445884d110620ec40b95b71e42194c02980750856129c36088a51e8a1b7c7aa87d31e721f5478881cb03a60f846ff81ad033214445924f558c961d447a7c6290d7933ae3bc8ef898933574ae18c1f2b6e010410a888b11ca10546248f611c0a192c284851b1e9e3d5438a8e8e98933574ae18c1f0082085444588e5082a14546ae95c3183e57f4020821511162134b018d552c021de46fa48a585b653944528988983f391473396072c16307c41d88df2c2d307e72296071cce582cb0c95b71c96194c1f083db1bb600fcb0988e710da213c60f8e610a363124122867719d639acb0e8e3d2c02356c719805300ea0b8c16d8bf699d71b7c7308ddb07ba0f7c1f0864b19d6090c31086230d7a1f5472081992c1e0512675c2452b6e392c03096031ab5307e72296071cce582cb0c95b71c96194c1ef83e1183e39ac32587d30ea2188c314823d0d7a091436f8676983f376c72296071cce582cb0c95b71c96194c28f961d1c7a58046ad805308561dc460f4c4987be0f8411e86232c21307e32983d107be0f841ed95790ce6322c6758c49183e0b4440f849f01aa4a22b0ec3df07b61dccabc8c8b2c370d2c624561992aa2394b0bd6131bb55856351930eac2700fc20a85090a3e146c72d8e6b1cc21c54b06c64b1d1d582eadb8e4b07be0f8427b960d048a582c6ad80612c02090c71e86170c42584c4aa88e5082a00fc6ed56138ca655e433b87730dbe39ac3a686bcac230f741ef93912c1f047c09283071c71583627b95f91c724ec46ed560b80a613dc1fe898b11ce213c01a8076ac13238c38389590e59581e3fa880306e21e42b02c51f276157f602095fd0429580e0298076ac0309ccab255ffa8ee19d2afec88512a655e2afdd4a1042957e61ee83df07c208ec11e801d2ba157a613295e8abef025415155f5811602c26bbd5e7042525d6adb83df07c208ec11e95650096006c3108d731aee) (ReplayFast.packedGroup 6 0x37bc28a84148517010432192d71106047444d8beb0a2a35a41bd88bd051a0a2c309800b05ed22f645e88b097d7190c0208beb1b0b4b5c6b9c125268d350609286430082568a5f5c8b107ba0f84adb8de506f62fac45ec2b11bd122de0258e451b36363c45e8ddb1c8238f471c81cb03a6049401f83191a82063c0d68371027a218c08e87d3116e148cadb8e5b1c5e1c3cac348b985ee22e443f48b7807e0494adb864b1c5e1d441bd87010e2a0bdc72d88b70a1257826a0c5151a81359e40d83ee9a83390445883dd07c256dc717837b1a821c3c72d8e3305622fac58f8523033239826a0ce41024a56dc717837b007e0bdc45b88b3117221ac44f8d41028a4d3c72d81991ca239842b78de09a83390448e84d51a82157c3e98de11cc215847284d4191620f741f083db2b6e38bc719837b05622fc458f83a717c922f61558d9a888318643148750825707a4a454073844e184417a404b80e6012c735830b1acd012e0398d9b009656dc717404b80e6565c72d87050256366c72285070096376c1ee83df060e047c00e803f088237843fec55f09aa185648e860d90da050a220ce5b0a0e1c14220872d0ede0ff445882051ca21a7430688e30c2a4b3c328865508ae399c4c58e568c1b00fcae344418a0e1c141fe88b1040a259c4ac889b1226134c26a85350abe18349828e51088222ba306c8b1040a1a6431086150872195c725404bab2e396c28387050c5257cc71787fd00961cbc4b3891309aa157c9828e51011e1a74306404bab2e396c28386292be638bc181862f11620f741f08e3305560ac472087b91cc2012c0478e511bc222f41d183a717d6170c58f48bd87ba0f841ed8be517ee0e942e18b20809722c415883fd041e08141ee83e107b622f45f283a5164202e40608ddb005600fc0a2804b1072218a45ec8b105620e8c1d3828b1146376c435803f02891ff66b98dda8c1b226caf98e2f11620a3c220c2b11c65089694a8228825701cc095863f1c8904ae039959707ba0f7c7228e6b0e2e0c1c08f8e5b1bb6142401f863b0c161834458820507ba0f7c38b8307003a399c6cd95b71c5e050c431891309a6135429a855f1bc23944047883900b655dc7254073ab2e22c403986430c823ccc7a2830b1df237fc124803d1b165554445886b01df13fc0a14073ab2e22c46c287fd008201cc0778dc51b2a049c284812b1bae0c2c7828dac82571ff46c2807301de3654acb8dc50082583c45882471b4d03beacb88b101de04ac7cb82250882091c76a44418082583a112d5971f2e1424093804111623eb41858f051e1504ae458812b0ede22f42208247044a0c2c76c44418a2a110245ec0412b2e0f741ef851f117a0854445888910d625643968701060e047c96c82e6917b01044588205048e582c4b9412bab2e04ac27b85090a36147c7ce8f910c8e1c5c747412b8256350445e4d7f87920c6a6a0c72505560c6a45ec225088301046c5957c85cf005401180c2844b57dc458412b808204ac6c595a282570104acb83dd07be04ac3808705060e005408f801d044a0914abe4225808222c40a192c1010e22246bf824b042904ae0209597116204ac1848225048e25ec765422587ba0f6c10a960f1116222478c886b12b2051c39783a5074e2e42095c041048a57ea077c04107fa565c458820507ba0f7c70f8e151b1e37d41858e250a0e1c140778307002a047c00e812b048a09e410a8d551106222c02889131072239426a84170abe11046f08e0a825707640e5808702cd03beacb8e151b1e37d41858e250e0a141c17688b107c20f6c31495f31bca03bc2978de9048e0ac45bf8bf7156a1a2c1718c1c81df37a431495f31bca186c3118df51a820104458820507a2091c15882151106221c44d9295122622b44578e0b260a1a34349855f0dbe09e426a84cf05ce0ba46aa8009025607a407788bd0449363e1a48d6783b2072c0b440738ffa359c0398d951b1e0aac1a4831a9b1f22c412480eb00820c3410a8df9110e22b46f496071ad356dc6f240739162359c12480eb0ffa01046c2821511162224435884d12b201cc6b48d8f0a2a362c45880411e0b0924abe4d8b823e362a6c7d5970a3e363c7ad8d7e9b1f147cacb8f050e021cb43b78d8f1eb63e5a782c51f07ba0f7cb014d8f821e147c1ee88070fea0f7c04281430d2a047c94383070c461a4a6b4c8b10082092410a888b10d6565cafe4d678ffa3614b0980eb0082565cb0b96191ad2359c28f95fa9acf0c2c075959711623e746b38d8e9ad322c47828d691acf14246b35619ac2e0104acb96191e0a1424afd56198082565c18596191f2e583c7d6561984f214bcb0c560fac1e0852b0cc515175d585eacb8e1f1c2a37d41858e250a0e585c6aa82790a5e2ebab0bd5971c2a0c2c712850701d622c46b3c0511acd262e322898aac2722c41238de91162091cb098ed906163abab09c8b1048e0104acb92d72c17583c76547fd9b0a565c4588f3f1b663ccc6ff803d0ffa582cb0782152c23091c75a560f8a16049c9a3560b81d600f44588f4506160c3477c8f110492085444388ad1d6a581cadb8e9880e7014403947fd807a565c799812711620f741ef8eb5048e0854445886b0ffa3a6404a95f30c520c1c00a80c3031e13fc0a247fd91623ad4123803d2b2e3ccc10a88831136081415888af1e4e)))) (q (q (ReplayFast.packedGroup 6 0x17ac6998afb15ce12745774d338bd217ac69984a50956337a699c5e50bd217ac68884a119e133ce67985e50bd217ac6998d1119e2127c7384d3399e617a42f58e5b0bca17ac7384cf38bca17a42f58d331a2633cc24e8e71897e3e2a735c81f0d8207a42538e619cae0fba4a2c81d095e4ccc4a286ec9cb7128c6544e57a7c2235a728c02f01e2392ea9e807a9c83004430b92989c730ac41144e2f8fa6173a70ac7150c65382e0d485d09bf3102c9914dbb9b764e9c6d04def8bce17ac6e2c6a3089936362f285e70fb2173a6c2c0630869356640987c29aab16d425680ab03c620441d382e3288e529a6a9c7b303160e6a48dc607082922fe40a879928a922d6a389488914740bc85d845f217107e60fc837526191ff6105827c8f2f01b49fe470d876e4dd230ad50f16891096292841e832720ac3c8414b86c20d12094c63b01a31de412b8678801b04a40689409001a01147de81270e0a13dc016801302963f8c3fe84528297064c4b680451f7a049c38284f7005a10947ee8d9b10c6244c269814b0a6e3f8432e8fe909ab18e4ad04425808a228c7de81270e0a13dc01682a71fae081c4578fd905623f5430a80451f7a049c27b84d3029614dc3348fe0832701147de81270e0a13dc326802d002221ac48d8d9b259613542698fdd031e065c2af85351fce1f6435e85d5029614dc41886cd1fc210d432e84b70dfd04a6016812901a2502427b819304064d22201c05b0451064e09480d10c821c14a0484f7008a00b400892d711062224489895909a61cb429a85370ee23f24abb8fd082530344320802d025251b20c8c6910d261b3c3c34129801a0344a048045024e04b47e18d591aaa04a4004864104061c1427b864d005a005c202840325ae22244ac872f0e5a1edc35e87711fa21bc437b947f0c6a1944440864109ee22244ac872f0e5a1dd440787970ca24a546a98d570ee23f4432f8fbf1f82091c114822b0d8a1d5c45f400d81a21c14a0484f70c9a0114016801108061a6431086a30322003400581271f7a35546ac8fcb0c8225bc441888911d222044ac872f0e5a1edc3b787710eea3f447e2869304ea3efc32b8fc9086e11c4222845b1bea3f320c8d40901a21a8c38284f7008a00b400881911f7a3f2c1018641011a51b431086990806244c440883909a614d42128dc483230344a04897b0c421c1427b802d0c2a052e27b80450022134c29a853708723f82068c045116a40947f582031fa6049c6c68d91281213dc326802d002e004c20284030d46114c2af8df91136244c26a84d10c26182c3808d730c6a40641538ffd01164d6c147883901a237bc0a5902b1b0a222c4358145032606440e188c90e1937e6a0480451fa6049c016886325b522d60228fd3024e3faca0484f7005a00446fc902b116a218c0a148b5811a080c0938403122620e46f78e0b0c1622d2705c1272b4537e609393471b091c36386870f070d37d637c86bd0c421a8434f8787131522d626985350a6e22d26f7c65f0cba3fec02d901e9bcb197421b4dd7828a13546e5c91310c5371621c8fc89b5700242164d8b899616346c54da38ee215526cdc195259536563d385829b17160c2b0846119c9361631e92d69ae7065496292d69ad31a8c2284d3f8d5a114a625d477042930de2e781810bb130be13295ca97ff22244ac95a097d7194c5efc05308552cc619b8240916b10e480f48b382aa1512450c6190c2e120421b889f80361142148c03d06f6049414888a1113622d444182f70c164b5a449c22905d222b44494891848e0852146c0412a2d022645b8089051a010432184f72b550eae0b3827902d10a3604484f7116e012c4588ee11b6637fc1d5831f1df20a34448803d0096361477048918c820c3c7a2428d9dc222c46ff83ab024a00f4788889125ae182430595b71d320decaaa82f7043a22cc44f828c91233b846ff8125007a13dc9a343ab91625844092803d044e3d141d58f110422049427b88831116047443582f5028a1c3c0cc8f330a463ce21d5c03d024a22c45988072811302241d588bc844f1904383821505ea0474441407380e6220c10a860b0c0e0bd4448822680e74a5408e807296630a94af748bd855636ca1d5c089116e0aac6ca804b1b560eac1538da28757049469f864300820ff428a88bd1b5a0c3c1d58dd6917b22c410283dd07a20f7c1f083db063e09246178bdf186608541bf82b1056e0a241e483cb1116003c5988c4b00ae0794a33884511a121fe0f294a68757010445882051ae625ca110c12d04410bc6321828b80824b5a110c70f09a9022645b804b01123c446fc80410c863b7c092828b0442222a145c8b1042a091c75842218a2a569a044c8b7009622c41458db31b5636540208643024a4b5c441888b11122214446811d10d623344a983110632022417b86110e0208843b787851ba209349b142218c9658343a88dcb0f6e06641d54089824a022428a814481130dec6d1812507fa0f7c1f083db03320e941d08dcb0fa630dc5ff82f1116208141ee83e10442087c43f88390d320224151428b916e012c1458dff1dc20c4418c88bd2b6e192c74c837b1d6a049445883dd07c2091c158955516ea220c1b7811d1ce21d4245ecdff11620f740e581d307c256dc3e98e991e7206b41bd81992bc62c7a145c0410c864b5c44588e50516) (ReplayFast.packedGroup 6 0x89c70c8edf1aea3e5c6f9803d04c618f410a888b1d0321ac077c12701dd089e2818e8100c220140ef81db10020bb4113834304864ac41538310844f140c7408ded1c9e3e9c092831d1d0218f401e8ebd04be08541138883111637f408e886b1f361c3c6ba92db1c293e9e33685f29c3317a42f58e189f3b37f470a8d749f370c7419b8ee7024a0bd273bc6530caa39dc32881db039a059c1b6835d0a024df47404f978a023a04139806116613bfe3b886070c223bfa7c5c04129413bfe02093b49cef076c0e681689c333b9c9d38e749aeb17a42f58e89274e3d4a6afc5e90bd635d49d38d5e9be717a42f58eff274e39da6ddc5e90bd636ea6f6c27326f9379e02095fa9b5720ec6d54d8d80a254fa2f9c21901a636646ef85f30c7a554470180411b1a239c44689471bd936362f38de11c1e104c20a845d09ee183470e45f3843236640698f8b1c06377c0208e291be6179c6f08e0f0c7a17a42f98413082a117427b85071c3a38646c6840b26460c622f9c5e71bc2383c200863d040617cc46f88810d3a0aa46f34f8b843218cc6cc4f7b8c7a097cabd4df38bd2179c38287071c3237e46f94f5f8a4638527a1c05125cd08666f782189e731dc433a4f198072251a782c4bf1e6138be25f8f6a9c1311cc6944de39c5e23822e9c18f0f6e174a6eac65500a209641144ce18c76104a579ce2d274e393a43cc45f082519cea5f84128433086470788790ce6384c2398e13014a034c40281df0fe607342f58af31bd919ce0528f3919c2380c069845f011a17a433987711c52148c70c8537193519ce701803b01a618ec20988e112a6239c42b85f30bca17ac33986df098a03ac0584ce19bc63382699c5e50bce149c6998dd49bc717942f5896099c3384c22d84730bca17a42f58cdf19c214dc70c854d0a42337267fc5e90bd6574c21a4cfb83b607340b348799c1215960ed81cd0a02059a10cc0a5039a075410c8e1d1c1e06ac2b245f38bd217ac32a86531bc64e9c704456588c238a406987f30bca20043c487710aca2d742ca8cfe8be32d442ca8cd28acb179c67d456390f211ea23cc25f1d7111de2f285e90bb6179c2f58cb119a63334663847908ee17cc2f885650ac614ec29c93609ce3093410b4dfd8bd217ac74993a71ec92d8e74593a71eb1086610c8b629b17385427d8f948b3717942f3859b1bf92d8e70a80a5039a07542f38e1d1c1e06ac70c85611b1613e45b14d8b9c1e387470a8e190ac211843fd8d8b0bca179c6fec5a719f108660698e1d1c1e023423084f71e0a244c6ef863d00720864445885511ca02cc20b819b1c0637f4292830d1c3239c46f94f059106377c10cc63d04313bd613182169ce315841104e2f92a619ca711c5e70bd64c6a705c5e50bce1f4c2ea4dd59d0a17940e681d50bce382a699c7d70b9d34a602d865708552b9e08784c092c334cc26048538c3255ba420c9191081140e03193288a0317a42f58d8481a714046ea88530c96034c95e8f4281a7214c28184f701a63dec57381db0bd207342f38e2302ce00fc4b0840b2646148c77a8fa7024a11747c549618bd217ac7af8f9a90a73ec44338f430c7e140c27b85e90bce388c429840b26464ec477a485390ce14bc28146338c9a4af2281c5011baa17a42f385031f36102c99184ef0c66385477a8e23002a047c380861b1f62214c7d3851d08423d0c31f939090a717942f380471e32173c2e88f430f6e063c31f872f275a2582281c5011baa17942f388531f621c142818fa7008e173c2e88f430f6e063c31f85071c4600fc73881468a07214c7d880d31ef62b9c2b085031a51214e0698f7b0bce18347d3856109f232da306c5e50bce38ba280c0d31ef6179c3068f051f4e11847cb8f4310a638547cd85610a023392429cf971e8600ec0698f7b1e0a3e9c23085e90bce13dc7ce8f9b08164c8c77a8e23024a065c429813e9f3b3c147cb84cb0a553e5e57381db0bd207342f58f970a4a3e6c0b38f5f8a6e36147af4f979e0a192c0698f7b1f4e118405285e9039a07542f38421002a388c0d584ef032e57547cd4f058bca179c3e98f051e86149c2e74f059c4600dc78287d31d1e13dc2918f9b1f23049c7c5c14310a74b0447184108c1b214c3068fa69eb7117c20b4d298bca179c69387f310021e242a88d288c1b3ec42f485e71c4600dc7828f191eb63e2c20593230a423bd47a181250c1a4b3a7c5cf5b0a5e219e0ed81cd10cd3d6e0528f398bca07340ea85e70ba236340d44f198bd2179c27b851f0a163d0c7cd841b002a13ba782c0d31ef6076c0e6845f1e86219e326959c90a73ec40698f7b10a6219c7118037032e14740a3485388c202344298e23006e4b42069c0d31f3617a42f385eb089e1134011862909e9183630688e69d1f17942f385ce8d5b179c2f580a10d5a1152069cae70a6e3a3c7af40cf819e034c41c4e6b85c639aa76fc5e90bce37e2747c5e90bce17ac21984350c42006c22a4e71a75a1cba72dc343068a0bf4679c2350c690aee06a82ba99df155c63fc92111c12b9e67988050fe62b9c37f8e5b0bce17a467785e519e21fcc0e681d509361ae467b85931f4e175405f81a907f20e7c63f81ed2a15396e72d85eb0bd232a272dcdef1ef617a42f3843f198134ce0ef81cd0c9a55bc95e811495cf17942f58ae709823e2a573c5e50bd2)) (q (ReplayFast.packedGroup 6 0x553609981e0aa7f1dd492e553d8316060c279548ba9160852a95c033185e014c971552198964c82a8dc15f0689543e0208214844b08944414b2580822c92a45d48b11054a4e94980fc8807195c201550b83ca539e1d38984a99b05dca6694e6a9f307fcaa654f589364ae2a74c43701c60b1aa70cfe900da1b6c78a5485a67652121c5c38b062d537e134824f222553560348240a90b521408c54c98b76360a7f4c06d047d3f567ea82531fd1223e32a8dd5111e19daa5fc6db097d52d63f887ff0f214a5e0a992ec84534a5c11448f1912a23c497754a982c21522a53c8d511760ccaa50c4c3293f07ec95c548b9136081aa44c1d70229521606e86dca8e34dc403a530d83fa4c32a36d50909e9052e116814aa8d7018c6f2546782fe0e62a32c487097d518e06d82c68dcb250c4af86e4a8ab07140e88114a88f07c40d4543f89064c3aa13c063086d05160a2800b0165509630d8617066e2cc400e8306836b20540da5423aaba53229fed35f2a9d4f863fc94f4a76b0b6ca3553b183d25092182c62f06094eae31c959e9f1718ec7c54879807621e2728c25d1ca135ce01c8d72a69700f4ae048a58d8622929a4c4a7293d4d1e0f3952092b712b44ad5345903e508a99ec1e9284d4bf6ab292fc9e9719647a5533380720852994c03d04293d6e01d8f5aa64718ec9a241298caa04a26cdc0371b354b9e1ec95c8a5b70b8c99e52d981aa5212968c179287d4b3e0f494649ffb190c7fe423382b608ca3bbc4f70eed166e2d8859a8297054c0a552c5874a54aa945c1e528cd49ce0fa94b4a057079ca31502583f64c5a457c8272059081e10388ae83670f6c0d94973840625ca497c821125d407e06e934aa03320a49d54e8d8bce4a2a067c0cf1d193ff602084129ff707140e881189fd73fac7fd8a1f0742273a7fdc3a3074e26e27f5ca0f146a0e944de4fe7a01e096c1348fe89fc315bc2294fd78ed6537a7e8c6590cb6202a1fcc1f307f13f361dc8fcb852a354a7e4c5bf28b53f1604a8091256111f62fb94e108f93f0e01180150222069c0614fbf8302161a7dec1f50bfd3ec60f781669f4f01ac21a4f9d839e071c0d54f9b803a0564aad4f978d4e11527a5c69f0c8a18d278ac661086d3c1e03381e0846708cc1a24ebd895612bc6504e9fa01e09b6133826d2a3511fe06a86c908fd3a0e1af836f0479358e458824b048e358a73ad37924ee0902716c5eb01ba078270cc5dd0bc234d270ac6d30c6937f63fc88969b4320849394d93819a129c360847c9b070804a744d438e2e1d42699c09f0aee114a685c8230f112be60fb898d2a5a290e2f394d483f320bc0fc494d8f520be41db8399039e0cfa0dac59d0f32539ca7c897f036a52a23cec7490f1d1dde27f85170a2a3d2470a8f368e831c1c17a447788ee1c26327956f19f511de33684770be517c629b957488ef11dc31d8af3007e1054473888d0be23b7c38481271cbe085c131830b1e0d1c26579863b272117c623b8af30c764e4408f85f1024e049477745f18bd2179c23cc71509e911de7d385e90bce11e479b871509ea392408f847688f33e9c0938e4908ef00f431e8af308f255f2216c03d258a0852212cd0b1a5a129457c40cf83b6073433680cf1cfe17cc2128166819f19b42f985f10c76089c6a183ff1cee17942f485db0bd62bcc20a88df11ce238c41d891310da256449187411d1634cc23b8e890a6e134c2688a431952330c21687090f3a033c02c813f26ba1ddc0bb81e7038621144a6893f08ea17da23bc5e90bce102c9918f5f08ed34ce2f485e7024e04947448df91ce91d062f285e90bce1d046608cc30b22326a3a0c2270c762bcc2f485e70a6e3a242059323276239d22f8c0411c591586000841488ef39d4adf8e92884b011457987f30bca17a40e681d51002179c33684771d1610947418e231b4206ac0cb8b4716922d345a585510b2617c45a987410f1111de11387f30bd2200433684770f1234cc65e8cc70a4214dc74444778c9e149c2104425844e350c2f481cd03aa3a2c23b8e930c9e15842128da103563a240cb8537169111de3f988010cda1c943b8878908ed15867118e830bd2179c742864f1d16109474485370ac233024a8c1250e0e2544adf4d77840625cc99788ae9a671dc47494af395e634cc28a85171e9134ce27f8af309ee385428a8f3695e7193427b841f09ee089c2f485e715e649d469995db09dd34ce6bb8d830a1634cc6c94d779f6a357c27f8e5e9abf18f4af44bff91e2222a579c4f715e6385428885171f552bce28884ff1f29089e11385e90bd62bca113c66d0be635dc1138d5f04ca2ffc01995809aeb193c93a4bff824e04945ff8d750e4238626ddd2c32b3135de27b851709fe3e72281c63d0a2a3e2a113c5010a063c547278d771e9a089c31086170bce17ac3368dfd01d6043c6dd8ebd043200dc78c888b10aa1134ab782a71e963c9474f845f2be937f62808d771e9a37ce2f285eb0981140e2808e4f1aee3d342f285eb0a062b9c6dd4d778a02393c2808ebd0dc639dc31e825f1aed140e28182270c4619b431e821917fe00f46b984f71c2a13fc6ba4bff8bd2179c08f812709ea35d2281c2270c4a37f45ff85010a052ffe2f485e70e0a1c1c6ba93231c31140e33685f31c9e37f401e86391d7a097c5ff8214844f140c727866d0be6) (q (ReplayFast.packedGroup 6 0x3342b22c7f90ffe5912141c2830da202141b6966b0fe21ffcb15965c87df207c1f756c18c862c92b5fc4a3192d5af63a1831aad77207c37542838d720a0aabec3cd0ff21fc4abe42838fe21a7c3ff808506da0a0c36e80dd276e59acb15898aad7349e464f4a89951229f42a78a74ac47207c37352438fe21ffc3a1878aa45f207c3738e5b92ca4fca679c35b2c46396a634c35b2c46057ca8d95fd19e52dbe5b7846308b248ba5b7d24308ae48d259bcb6f07460e9c59b4b6f98d20e845b756b7826e14bab5ac29502fe0ee41cd53f98b3a4fe20cfc79b02ea067ab59c3cb052a0c049cc56a3814a0ab20cfc19f0f7d5a1e08793d8acef0c1c18c55e3879600acb51873b06060c62465d02b11965172635d4ed0ba92dc60c296769127195c4494b3996e20e8c1d38b3896e32dc41d08c6a95832b0418d46cd8fe21b340fd95e32d0d59c63e9860097f307ec3f887ff17f1590e0418284abef137c2ec46cdad0e1adc37886cf0d9a1a7c3ff836d2ce257dcb1186cb2c8659b2b38c36d2ce1585eaf796168147073c0eb80a325195ac63538483089906ee0dd8386a7bb07ac9ee56af8b7e4f5a9fcc81507464b449fc9558a7bb02ac2d593dcad5b02aca0c5283841a0ab2115c05b04552f8e941945c957b2f8c55e54018b7e5002b55c043018534ae2da859f0b6234aab54d2250ee2489ab53c69f0d795a961d9839aacab058c0b0965501855a1e3f894392d0e5a62b51c69f2d431aec31a5671850a09f40309650986b25ac3dd4be3986a0b8c5f1554daa9a00aa9dcc807100a59c49dc8242a5274a4c2fb569f84ee05b2adcc13709e530d6b4f8c3498472c2c56a4ac1876656e255ecabd18462b02b4fc2db17b5323e4d782d913392f8e16b8be298470b645554c17982e0b5c6404bf9a91e121c95c4afd8de2597255bcbf915fa2ada582cc2316092fe65fc82db05ae323a611d6a705c65a8a5fccbf905c6308a582d6a116092bf656682d915f95a66b52969f2d315a9e64982d7184d5a965708ac705b22ac2b51c2db17f55a8655c82d9159d5a7e17182db17e55a7600b802501855a6e60582d715bd1c8e17e8722ab670044ad95699981a0b5c63c569787920ab2b4ac3c9035121de3fc87ff10ed5a4e083954d28615a463e993daad1f1f649ed489380b6224a15fc2bf050e0ab2b44c64b0d7955364038805025e55329cec29b01451aa640388050d525a249ce568d83fe037425c8118ad170d0c1398346ad1302743545687810a58b2b42c6270c5a1b72b41c81b07d53256203967a98a72cfc62983a519295a063fc87f10b8259fe3a687da966b0e8c59a5665acca31b2b3ec661087559deb3b858aacf7102431280dd092559e640c881b192559de2c484e10bb101be06c806eaceb00cc972567380664b8e9718210ace301a4b2846a98d520a8ab37c1f1017e0452a44c66108650c160e39488846708cc1825511ac1e5442b1ac1c72c69593638b964cacaf595c63b566d94ae293c2a88a46acd70db41425657acae3342b34c81b103e335ab33cc7318f6153c638566599420b6460056638aa2301ab30c55119361274654565f8aa231cab2ec6452c3d58a62da85a119f118963129628aca3201c3fc88050fe25942b2dc6a708a1584e0f29612acb3037425f565785b2302ab2ac807100a594e049809103c103a6008801301d1019e0338436a953509ca545651a6f2090a141c6590cc60a0aadbc7552c414e06adb88d082fb07bc1b69381035a020c03f817b02fa00ac1078310ac9f4edc0eb92eca9770714a5d564dac0e14baae4cc772b9231b2b25c1d1073958c60e39630a5074a0caac564982920d1aa33c3c1267d0ed61da830128cd591e1a4827aac8b1cec39154eb841a082c10794eaac871ffc11992d302be3c54b03854a9fef3fdc12e910eac831964348563f803e10dab1ec36907f558ee1ae95f6ac7313943915637838e151aabec74d2af9056e1a1834102b608fab1ac1d7023558ce12390aeac63075c08c562f89b6151ab16c36d02d558ae3a1878cac5318ac36e56278b761802b12c2f90731588e105820f068158861ea879b074a25dc3de492b9256253ab0fc6590d19587601992e3185d385636b8e14ac330c041cc5617ac1e18d2b09c5b1102e1c9c1d387c328a20faa812d48f284e4092386c17f0e195846117806e82bb151c2a1815d086d583e20584070a85582e0af8347258e581e107840b0e4218d29b6c36726d9580e1ae9428abfb0bf41a155fb86e21e32afbc2fd285142b685690a5848e4292af9c20d0416518aaf7c4db26a53f9e7f38267201d57a61bb8192abc71bcc95c55e1830206aaaedc7270f795756652849d1965574e9688905920a4b6243bc58b039e152a0cfc877033d572e21f923eab931274637447d893a11f27fcc25f048e3fe2216c1270859571eae39157048e465a9ded40f2779571e12f8253221d444e135825104ba444aae0c5c5280106ce1b381b2ab6f1d5c1ea55ab8046007407455a785f24b4aad1c15f068d56861df947cab3f0da49b5559d92d63562478c8f10805561e17c8318ab0307142c3557d8b9a1f6aabdc35b04f940a6814826b04be3f92425c1cf068d20f6425883ca5ff16242c1818526e540a68ab825d205124be41092ff125d55de3299478aab7010420b547180a651c4990554f89724f62725c0331c95) (ReplayFast.packedGroup 6 0x82445c4df58c8a37d20c8c5eb0321525e03e94968d5307dc010807d041e5a4c04083cb0d52046417f9532a8cb07dcb1881688c2b519430a8cd30a9a331ab78d16f049244b2b5fd6bf2de20d3c1a88c30a9c3198ca7056f198860d2c63d54bf8de6198ca5f940eaddf121c78a45cb8de2172ab76c7d90fa60c6ab73c24d22c15ae60ff8602a76747448e791c520aa18e43b8851300764eca716d1cb239a38b423191c49c5b473c88e91611c5a4712836c46908c641b2b42c7750ef24812312c6b90c4955f6231845923c11856a3285530c29525632c86490d21519665c8cbd0aa232d27fac573031929ce53985130a2a43127f9c89911a9325664a8b169c5b0934b604c95972a0e845ce4625992a02fcb1a85c50fa655f40f887f10c4a553c06e86db0d760084ab783cb29fe1ffc141929700fa52549c6936728ca4a0ca47949709de47fc5204c958c4a1ffc14185cb1fea1aec3f8954f004207dc40381611c5a03741e58c95021e5194941948f2cda3fcc57c96e6992b1b6c14194ff252e07dc4038e2d004201f404096dd0fe2553c36b8c95160d3fce39d874d1fe63852a0acbb7176a12a45d54b078506172c7fd80b72bc6277451b8a4d14a212a4b5c462580420f2c58393ed017e12fca0a86252d0a5baea979446960f00841e58807100a1fc458381ff27b24f6c085810f0fa616f40b096e703c12c1e3ff82830b963fd401096e5291e0d7425f9197160e0a0c3fc80210fe2201497e96e9ab8e5ae2583cb072cc252bab73c2ad063202741c6813303195aceb59935eadcb018c78a52dda24e56bc8f150eba5ba43ac28a84fb21f55b8e22b91d2a37f480490191bf12a2430294bd2972dc630341688c78adc70b5416f8bf2adc31934ab756df8cc2122ca1356dd80c2324ab6dc1cf0b0d422e22e908aadb3167c2d58d268d5358c435482aca087411422b9042ad4b061cb5256d78c7e00fc28f93b3a7661cc2b6ad061049a4122b69d52723b95b46233846923c5147628e90c50a3242e228ec51d0a3647a260ec2d105be3072b5cd12723f209348b55527a23e09348b140218042549c3798116aa4f0084b5c81ff2a4d2e361a68b8cad9f079498456cd81b60452a7cc66304794f56a7c83ee93d327a416882df184d3f5640e93d50dd5277e7ea89dead7f2e6c5dc834d1715276e4ed8ba2a6134c241f756b98042201c08b9455060a12fc0fb8e2c8dcb207437285f6ad23117c5925681973636845da565d860a4bb2b1ac3cd0361577e0fb9527860a059aa7cc9652c45511698493f2a71f07b40f38b12a7175afc650530992ca5aea7fcc08f2bbd0f060fe83c107ed3f568898ff91fa92f2e5bf8ba105b22f2a8adc63f22b527b616a82df13d93fb61308feca2cf07dc0b3500b824e14249c84fd985e251147fe4e5786360cdc18c47238ff21ffc331824119261c8c9af4c938cc608fa544c24d28f129d698486410c8647a2539d1e90a2e42e24efca312016277c7ec4a3194624e2c8814a3184ca092c8b749fba016098c7ec49df84ca09347f6472f8e0a1cba4e9c8f508891b764ef82df1445008635c82830b960f2c01045cb8cb201be322869080430a0ca7f87f90fe200842e5849b0212044425f86db090e1aec05e80b70dba274c03787db0e7638544f7d29714a20b7c510406fa9fe1b6c14189d30dae1f4c03749e999260b545fd49db97ae0b645c0406f86320c6c107954d06ba4a3411e806e93a7274c4ed8a3105aa27ba4edc2df05a227ea4e9c9e913a60b644ed46dd8d761fe43f887ff0dba1f6c39d874d0e86523cb368e1514e62a242a98a548dbb53fc3e986dd0fa6059c9c7831902a2553236ec7ff1a161ffca47858d2cce05ac1a48da11972334c30ac54f1985172e010869f050653fc05280eb100e1fe440287f12976395c3a6957d2d021f6c6f0858d0d760aa4a9392bd29f2459cb1a86dd26f229d42e596b9295e597441096c50c2958d606d93b6a9f303749db4e57a976008402382a9017a02dc05f952703ee395a8b3c66129c25b3272bd63529761a7ca7f828301d6201c3fc88050fe21afc08d8e2d01b2036c6b48f15192a5a1436e802b26f253e43ed874314ea172cb5c94af2cba459c30a83a11cad29d6b2b929714ea5992a7cc7d30ba2162c09b831880431fc4b488020a52f2de45cd82d9176d459e5d58bb7093e2eb22e5d007224e47e453c91672c3900863fc87f10fb6172c2de81ff050653e425c86bb055202dcb6795f328c6008473ac35d252d008636c88070ff220143f882411cea008400e935f2d660632b67c0b7017a1894b42928d02cd5b36a3186dcad970d4463656c587425b12b2ecc5d24f23152a57d65d193d465e5dc8bb50aa22ec253cca79295d40765288a5326bd395e72b8a75168632846518c6d03ca19c49174e5798ee334c6688b4d0ce2395a53aca75203a29e4811c49d195d407653a84a914f13fd63a18d0a9fe729545268fe38aa628fa7efcbb9175e154c5da4a75a95e29d47f9824d1fc6115c7ef4ff39fea115c7f94a7994f20964132910e94f3455c125919694eb407422b902294e729e453a855114e55536107954ca66b00fc28f9334a2cf014c0289166ab731c84adc5585ab0a0842b5ccc7918da12a463b4e57ad72207c72b93f4ad93165467256c799ae0d3462056c582ea21fab61c807100a5424277565da4f2))))) (q (q (q (ReplayFast.packedGroup 6 0x12cc31b97530082578ca4a97531ffa238c49185e10bba144c2ab549588c65252af1c5072bc54f0e9e18414aea71914734549588ca115ca4a55e3882a4f0c77154958c3219146e98fa51ef256a47cc4ee38bbe178438284ce9c4f3b8c98e8e7c9223025c01544b38966389c2ef85e112223d1c01f846508c6115c6ec8fa91efa1a8cad48f9f024e1424268891911c610543218e6c9223389c7878f9f0c9a4af44888dd89e1f17842ee84ff1a23155cbaf8913123d2446259845b08ce3df47d4890f8d4614847f080130841213e49188ee89675d9c7a384b32dc23642259c5e30bba52542598f0f1222213c76d80f904ce01e2486c091012e225a259c90d09665d747d7490d89663ebc6888d91122222346178e6c8967389c6888d910062178c2ee890d048a09d476d8e9101f201442598075109e2442486cd111b22178c2ee890f11da2434a4ad7530965243ebb38f470c92178c2f085dd292a1b7c258890f1246578cb9586931d2219749778f62abc717842ee876f0ab55256bb186910cba3d8a688cd11121e248cbb38f470bc217742ab84f7297139ce2f185e11ce53446bb38f47008a178c2f085dd093612c425986df01d65d747d7864904f21a4434a949524860584a5f97392bc63442bb4c26326515d9e71385e10bba145467788dcaecb248c2ab57638bc61784213842925de19440298e910d2209dc6c84443811a110abb0c1970b6d5d7e2ef85e1024e1342499c44311d224cabaec5e30bba12c43718edaaeb720c42fe57598ebe4d4ababc05308515d564868886aea703e476d482990520fd2ba8c57309e613bc3b1948eae9f01f497648918c862242ba6c02f00e95d2e479888d185d5d264169382984720742fb492f83da24ba585cc231616327c2528c96ae8f0f7c3b0880aa8671ac4a1957458da24eca69fc0a11a7d5d0e0aa8af9276d5cee036973aaa9355242ff574183f617fab9fc6850cfe18d2301c8310d9e180c0e48496a4ef49dc121573d8fb21802b9dc669086d5ce63b38548a837188430c869292f31e6421f817712f2506caa954cb82ea5174a659552aae71904ab957378e3a1c6440557358ec6202c38e854aae6735a442380df25615cc6290940880cf379432e806700da4aeab97c65f04815cb6389871110155cae13a9394ae5334dc1d18c66ae4f0e6409c87b30f5a13b29e6c0d527995c96322868cad431d743ad8634a6ff1accb50436b905e0dac9bf57238d82129c375571583d25c52b90c15303f60d940b4571f83d2033440f86c1094e4f1ab8ec37106da1a52b8dc36528215c662e385fcae2f1d7c3c45715a7e2040ab89c37704f95c4617183eeae1f12dc367970d90621bfab85c44b09315bc601284529a171ccc6854ba5814a02225c1c75f0a9101ee275858a80f301ec0008078954b2a6c5c18aa505ae2e92addd5bb2de2098c12b9102ae1308ec4ef53e98d824fa2b83c66510155c167e8868cae0759ec34a4a9b95360b8c16c8a9695372ddc16d8a9aae031e5c16686db29115bfeaae802b2752018416656fd848e096c8bd56fb84160b3ab7cc017003e021ab7bc1e92889584603f961088f314cc23c852aadeb07a41f656f3879206c2ac7c5e307b21b24ac782bc82034fc408056e782a60592b61c03d042a5a96961813caaaf18bc318955700555a4e38a84ecacf709ec32f868cac7f189cb1f52038c46019a28ec51d23ca480c28f90c0ac8b0c6c1888717060d578e043805d00c6125aab0c4a72ac156ee8e796e7223955360318086a3fb47f48f385092185511e0e880bf288d4c4e355844c8377235446888bb118a06ec19848a98d0a19fc98942bb8576520c48488a888ef11dc06954bf83f6507641692b8a7d3207ca0e83e8a7671a2c971c82b0dfd051e07892e28283051c0018140a4871974348501d8406092c0288c53ab760842588c3a3162130de61b94470bb12cde0cb819b216d2c1e9f4906093d32e4c58a83a11735276e5898ba9074a2e42391cb3718a51b764f489da8d53147cad7462599aa31dc1d38b4c87834a3457c40218c4a0a0c2e592430042020435d807d03ee0f043f887ff0d724a64354810f02165bbca4794bf0c0240b43e985bd2d86407458386bb253240741e592830b96490c391935f0dba5a1452b501d8b961edc80e9297276540761e592830b961aec3db87230dba4eca391c6bb0c5e5914391954d052e0b1a36ed35f0dba4072a5fc0210d52043c03e96ef0d76020494c86b90c4a0a0c2e5924307821ffc25f94bf0db65044b5f948f0f6e4a5c9d9874d0c2953868f3906108be47c2716c74d06351aa631294650042189414185cb24860f043ff86a91c5a578c583d6dd160d38b62e592430ffe5384583d4112d7d1aa635d802101024a6435c82830796172c31283c1160e578cb3d96dd0d524a5c18987d31c59578e3ff948f016e1fc49ec80210102189414185cb248601f4af986d92cda578a583c2a90042041c141807d03ee201c203866129c210e416392a30fe24f6435c8021010201f431283c105064a5c58348798c7621e24adc2db12b559e614d96a4ac5f1d8cb1755fd902e59e29b6c82926d957be3b295fca05b07ec816543d8d9250f27cdc7631f3557063b2963a876b1eb41da551b8f4e5702a1fc7632bdd4ab63b5951a9fd319a47f446a78d4e50fa45cc4072559158e2f185628413) (ReplayFast.packedGroup 6 0x177424d896913ee12442048a4d0f4a5dda57acc9f15be12b466849f78fee14f4bb9496983ba075c2ed849b101625a420384310bba29343d2975c92d3152c2bd8490891f12540eb87ff091e152224ac047092a25a43ff89f70e2a4d4a4fbc7ff2c1e011c4fb864b1c2925a624a80470bb6126c44b849709b610c44b449f78bbe177424d949f150125a620480470c961a8cb7844b38812192c4b4449589ee011c2ed85dd093612cc44b84970812112421887a50832125426d8635270e082c1678af51d3639f457f89f705623ada57fc5fd0ade58dcb064af58fce06e42ee849b08c6293430285fd27b250142de89f11442267c4df8a5905ae4a2226dd72d0e2a2bd224ac49b092e10c444b84490812011c2ed85dd09b628dc31a849515eb1c440ec8546924f07eca4e44db88121c542b786350bfa298a259c0470c96011c24d84db0e2a1ffcb0786d30dae12cc31a47a58c96011a26dc7ff2ee2151c2458dfc89671b3c24d84b30bfa16f4b5344b38bba293224ad75d1016225c3b184490c69011e3d2849b293e126c26d87a5092a1fbc4938047104e20b425985e32ec6329a493c5bb29da071c2ff44b18c46189c2189776808f12c43d28831104e564c24d84b30962011c26d84950fe21e944168831124e552424885bb086210643468d251931249e27b8c7f092210c420c868d2e2d12563d284b10bc617844938af50fe220b441888271a2a34e467a84ad15fe564c24a4af58f4a2bbe24d949e924f1e9426d84b30bc6178424d8af5124e1c9c57785fd257216f40e48d1718fe225a577c4b3124e1c9c57a87a509b6178c2f08831104e345c67b8b0118fe1252493c49b0f4a136c2f185e1124e34142dd85fd0bfe20c40ff8d1315de12b466f49278f4a136c258849b19c616ec49385fd29a220c4ac94ce38bc232d257ac76f0f4a136c25985e109361fc42fe93d90b7a16ec6718f790d9e2bd4580c76f0e4e2c042568d3a98ff143c63f856f0a2e13f470b577d830a00aabbdc37102d55de641195fa8f4b178c2ee87a519595516272876302b91e9626d84b10966176c2ee849b2a8a102c68d84d909ca293465c8e152eee14f4218975d0c6a112444b81dd01ba202c56f87a519a212b464f47a58bb617743d2882b19aa1c9c66957779c2a124424b844903ae5ce431a577590561a2c40596f92eb955162f085dd2a8a330a6fec1cf03ae37f42c5554589b6126cbb897750ffe1fe424595450a8d5dd60aa849b2ee210c420384db096217742a387f70ec65dcc44b8449149a18d2bb9c1d1091a162a26dc5df0bba136c66457718a8a150c0eb87ff092d5dbe2ef85dd0bc234c43ff935289b7136cb8cc5df0bc23302b1bd41d0ebe58da26dc4db2e324d4aa29d45307d55c6624d87ef293d5bc6b7886349493209ca4f4927904e5c6226dc9272ed65dc420584b10bc6177c2f0849b2ee61fc4418976f198232ac52484db092a125c2188968aee7249cbb59771093618142ef85fd27b25014b8c858d2ede178c2ef81bf0fc232ac63a8ccf193a2d2c56e86cf074e02ac44b887f1a7e0b5c9e78c08924f177c24d84b32ed6249ca4f48a98d9e22a4405576f99965dbc64e4927905a209c49357718936072495c88312edb178c2ef976d1956327406e976f895a2b72bb6c5df19955dae2ef85dd19915d9eab78116ae2f144c7a054cf83a2162a2c2c5830b0a1fe4a67543b831650ea7bcc5e30bc25c5a692cf7908ae3d0257acaf5095a3492671ccf519ee1c9c67146378bc6177c31b576399621c9c659487790ee1242baec7ab0f5e18d2baac0dd092d5c5e6828d150e4e345aaf1d5cd0851368e31f95e29a3717842ee8cc296032c043938afe9a33027c2294927996e333c3938ccc907f196c3b186348c6f34643938d1a881f143c79d4047896618e4258840f0c6e249c2108047005a01146ce8d971aa209943b88517107e01dc004957e924f5c5c25984f71b46249c44684b1257a35446178d9c8c6f103c31b9717896255ba31bc40f096618dcb8b84f72eaa368c27b891f124e244c4468ee32eba14846178e62aebb30bc72e575589ee361c6d18521123e5dac6c05717a812103a944c3a728b131fe28b8e1a8c6f163423394090c6e14b24b4c6a30c6918de2ef85e10c6d103e4b484b3081e11942318c7f0c725d54b8b975d0a265d8c9448e62aec71a8cad492891cb95d762838ee3122a24846d14c7f8c7231fc01f8d96aeab18e4bae57538076110c47a8412ae2f18e4bb38e52881f12cc31c840e9c4f178c2ef808f0d3a111a4b4c4b31c8e380431c8517007a368c48f8927124220ec44689691ce65da410a95bf1e463bec122824d1c4d12c632684b0a92b20b4b8b4da38bc217746d146379936136464e44b58b7e3ef2258c4b3292a12c472386451e8218dcbaa8eb70bc61774371825f2ea612d2baace470c8a3d0431b84ad1d6e097c109888512a61dc433e44b1a92a391c32286371e82178c2ee8eb70dc6097c2589753aeaa084aa4ac4b3292a5d4cbb1576b92263b8abb1c6372ec6118c7319767808231fe2f085dd0a261dc463f8414aec718dc2075753a92a12cc31b975308ca103aba9d753096618dcbb195e3007e3772bb1c4b3292a5d4c6ce86190c6e3974ad48e532ebb115c207c5e10bba144c3b8840f18ff31fc2aa5753896618dc28992888887178c2ef8442a92b)) (q (ReplayFast.packedGroup 6 0x27444fb4b25a8d6201c0ee889709760214579c64524851ca6320872904292b9e45882b11d31214e3a1977890a30d2c10e916089df2cdc817819920ad10765aa8ced0b5a339a007ce65001e10743198f3c883b003c321841d1b12214c573885109de1be47c34ae790a61b7c20e8d890c86034c63f8e772bce30ba429c41d1b122d8c3218041001e17942f5885309de3e1c26280eb1da609749724853883a3624321885199c62c92277c5e70bd6115c27746ad8bca17ac08784c4883b003c2f285eb15ce17ac00785e7083a13be98d8f74883b3e1c1fec6430082115caf8400f801e31fc122841d09de01bc00783fd18fd13be0ef81cd0df2046220ecdf30bca17ac5858f8687fb197c76982471d15003e1fe8d890bce17ac20e8f3d001e3dd4429844c801f0ff46c4841d1e7a003c31e959101a5003e6e7808d07fa362420e8f3d0a023d641ff80390406085444586ad189a003c02d84ef09ee2bccab480d28d5b564410c44ef989a55fa20ecdcf0072190c10a888b11ca10747ad8def1ee9107627b85131b163eaa1fecdcf0072080c2f485e716c621447d5864119063dd43568ea70116338c10a88831116239420e8f3d07fa105441c84f70a0e047c2778f94883b179c2f5844d089e186420e4c8390a23eac3208dcf1906338e12e8ed2990702342008b630072080c10a8ce3110521460388dcf0072080c0ef85e5039a17ac769811501e2320c7ac83ff1bde3dd404688510162116c2608f8690a32d8c4288ce39072313470e4c8384ba2d8c01c85e90bd64e9c7458c831eea1ab475382b10afd320e12e8c831e7a190cb484c838c9e33fa5b1c5e90bd601440298b6293a7115c4e98ffc989b049c0928c4c98ff034c12f8ed2989b3bc476f8f94988f12a4611460f8c9a564a2bfc08b045315fc304860704520a3a2bfc215044a220c307889b051d089611282148af315fc2bc852a95ff0dcc96a4af5830207d42df81ac90fb032c43e47458ebe150a39ac7450e6a18d2488c3e10db2202a3dec6cb0dfd0d9e1b393408f4b511c9b34587861a4b4a25ac65d086512c657a864f0bfe17f40e2882d0b0e1c542928750837f149c7154047837e178c2ef8cab0f4a126c2588047096a188c48844b5893612c425a8af50c0a06fc02387e70bc606e43f085e1189a1c4c38a8c7f19062d843de85bb15fd1ef668b8d050e4a16cc1d394bf1a2a57043de834d188d31fe0df9544989b126c2588911008d2bd641385bd0bf924460fd89108b0f161c3f685fc92234ae42ff941d0f9a16ec3a8418983125df2388c043122112c62ee85e3037e32b2247c1551f6106fe023864b037e1fbc63f960f09363134388848f0fe217742588ce3149a18d4224889701ba2bd2671c1bf0fde31fc388848f008e512466fc82b104a1d4263fcd1b189b1c440df88271062011c24d8c4d0b7653442249688989b06fc4138831105a3d540234b0184ee1a52577c1fd07e51c462ef85dd1992011c32581bf104e126c41887f12eda564c44b448f8e22123cb8c47bd8f7a5144b414711808e1c540df87ed0fde17842ee87110b0e3efc0e78aef160231342a38d2316d216c47c984ff1c35313658081bf0fda011c38a87110b0e073c3f785e10bba151c6784b01837e126c3f680470e2a1c4457fc587038a17fa577c73d008d1c46023873d037e011c3e687e703721f842f085dd091e1c442ec88771a6e348c392882b106634d464683b52e522bfc4c088db2d060d34ae08c4c90ef186c7a74711837e011c3e6861b0c5220c435e448f837e011c38a87ef26a506fe023849b15de123c0df87150e2221dc5808dfd0a8d2c0602387150bb65dbc26d4877808e06fc38a848f0bb6126c26d848b2ee106fe023887715de06fc2ee874f197121de24d848f160221dc57785db0bba29344fb487788161024203887693ef385425897772eba18d4224889703ba27dc4054b0195de5daa4b4c4d919711616bae863508921622247caef1a3506fe24d949f037e1dbc24784f7008e177c2f085dd1a6216144b48b0116d229fc5e8c7130e2a3efa580c5e10bba34dc27b85db0b66352c7aa86cf2e5a29fe325875092d3123c2c281bf0ede13dc023960d0bb217742f085db076a3d5436783c92e5a35141ed9729191916162478047093625a43e985df0bba178469887a714fa29fc27b85db0b0a11246788b0116d216c478d8c7f2a722f4263fcf1b0bbe17742f08d310f4e13dc278857d07322f4663383a120323232580c7a70c96060474687150c6a38540d681c903965c1c24b49698faa011a2c2d2ff0e2a16121bac18b0f660e621b5c37507e906fe57785e1091e17741b58b691c32011c3a183711a6e16cc0df8969074e0fd46464969891e2bbc70c85dd0bc20dac5b480470e8634dc2d981bf09ee176478d41bf8bc2177402387431a6e1c943f381bf03721f841cf830d0f7a4dec4bf8981189a21d446d81a112d20ef46464969814a06e43f085e10bba4a2c1f580f706962bec5e880dd28590dae57785dd091e178470c8a7d14fe011c3a187470e6e0dac70a8c8d12d20f240f785df0bba17846988181035a06a46fd8e850a2a3c4a57fc7bd0b5e33c24b4c5e10bba29f453f85df1a620e7cb948d53053a5a8497944958cba39ea247c48f0bbe17746648495039253d2247c4950392126c95c849503ba176c023848f2e5a) (q (ReplayFast.packedGroup 6 0xb5c5cf52e5970e0b5c5d452d593b2265c16b89d09ac3185c6b052d18dbe2ff41718a9ea53b1dacb05443ba9b24ab4b3e843b059a1994a624f338da23cca944c2951a49466e9af86350d4a4ac266fc64b0e2a337a8c9cb6f248a48c42349074a2b709a47c551538f8a1f1c29951518f961f3c299514990461e4289dc69f0d4a4fba89cc8130b5a2f8a873d4d92cb6439a574c2df05ba2ba25fecac917fa2e72886c1c921db1fc495850e7908e0b22852c82d2809425e38a84f28e7f1ccc39f8634a0af1fbc2a35047839205a27fecffd21b2144c8734ffd8a2a145c91c4feda1de143c8764c17982e2ba27e5c6650ebe10ea644c761068d30767ba8515183a42b412f909a983b094c8524bf786d23d62565cc1d17ee0b546444ab5956a0b4c1688aca956b2fdc16e8ab49f7f17642ea8fab8ade14ba7cad5070bb13e1e5b885d49ef300ec07b95f49eeb3dd4884825322993dd612f824723193d9e7b3825f048e464a7b3d15304a6443273ec63f2c092b463148e7c9577094c8234987930e2b4455d4c81945e0b844ce4bfd85c23202559c2dd05a22aca568c2d305a22b4255dcabb05ba2ff27acc3bd2a813d3e1df93649e8b097c7c54f3f81ba035c2284f11880e082c3348f1125093cf6796910504a644e2799c8250dfd3cb612f96fc9e4f44e43b8913a9e431b443664d438c96350a78dc7ef0ffe1bfa788d5ef0c693be612d8de78c86379a778c7d32d113b86416875f0f213b4e8fd851323c53ad606d82cc9d4f037436784bb112d3a663af854692bb12a42d58fd48ad31e842b448a9904622a2373c7bb12ba1b9a746c15329a925c64b881409d171dacad14e7d85324c02068c65501a1095602882549ccb259c9d5425584aa01da6b9c5231ae5391632995e69c3b1aac2ba84529c331204b9d4dff8d0a5a826fed76511dd37ee04d8485089d37ce311861b0d19375e2ba93129bab228424092990022004caeb84369b9f1c14ab94db38c9e4a626c5c481086d362602985372bc613426b9c7150ade13ca6b6c7612e3535aeb9f81929ab70dccaa04d4f83c602ac9da4d4b82ea0e940d048818b4253322b4c1e70b2a308ca55856890730994a9547418c8a1be435e422385623752102c11d040a1c1c09288811072088c3a04d498bd2521a6a2c6230c361a4a69dc5a9281934e605293469a6b51fc1834d3190224d62641c2e3094e511223dc6bb2d6506de21f87a102f24b44641892d036e241c23d4d2587660ab21c1c1750705348e2998fe10a5d345638281272b15344e8cd91b306f6470a682c3b31f9504160938d730c16375a07fc0ff036e041267fc3cb2d4d33de4588d5b04a238ca67ac81502ee168443f4cf1819a5582671c591087e320e2fb94ab0ad520be1d093f502ea4faa3f1c7e3070d0dae417836a98ff1eb4b0c4c4d89564f725edc3c510512dde0fe951496e720cc9864b63839e06a259bc24904963ffa595cfed22c12ca63a1878e964b1d843c84a27944e28940154b2196424eec8a84b2188b611948a44ae78d46114a428c2d110a12abe34186890c692aae232845f1ecd2a6e321863d243527de31d915a92eb13ec28990968d1f191434786bc836b10fc0da468f8c42186434748bd8c4e187c34748b78c5a187c35e489d8c56187435e48098c2e10e234dc20d2df519d61e48c488ac70bec19f42298c924f2a10fd491035103d625b945a81671204a354055806e06540594005800a3ad41ee83e100aa2b9c35282a9054636cc07a8e45007222c412382111106222c43588550452087c77043d18caa19da10fc3e107ba2b9caf58f27011a10041cf88b1040a072c1ef83db1bfe4e340ca8125015e20e416b821f165908a61ee83df2b2a0c2c7998f451b3637fa07ac3dd07c23ad402a8ae70d4a0a8c0118005073e0f7cb2240559d6a391400283dd07c2015474c95eb0d4a0aa479382a31b66023401c88b1048e0e7c1ee81cb07c20f6c6ff938d032a08445908b1f074603d459582e30d722ca207ac887115a222c42a82e5074202ba02ac39f050e012e5d282ac800b3ad44588f11054e3a6457380051ada014412882ab1b66353c2bf8e44800b3ad47888005054e2b9c74c88b1055636cc722804b0072091c79382071136220c10840059e2222c410d8f3f000a09f41558db31ad63ad41538ae71d32015472240578902114202acf19061e220c4448f4511362564147861309aa37fa002cf11117a3ad44588f3f04a63c441538ae71d3201547938207113a226c94e88831c8a00144a340559ad6029475a88b11e7e094c32a8d4907ba07741e881cb07be0f841ed843d2bda3a645738b7516e62ddc72289750072251c2bf88831116221402d805700aa226c42a89531e420a3c34d80f501d60464057849b090207940ba856316f903d65bb8aa5152e2a6c35c80f50cea2e1c1a6881b27025a0a025d5ed014a391401c8d6b116207740e583e11d6a2b9c123822900b63c84a35804b09023be4796811904f203dc54b42299d3222c457382470451012eaf68ae711620f741ef880307c251ac32e8063090210e4796880900960f9478888bd01ee2aac18f8ee12b2a4d4a025c8b107be0f841ed8bdb155e0c7c07b804b1dc12026592808528d61204af680630cba10e420388b103ba20243fa81cb10060f8432286a31d6a046457380a5260a22dc9a984e5048e) (ReplayFast.packedGroup 6 0x101c20588b2978b07143004bc18302536a5d3c0e7255d2e7e0f781ac922305ec0d6450189523f5221dd28529b10e2e1c5831a80af10ec02b85010cd24e04aae891125092e5656a82dd18d927a60f795e092232ddc203963b2865140621d850100ae4e045cf891129b24e84a358063086e2e140e481d712920a545d38087008a010c33280df03a227a2553cb3b18fa232c6284a939a3e542a4f4c825106620c44a48295050e4e8437d82a721ce06a45498aa7172a27a48c94b95972a2f1458b8bc1192a44e2553cf75154e2aea5d3c66507c211fc40586b909824d0c30085710a8d2e7e3cb94d91b0924469c083e10a0220acbac9737122207245cf4911aaba101c95d93d10cd24a1414c83652e7e15a431a443b80ae10eca6c93cf0cd24a14746835d05323c44153864b1cad10ee02b850100c6361421b973b1e2a19945c282c903a2072406d891106ba10ea488c3e100be011400a8295173e188430b81550a8e2e9ca768c1d1222454c9a14c1da2a21af25d3c623052a0c1c30b8ba7183a0f2c3e58318983b1d445fac2a706312e9e31184f30c42185c48887a70ea23d8418c4b9f82aa559a5c8d2d117852e16a6c8f1505992b26405857b0ce92ace3e787c710152a4e63585d89153192c8cd45798aa633422b4c7470f1d0e4e0ba856881d3451c129910680af11f4074805717ee261a02bc39301d2018c23e8087008a010c00a80132df23fa4280938111522aec796816302c22acca3d945722f6015c0f043f9890235a202bd381183a515c4198f750a020fe41d886b1031a015c5498f670cca117c405857919312ace7f4847d00c6021c02180e9115201147ba8abb00262acc553caa72dd12ace3588b7d00ae3d9c22f8ab315912df616982dd17e52aa65598bf505a62b22553c0f708ca2b52454c39308fa51ac32e93812df21404203939b0df2191437b8f3d11524b34bba92f327c22aa21c9c0e900c611f404380452df2101c1ed88b1000a261c12982471cce376c32e8e7b0a2a2ad4a1f943281d311f407481f9154a4e044158f3d00c6021c02180132df2140420386b116fa357462482ad10161eb41c98aa696fb03a45be81cb03b2559a5bec47d01d207e455286b90d624e044158f3d2df21404405837107662aa4549865d0f212aa69a187b51cf61c74bac4aa7ae7e35ac37f816302c245ec0f040e988fa03a45c28aa705ae2fdc5d34a999066567a33ad73709e503a623e807117ee19d40748aa915312dd65cd82d716f12aa69c78819154a1ae45548a9d173e12ac2d485f7128621745cd893d16f12a8e5cf8a9e95334a1c5514a938d6e4e042038e7b28665d746a4447f8dfe19749cd40e997ee19d423e8aa52702018c0438045008600540098501084607ec4188b910cba199437f86b9096e2aa46c280e9101e18049a9858d1a4a4a8c1ee88b1000a02246ae839f08fe2a5c5498a9905622f8a23fcb75173e2df4aac80ab08be25fc586890908fd34960e98573101606341c98d248ceb11f403180870086004c0f794fd0ce94a1e5c082d717452e46a4e942696eb2e4416b8b7495534b945544ce399c606a25ebd2ff17ad45ee24480e899c705fc6244b778cca1dac73d4a01843a45ea25ec187273911f65fb929708fa140403184072702280408584bb2c7e361421b866516ee12f45cd4b7787b620cc9d7880b0f922dda25ec063140212ec21b86651b0a58fc25e810b09364e0423e808103ee4a1c2808423080e31dc6378bf3287a240c49f8ce30fea20949518c7d292240ac59d4ce3a7d61ae45bbc155010207dc40592a315f24d0c5bb92e894034e0423e81f7250e101c37f94570fea280406e8ea70232025c6f08a21078128069c092870dfe20c4a2b847d1fd22e6cae495c688fb4a1c23e93cb270212f4b86447d88fa2eac1688c0088fb501403193cb2702280494386ff097610dc3328d8502aa58fc085849b03ee140420381ed104211f416893eb25462be440581710f2a300c6718c08a7d722c412982471ccd2f561d1955888fb018c9c092870dfe12ec21b86651b0a108c9f58155175e2de45d6847d0d7253b42c885a917a94fae2d18b7908fa2eb29e5c3e3252d28061f1929703ee4f2c500963f27bb037425d8118940307dc50093cb0df6046406e8d85080e0204a9996310fde151c26e93dd27d6501660582d117694fae2a98bb905a2303a9eecbaf05a230129e5c1070fea1fbc04081f70a02018c20393cb1d4e58fc6c281552ca600aca849352a797041c3fa87ef03ee101c04b8de10782189c73d92a30afa4d4a1e0c08107814a1e50084070d2a1974a35941b270239ec34980dd1d4e12ec30f92870fea4f2cba19304a79703749ddc1f702314e9e2d681e72819280650081f9252d3cf6332875f1cf53cb679694df1e7941462b887b49f973dd47b3845f15773f2c1238aba9f97414412f903a9403018c50084bb28d63f2c1b881929ee311a422f8f7096ef4a8c4058187268514c62bd8530940328045bb929694033fa4280840710564e0437f92870cba51ac73d80dd1d4e1d7c351960b03ee5d6408c8de12b5213942bd857d0b0a4b3450089dd13e2087445853818d9e5b929b3c9e713a20b644ec531b860e0c42989c5ad29ce0e9cace88d2a61b0e6462452ff95460b6c5c052f38d3e1a84405447d81aa1b2423e4b9f973a0b5c5bd4b7d96fa)))) (q (q (ReplayFast.packedGroup 6 0x834171881f03d246ec8cf916b273b0dfc194c381064e0ca49b04ddb841608344a44a4193e2082c1068949148132061e68b9e948327c493095f3273a29049b289af094a29ba520c9f1041a082c16381c9048a5ba445e9515273a27c4aae87ff29d6083410582c7018a57cc52089af145e282c16e882106964c44038971494834e744f895f3103a290416f8c809483082cb74866d13e2083416380c52be64c44893916b00e209248e58a412e2a376a9cec9f12be6091492f9261041629b454389ad05c24d94988912722d65ba4038824d117a07e4b8f8a2c9bb7497c4f89261133a28a4516881d03d60dc46ed8a329483497c4f89261135a2694520899ca6cb497c4f89261273a4d944d6539da4be27c493084af094e29b29cdc9cb0742286a9c7c99d13360e844ca536589462692971c4f50a594a1e0f684a31fa91a6e107820d072a0e5c0e887f90d3533c667889c7137a34c60f4802699e302ac0f192870d8203346788d3114694a1e5388d55145149ae1d196f4a4c3039c36d869aa4bf27c4af9955d041653641068949058e07243f89522a4a71b0425196baa49b0834920c2ad014a220291dc7a70fb548a625491ef8b564f928c9c0bf250543ce10687e32d3a0ab2868c20b22c51f8ea7f9493116d0cc63f1833094cf062c53343b7841e08341db939893a327644e889e713ae26d41d09344a14b429427d84ff219142968688515242d423640d9714a10f00640fb908700fa54b4a1894b2a10f006408b93b701b250c283fc2df0ce229023e1c82105ba5c523e0c7c30fba1f0223dc01908f541ce32f827726f929060f684a30d822902816c0dd2b193c5637986fb2e59398666a962916992dde3cb8b77282135ae28d85092451320e321863b225931ae126934a986b25cc01e96a4983b1d743354bfd808a021a5e0cbc12afa47bc22b91e4978347b48fb845d23c52e4606180432a852d8e00c87ad0f625cfa595c51309fa497a27cc50f0a1a13e49304ae989de4e8a552c6cf25c529ee83a9245032e437a533c20f041a1ecc1ce4a5b83ca078c4ce4a5783ce16ac25580ab2525294e2d687be949f5a749414987930e2a92525c1d702d104160ca8104948f2ff45748b909483207c7304a3d8c8a1af251cc1eb144712bc9da45a38b463682494c6c3125127ce59b8b2a938b24f4a2189889183230444249c185ae4f32494c21b05792276909906e907b20f403b456787960c6a2a7c1d709311336413902c88170ecc17c831088131c942024407845a55ea202c36d1afd0fde61a8940803330741fb8019080a5d245274405948e102400c928687ef291c00c8405081615342a883f70a5629ea1fbc3f7148d009e3608c828033307400c966d148e009c1fbc54d1139009e52780198ace0fdcaa58f15183a291c01380190186063c5e08a4b147224a42038a3c87ef307452383f713e610262a78a5687ef27cc52084091382159c01380191472030c0fc8a2303ca20b4aa780a50b1a28f4529881f099a292c1fb8d6b2832296a266cc1d148e157c21f85d70e86299a204cc1d148e28e40c78bc1149629044e284078812102c266843f080e14548794a19a23a5b048e249bb83de06a44d0c1cf02d1159e4d08567149d26869b285670a6a1534b36889da4762902315c3711ecd187640f82d90dd9159e51c85671376187444e88271ad6292c21f89a12a9e28f230eca1926ca159c4dd861d0c561af43e98d6b14962904533c4070812102c266851324d528662b389bb13e7171c44e4407880a101c204840b249926eeaa589a08acf159c4dd89c5938228f49f68f15113926ee2b389bb0b8e28f452d8c6b1e2a27cc4ad8a52937702ac0c789bb0bae29043e9907e9377157c2dd8d6b1782270405581e30b1a26ea2b3c58d0ace157c2dd8d6b178227040f180ab13770fdc5208a5b074a1e6c6a5907f10ea1c944bf87c08acf4d944dd8567079227024ddc0ab137610fc52549bb880e102420590870a6e4232494d241148118be1b483108acf159c9f689c08acf296c92085670a9f153c52045678ace299c4e281fb06e22d8c9c44567a48218bc30e84050816159c53d875121d5159e83992410b1a102420585670bae0daca1d8a23074626ea2b3d073080a10242058bc103ea42945258799113a552c78a8a19099a464c2b3925306d624a42898a2312ee20543dd4a1986d6288c1d194fd143149062e489c0a477101420587490a5d41ce91d907308be49029b2cc1d148d4216182816ca0ff1014205897520fe13f4842524da4a614dc9265241880a101c20592330a6e48b26a7c4ad1a9d41de36182d90a0141ce203840b20e614dc83b523b880e1024205923b0a6e4902996c43f26594bfe1b287612a694ba61308de69a3f347c96252e583aa202a968c6432a1d0d063b0834089af17842ef84d6a55f190caaf528788161014295457f807215fa112c0330cae08928c9ca3d098210fc5e08a4aa2f74b7c20a5139904658aa115c65704553d9e79695ba9e2b101c20486cf096e12426b5c5bd1ad53c4640b8dda9d1b21744a185f69bb7033425386c105c219c49e34d95877e0da49b24a13867609021fbc4090816284ca1d8a4a878f1d4c4a541f383e60f1c1fb4d6b8812102c6ca4d4b8156352a692c295055906de2c881b6978316fc5e04c95874a5562635c6db080e10240738498983b) (q (ReplayFast.packedGroup 6 0x9747f8847d0f2645fc23991829097009c10682b1048e44621f4d2830c5e2764316820b2da628943a093c12dc64762195c0f5087a0a4431780270c5a082c19582d107d24a0c05f88b71fd63a9c8b1911f2da6092c3a0900123b24f04a3591d323aa115c2398a5c87d30cac148802705a2212c1f48a589097007c105801722c6447c125808720010cae148862f004e0f64157820f041608344f589d714c2205442592d5132e458c759919d236a032c0f4926b05720dfc46c88d103860f540a4832b0ea60d1c4ea484ba506029440a80bf13c226d40f2951e87d30e8c50840f5852218bc42583e901ea26f431789d9004e464c4ce82d30416294a07ac62f041627c407a8feb14c2464c529d283116e5be44ef86f91f9246048b491250496401207ac62f13e2009431680f503fe475c228949d116d03d631789f12506475cb0a8de12d3a22dc2df80f4925b1d4cb2443e990960a4431783e914a627c44968a8b0746286a496ca53125a16343178feb14d616442d48a6d150929ae53483a3142924b6529862f1fd608348c982ad104207b401380a514d60e8c49694ad133529ae01389b314d2032c4984a6193d60e8c4eb4a538c5e3fac10689d9146a28b44098a6b055a009c05f8a5305a626721f4c84b0c5e009c1f489d9146a26f45168a6b14c20b4c94180bf133929ae2d48a2494c318bc51a8813041a0ab4529c027014a02fc512899d019607ac498c4ab29de17da1f4c84b07d2273c5459283014a208401380bf14d226cc255933c87d318bc42589f1004e082c40a83e911b2234c42f896b1262294c94180a514d602fc53089ad019607a407d91630496447a530c58d0b2616a45308a6d83022e7a535c9cb0b52270a529ca6b13c927c601382af05a24b5494180bf13690fa6107820b07d2340c1a489f113c924c640a884b052224c43df49e38952270a498c027041a1e6c4eb8a1b13720b449f282ad125b02fc50a84ab1335212e148862f004e063c7f58a59125a212c0de8175141e275c50d89e305a216b4468931912621f9415e821d140f1a6c4fe49319bb6009a425c62f0522063c7f58a59125a212c46c897f1262278e013881503ca4a2c168928313ae279405295189263283c516879b1026294a425c8750c5e0a440c78feb14b224b4106884b145a5a8c9a3484b90ea083c498928b11a625ac4258a1b0b5a54746ac484b90ea212c498c02705a24a0c69c89e49097212c2d685b514c524b645b818f2a96293a425d28b11a625ac2b5c81517a90fbe2508a68852318bc013820f041a299c1cb839510961e540b881c502fe278c51a89eb141a2a144e782d10696079410e829107de15ac2cf8a6887df009c4968931114e236c9e692fb07de29c4545949d151d0a464f189eb10962834013821d0c5e28d4168820f04160834148916293c7083c106839502fe212c31780270416278c5038a6d043a46444de82d125064934148d10322ba457c34e808f052242a2926c02705a2299c10e820b22d337848b45209807656228c8c0270c5e083c106839502fe278c503884b14da087453383a7145616841568a671456009c1058de1241246448b682d305aa26745178ea7144a10fc51452098c3e18b435e85d52a965a728c0c0190c62187c31686272de129b64ff83a7136d281e4ec83a71369278e3178027140e29b410e89e2940f083c106839502fe0e5c3ca884b14ce009c4ff8a0713aa26dc16881e50b425162536c62f14da278e107820d072a05fc53389d913c626d440a81e5249929b63178a67041e08341cb8795072a05fc0e287ed004e29b44de89c905a220541a583e911a625ac3df858d0b2618044e54a6d8032082c106820f072a05fc0e883970ff21e54533862f004e18c430f862d0c4e29b48c28ddb1456289435e85d52de2460421f8a29096e225a7e7d34f265e0bc26edc2d103ca5162536ca670b6a1684530484b841e082c1068397072a1fdc4254a6b8b522782520c149067d27c61a58fcf1411009e4f8820b041a518c0134a05804a18b42288a650b2216ac2d48a83139a546c547470d9f9e2752317c20f0c5d1a6e1ae820f04163f3a0dbc1551705009e01389f124c2497c6ed84c4804f27c453680272be64d9438684a51bb626ba013ca6d148227c40139261041e082c10695f32aba252416389970ffe1afc3f887f9135e03140e881c929d60e74a1b881d133a07b44cd89990bba06dc34d83cb13660e1c1e48994870f1e6c0f683d70bba05d481585ad127e24bc462884506420e1a34dc3d7041e082c106920923524e748c141b7933a266c4d2839f271e0e8c94189b32c2a268ca8d81b71355009e0138a4113e2082c106955d058e1fc40e4869b2a06276234dc9f1004e2884aae820d04160b1c0e49500804f29b40f585dd13e24984105820d0d3629ac9e380272aba0b1c3ff86bf018a53ac9d18a04a78f27c434d8a6b05c64ede107820d23760dec8cf4a6b9bb6294234dc9f114da1a6c107820b041a55744a482c70ff2592c50e470da4c2082c106894914dd1a6e0f59261041e0b8c34d93e5004e285c5338a6b0b2a164c4e3870d14e11a6e930839f0d36285c94180a5269129b692f89f124c229b452089e51bb62a1c36085e3041e082c10695f32aba0b1c4d693650ffe1fc43fc80c503a20724a75839d1412286c9d1943714594e8e1eb820f0416) (ReplayFast.packedGroup 6 0x190c4fb4a078c7a5da24ffc1512e9d180e0f497108ac7055c2b14185896e180a03dc18500f527b63ad8d0a93cb011c70849e3808e3b224eac0471e5d27460238d7c9397011c7c4495d808e3e12496c0471e0521fe0238ea090e3011c72c47e3808e37023e1c0471ed11e4e0238f808dcb011c7c646dd80320abc01393a8833f0e940cf469783d64a4a317c6232c9908ce3b2823288fb0994b0e43e98b625b621e3d11314610e0633193b882f705ecb4a437f8d1657a2194c63100524dcc8758a3e864b0c3c07a42b9879203d20d0c51512e103d64f683c7034203d499c82b905ab009c16a82d705b628ba16acc8f004d0ae610681a1055a0b5407a8027041646748b182b9064a26bc4ce89a30652511424d84a9280e26b2194c1a101ea07b49f689ac864b068407a832903d607a4192432984160b548b1820d233a1e4c75980a5034203d4194837f103a207c192437f834203d4517882127da2a1a194c027056e0fa41c082b906fe0b540d080f507b20ca423e8a2f14164cf4496849b280e2a1a23ec1a101ea009c5119359093612b4a038a6287d3083c10680f52732068450a83c713360b5401386b9143a4ce436182db095a5bdc50742d585aa0f1e8c981a086fb037444b437b8956168a16ac0f50d72068407a933905a90d8e40e8a38864b4fb451642d5804e0abc16a83e9130d0b561b1832501ea0b54107820d2732009c105837b141e11f415989d9043a3d9c1ae89fe86f70fa40d080f527da083c106939906fa1a6c1bd437d841e083407a9399004e0df450d899b13ae032c950437d903e009c23e821d13ca265c0f69283014a288a1bdc027041628244fe899913aa11f406584af04ae28c43e1436381ea083c1069399004e28741f489e708fa087434d8a0a864b068407a93ed05aa083c10680f52732009c15783e90622261c1ae91c123420dec19242d5841e03d416a874306310c960138a1b1336275c50e92a713f90b561f488bc834306844df42b386da1ff20d0ca4f01ea068441389ed05664a0c9ec82830c3e082c313810f0d1a0ddc13d42b385aa0acc4f687e301ea0684413820f041a4e6401382af2506029419289d726ce27644f389d102ea207c24d887f0b1a5ae2192c20b010a09fa16ac2b303421f8c07a8827041e08349cc820b05aa09fcb43928285ab275c1d089d885674a0c12281a113da03d4413820b05065a1c4ef42838c3e189c34841a1a1e627b401381a1145a28bc54586c305aa2764512895d09521b941b6866d0ff90686107820d01ea4e640d0939b05060e845404283841e083407a939903424e6c4108a8b0bba27b414186dd004e0f6410589b9139a278c1bd837d0d860b648af8697064a4c22141c0f505061ae41594283850618bc51642b3850643cc4ff82b305aa2762159c62706c60d6cb9287fc85070a0c34d89b68507083c10680f5273206841d08a06834303d434d89cb034226dc87986b913fe009c50582d92452280a0d0c9cb041e083407a9399034226e414190f3141d0a0e107820d01ea4e6401389ed143a0b649148a1483431b74013820b14ee068415991628343083c1058a7722e61b741bf89cb05062a2c07a86b9149e4a0c07587e3014a0f1c4de895d145e06844388c46878f28943f189a28507083c1058a7722e61b741c0837f13964344410820b1cf222c454585dd01ea009c1ec82d905a2293c94189ed014a279c4e68a65050616ac0d0918510de0f1c5594a778dba272c5458793004e0adc15c85dd01ea0f641bf83290d7229da545c1ed03d6079c4de87e3132929de4108819103a28bc1b58a8c93971a6c36e820f041a03d49cc802707b2082c50d89cb141205d43c98a4f0fc627b45168a87268a079440f86c305b2011c8b182b7065127c65078175137925764de85ab14490b5601389bd145e28940f386c305aa25724f6c6b901e924b62ee802707b2083c10588211a06236446881c3125a252a36ec0f50dba4cdc52746dd97aa03d401382af0d721b744de89d9145a28bc51281e713da1b0c4ae46dd81ea083435c9283014a2f54545802704161b7453b81ed074227344e189f1136a1b0c254911722ba092498446dd97aa2a2c01382af041a272c36e83a123392f5654580f5004e08345ea8a2d13960e848ce86b905b22a1a5eaca8b149e03d4013820f0416083494186b917aa26f45178a2503ce1b0c2d584a90dca19b413f810f23621f4c18c4bd5814a009c10581ed14ee0e844e689c30d860b6425493b72612043cb234a7781ea009c30f820d002e467416c89cd14ca53c42d58a8323561f4c2e091ad14ee108428991a69517083c10680f5273226e450d820f041a03d49cc8a0f1503079c107820d01ea4e6401386b9142a28742d59076939327242d68a80939327242c989ca950316845404a6d91a24c6446c83d9019607a44c48a6b865a070a530c8152dea4a2c4ca4a5980664072529c831293d212e41892f481eb0fa407a4363841e082c1b183408f27009c107820b041a468c8da82b122e50fa6107832b86da0c42148c0471e2d03d63178027041e083414880f506562764507928307d23fac05f899d05a611f410e89ff10960dec3c991169097083c106911b0f2709241ae8d1288fb083c105820d22ba0dec8af43e9a50618bc4ec843d004e0abc00f820b07d20b541698a2f133a3a9c514884b220e))) (q (ReplayFast.packedGroup 6 0xe7c10296f71379052609582b9132904ae01380590dbe1b0c0d9812b134a266c0cf89b31022084416a8175004e03542f180f5073e083c1058a5b133a0fb446c88d125ce4c641ea8149057a1d4c1968347133104ae07a83cb2356009c02c82db031e03d41cf8029003e009400b8cf1144e03d402c839f004e0b6c36196f680b303d402c82b9025608ac1c383b314350e1e07a8387077e0ef407a83b3141d0efe07a839f004e0b5c9f285ad0b56165450a8a67076e2a121c3c0f5073e009c4dc8d1314ce0ec44e789bd13920b5c9f2422b8256266c0d9c3b301e904ae15c805901ea0e7c01383d9045604ac4ca89a5135a079c0ba82110bc603544ce8d0327ca23642c685ad0b2a169c48481c3136626ac4d39483287a14ec3d3843d27fe26a2095c0f5077a0efc0f58027019608ac1bc82b9036603d41cf80250c5a082c20083871a062364155885f08a2040c03891ad02560f1c37c9310870f0e1c4de44018d7206ca1dfc059149908ae15c8059004e03d411582d708020efc1de8a2c880303d41e1c3bd13790efe07a83bd004e08ac16b81b30d720e1e9cf8a3484570ae40d98059004e26944d685e301aa08444ce82d1132e08ac35c89b2845726744ca817503ce03d41cf802707b2083c105902b070e24fc4cc835b14822112108c3e319e908161e780f48367016407a81b3139a08141e182d4840b03d410283bf145d081654380f5073e08aa0d9c059150e03d41cf81b3040a2a3c1088a2f045728149f24211878a03d2102c0f5073e16b49f282108367081407a405981ea0ae402c8a6f033e06cc102c3bd05a906ce54789cd01ea06cc5418a67143a1e6c0ba820504230ef45174205935e27340f180270d92178c07a839f07b2083c105881514c2236446892e7129605243a98a6d068e282a0d9c9af139a078c07a839f0f3216848d59459145d067e1e580f480b31ae402c40ada34e4b54168899c80b318b4105822b00b25be44cb89df233602a64cb802705a233d202cc22b1366269415c899501ea18b410581b3133a296c10283b3133608444ca8175102a09144c780f5073e009c10589a30b6a15aca0c819f17c625fc05680a905622424973910f287a01640908c5284570ae48d18245235603d4013822b05ae28a41d98a0f13e2178c01382d7137a078c51a80cb01ea0e7c1ec86310052007c012820b002e5a7451385b50156554cae994cb283221bc439887514560ac44078903108a24044bf904f207628cca1e814908de1f042dd84231bce1c945c1937312e908ae15c91a3040b0ae4012862d04161144b4e91ad040a08463a0836d04f9081612280f5041e082c106905d22d6467c8dd912723da022c01c821108021a744419295040a472c3fe831f28d608ac8f5420584f20c3c8fc90bd23f618f410251ad848a083c316820b041a09fc3a0905d22d6467c8dd9127200e47b47da90bd00a2022c200812518a504ae01380cb13ae27ac4da89d9025602ac4f051a7804e0abc16992d4a34746ac07a839f004e469c16b91a3102a4cf44df80ab146d46ae1de80f4920b241454551a7804e18b410589d92df2277c169919aa34718b410596f913d6277c8cdc7412621464e6be81669e0f01ac783519181564c2a8c2c18b0f660eccb1244df8e72137c29451819f0a06aa8bfc1ef269a06a28b9c0e5005545a61ae93e28b8b0f340c085c5173d44660f781cf035202d405d8d7ca22712bc0f5939289171a8c326865d2532004400984370872114c245883f1f1a4b34405868d1046183a879c64104c64eacab88212800300040048142a1a3189c30f869298a7080c629507f8b7618040e394ec8a0316a4280467d8cbe09dc348467b8cfa181c33d5077806201da80ec6612e0d401632b805b056210bc95484028783138c38b8138803300641e04ff18032466a454c01911511cfe00c873e9fd70064a6e4dff803237fa568c01915a12abe00c8aae8e6b006439a471180321c427e4c01926fd161600c85849f1b0064bae483f803220fa0c4c0190311087e00c821e8f7b00643de4f8980325bfa7c2c01929213e0600c96a09ef30064a194f6980325baa051c019014533ce00c8cf298d30064634417d803205f270ac0191c292be600c8af89e9700647a54f2f803254b278bc0192a5d3c0e00c94229d930064a994eb380324ff2750c01926bd3a7e00c9430921700644854e798032525a365c0190d95396600c93009c230064995416f803205ba6e0c019251d35f600c928c9ac70064948402b803200aa31ac0190c6934e61d3950b28a21f02198c8d511a222ec462833099ef1c742b884f492a3254469c820b215125466ac8027041e33dc10e8951007a09348e092f724092546107912d223625448974cf7841e082c881916f22be45c401e877119ed356610583251ecd34e684e824d2185344e07a83b7079e26e2685c03d19ef1c1cab94cf581ea0ef44ce4a0d81ea0f2c34d8a0c948b295452685511489082609287070411033e45880cf03c1323e3af819299131fe437f4c4783a64b925eac20f04163222317c61b0c5d2cde40a926a96570d4483f4a8d8a1e2caa545c59d26591876361861c87770eeca344a8188ca3de253bc3a719e9293e1238b369473117cba944db8bd2136a448c041112128c60719610944b01c474f42338c6208ca511cd6319ed282601c896e93ef) (q (ReplayFast.packedGroup 6 0x5a401a800f1ebe1c2479b8e491c06049c3bb803d2b324b0444487df0e1233ec70187771c9200d40078f5f1e6e049cacc8863122617aca358f250be20c2c77247df81a639c423b47c1894a4cd23d2cf5f1ea51d4e73e8e3a8e1b00d4007900b1f063d7c76f8f8f1cfa3bb2383c7771c521ddc2898e028d8f17942f483710c291b16019824b1b1918b61a88b388b3700d4747800e8b333b7c74b45978a4e55b22cac03300a2092c03b45398a72213c9ae458f8a6e14e4ae695748b0f37e47a9456d8cbe1a4229dc03f12e114e629b92ee894b1c1438384a51cbd14c62f485e71dd637e47b744a59dbe38ea15cc2b916a511d6129824d1c6d11be1a8961a84df09bc68443e99dd63bb42398ee6843308646e441d5807a2a2203ac53708e614e423a892b0ad900d601a83cb07920fa201ac0350b1a07340ea8075035a0fa203ac7fb0fe659fa01ac58d03aa01d464080348847006c0434035806a17942f3842319f234042cc8ce68847108c2d2858f19f9108e676859319c90fa601a85e50bce088c6808cf90b422d6a111c22316be164c5ac42238b2a16b467e4075806a179c1f480750b4e5b2203acb590b1e2d5201acdef006a17942f5807508b211747828def00ea00d42f285eb097e118422c846e80eb00d42f285eb00ea3cac2318e2e80eb00d42f285eb097e3dac31984671b7d00d625288050fe61bfc11185eb0bce108c22685e5006a25847954035844617ac2f38423089a3b0c25280d31cee1b7c2f284690c7636fc26080eb021e35ec01a826b0cee2554426807500a2014c11344a5844617ac2f38423089a12949e08f2b08c61be47b544a59b7e1be42338f6a84471164230845d04461be4252422388ba118422c80d30bca17ac2988db71e6213047248eb9021e35c4075822305523a72111c033128e20e44418223044d14c62f285eb0c6625846e144a59e6211be3198dc28847188431686291ef102a602980a884474a5411144018e0a1c1c1f7cf371dbe3b921f4c5e50bce0fa45b28b5b0b2e2daa1f4c5e50bce166c1f48ce6878f1d743ad8f78878715d429843bf8d6e1ef43408f78864f1ffc3f886d70da60c860cf878c85df05dc2ef80cd10f62a2a15ccb3516750ace18785868513127c9f4426f894a129c69642098b5224ba0cfc7470e6e18d20a4c3c90f4902b616b82dd170102a629b81270aae247c41d89132b9d0166093850909a5009618383091aa5007e02c802701520b4c0cf80f5041e082c00f83bd07660f2450f8991141e26e494588d126321a6c4fe8851043a0c948af9103131245c485486410d8e1b14104401f80b2009c05482d30196067c07a839f077a0f24056801f139e26f43cd8a6111aa236444c885f004a03ec081945908ce270a012c02705a6083c10583c70cda1a6c4db8851043a0d2c192826f22be45c485482ef1869007e07a83c92d3a0a2415c80a901ea0ef41e480ad00b2009c16980cb0052007c012820b002e289c05581b3278a0522144c0a901ea0ef41e480ad00b2009c169839f05121e6ca2c858d0b6a16b42d982b285ab1b0c91742b380b2009c05482d312a2067c31688b714c61d0437b85fc85130164144802701520b4c0cf820b14d202ac824821d14190a2607a83c92d3902a60cf8059048a03d41cf80a9136633d41d983c9102a29844cd899511a625ac1444149a07a505c824405981ea052402c83cb136502b60f481e3137901660a482d5004e032c056805901ea0e7c1ec820f07920ecc1e582b9143e273c0f48175077e2a3c36782b313c64ecc548881b2dea23640e18a0d06420d341b691b28643082c190832706da45821dfc3bf14d10b5601382d7057303d41de83cb146905260568149004e0f0c16b82b900b203d41de83b305aa283c36782b3276628cc40789bd03c600a400f8025002e289c1eac5b52d590f0e07a83c90f6e03d44ca89a30b6a33d41d988b7102a266c64a898111b6542c1a487fd0d1626c434d834d133105260a4899e851332542da89a2829302b420080f5073e00a400f8025002e052414483c9077a0ecc4e18a27142a078c3cd94590b1a16b4bad8a628513016420081490d9e4ecc07a8a5507920ef41d9880f137e288450880ab0b6a5b120a4c027019603d41cf820f0052007c012820b002e0f0c4c98a6507920ef41d986c31022270c5138a1503c64fd43cd8175105e0a2446c88d111b6217c98c88c513124b140a485e1008e21c452f893d14b23a2c1778a0282931e6c01383d9041e082c1ea81c307de05221e1c0f5078612b41e483bd076627345178a1d015616d440a96c48787108c15c83c2884703d41cf8423004d100620082b38df20aca211c3c9077a273451780ab102a4cf2200c7b7116d0f0e01386c301ea0e7c4ad96f7078502b64cb80f507920f2c1de83b3136a27ac05689d913ae4a2c46c887503662782056c027055e02b21f7ca6b13050efe40f80f5073e009c25680ab26790e1e3af878c865b083c105870c8457132424b421183de26843ef420580e205aa02cc0f5079603d41e4899f00b208144e384a1138508164cf8059040a0fbc5384205a356267c02c8205094228da102c99f004e03d41cf8a2905ae298446c83b310ea285c52e81b383c616d46a541498ea65924501412b89b2151202cc12b00b21b7c45b412b81ea0f14013814900b20b6c09586c301ea) (ReplayFast.packedGroup 6 0x77a4cdc6f9022d26661ad95b4932f20aca5a86fe932b064c3c7864b1f01264e7c281de93230f7417f859b0055263e6be886893032afc571834d158d25d66dd9554828b065c0a2888a92e3072c0ee81188b073e342c14145806e21ac42a814492db04948de49678c824ca24b0cadb05ae31ca4a5cc77069a30fa49ec9230aa924ae89a91cb048e45e2484c24f04b6443a481cab1158e0b4454e42718696087413848e19f1a162246ec7a70319236e349941b0a620f7415148d3ae921a5245cc3dd16c6078244ccaf901a521ee08c8ffb02723b220c3c187030600aa2a0c541296d21ce322959290df14947154867a0b2478c22d91e090c718cc3269766909f0f7c0a981de90870ddc41681fb0ec2054c6b6969f0f21202e6a995b8900b0f840aa81ef254605940418f84900307dc06d81de84e309c47f992fa8ffb20fca8847af88921ebca67849885430a840c3945e8ff71be457947f38a1a155a3efc82728811f0629e85710ae6078400796ee8f4b07ec3d0c15502d11e1e321955a8eef01a403281de8ea7148cb4943ef87c20f7c1f788b08e5f1cf4454470d86de1e3a384c37702d5062e0c5839b0732211cb03943a8e0f0df421b400f801e3c1a356c00f2039122e007848a8ceb003c78a460d801e4bca2f9c00f159117ae00786748bd3003c55945e7801e34d22f2c00f2e69174e00797048b37003cb294599801e5cda2c3c00f2e591596007927680bf003c02f4537801e5d1a298c00f1fa112960078df488ef003ca3f4475801e22e2222c00f29ed10ae00795088823003ca4043e9801e4de217ec00f25f90bde007878684db003c7084227801e4afa111c00f2599086600792f883c3003c40541df801e07820edc34904da3f9c4fd41cd901e576a069c00f2e6e51b203acf810f1901665b68222806b188c38c83472d16503a007c03500ea190c0e6800f08ca00ecaf8400f801e366400781cd00ea388c70784571fb200d66ef800f9bde01d40ef85eb19f6034ca3581cd001e3dfc7b2845700b1003e0ed812700ea142401f8035001e089c7058219031e210ca8b422780ea076c284803f1f21016603a81db0a1200fc20888df122623a441d81cd0a6e11cc215805883b7077c0ed8def044d076e0ef82f700ea076c7d08edf1dee0bf446f88dc85fb04940e681df0bd633ec069946b1eca11cc41d811d11d238242158e9305fa0bd20edc1df05ee17ac67d80d328d6073401a800f1ebe3d4c239844511be20ec474842b03b60fa4777442b8c2618442154445806a003c3e981df05ee01d401f841109ee166a1f4c1250bd633ec069946b1ea6073441d811d1c120bd474482fd863a41ca113c035044e003a17bc1cd00ea00d400784571bde089e17b8f5f1edd077e0e6807503be0bf422b8def044e14c217ec0750c7e00fc28f841511ce223446f81db044e0bc471d41db91d220ec2f58cfb01a651ac0e685e90bce083c1768df91ea63714322853107d238240ed8e890d4a41cc32f82fd0c690fa60e6849b0bd2179c2988ff907d211cc2c3442b888a001c21542279cfa01d20efc0750c7e402a0edc5991d49034e6f78565044e034c0ed847500ea00fc06981df19c2238c4ac84771cde129426a4227839a01d401f80d303be3384470895311be20ec73b81db1ef60934113847708e610ac00389d30c2601d401f80d303be3384471895909aa3b722b2ce5501a6073403a803f03be338447089531cee15920efc07501a618ec73b803f039a115c0ef841511c2254c6f782190acb3dec76142f78bce17ac6e28f7e83bf01d4206877683b7076c0ef807511ba08660e6807508ae179c2f58dc51ca9076e0ed88e710da077c03a803f006a003c7378f5f01de397a0edc07503be18fc39288e312b2239c43681db1cbe3b7c3a941df8bd6179c01a800f1b8a01d40e68de72d8213dc28f84570c1a3dfa0edc0750a3e00fc2068035001e17942f384cb25961cbc29785d2839b08640ef81db039a14dc7c18075006a003c7af8edf1f1e3bb473e8e12843333ec06982190be6159417b86b90d5915962f9807501a618ec38642198be601d40ed81cd0a6e08642b280d30e0e39bc3b887c08e0f56bc03a456581a600d40078f5f08ee1c1c72f42f780ea10343bb803f0c7600d400785e50bce17540c7897083b70bdc06982270aca076c727870780ea09346f342f799f617aca358f4d03bf17ac2f286f9097d076e03a840d006a003c38384fb0f4907362f285e919861c2467d81cd03b605a413c8349006a20140ef85e906ba2ec41b4907318e6368416882f68e13034c2f980750c7639dc206877726464e446d588de8d8f018413b940a8bb70e9c497421980ea103401a800f0e0e13ec3bb8f5f043101d643380748803188c30d869085ef0b3460340758e123d2403a87751dfa0d743848f4900ea1dd477e8cfb0ee2034c13c86c70a5e179c2f4876f1a8a13d400a801d010e17948cb869520e639fc9d082f707df30fc10e8c0a85ef1544b31821d187901d60ed81cd02d21b1c3848cfb0a5e132c1f78e0306921f7c2f585e91b0a3c943838f490802351c0ed81cd0bce559c1b48cb1199a331c63d80750e5a190472440759042049401a85db12ce25b408e886b05ee05040bc83a10f4201d449747df8fe6179440095fb19a51b1e38487f30bca17a440086c70f1a1852384c1db039a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaac06781f706e201f4495946b02c202041d983090df243446a2941b03ee421c4b8887b00461bdc3228f790ffa14c49a184e11b7d033e1a480cf0976082c07a89df073e50d44f589e109360824a8989d8897712ec05b80bd1afa033c8b344bb819e577a0a4c5ed16ce1692067c37103ee17b40b081490976042c067861f01ea58fcab784e3148a523c40181df061e0692271c0cf06e23f8c52a44dd8a5610ac23c40cf8292042c08784bb02c207dc2f686b10df61bccb7084e309ee1eb4a1f92f11ef21d9c33594ed0a8e015c22684dd1e5e12f49a19595188e07840678b719daa3ab46f48c6b1c651eb60b08d850f5a287440195650cd61cf47bc4a1d83ee2be40ef88991e2e175429547ad82c207dc299852f1132200cab2866b1ef21eb41e48f6889c70524b7086b70de61bec08584bb02c20dc42718dbf291e151ca5480570c461d444fd80052b2e3b647568e7d1bd127ee0fb8af916bd138e0a486b70de61bec35883710fee200c50e8dbe87830ab44d992eb1ef105261b881f70bda3c6c0a4862701ea0aac9ee94a914890526b7086b114ba3c6c1b881f70bda421c6cc802308a205240528107017e29b47c393530a5618520a4c6b1210e008c6cc84512dc21adc52e816101020dc42f68ffb13f60f040a48f8709c614cc187830b2619138e52e85ed16e201647c395632dc23c6c6df948f0a8e015cadc916d19be3e1c5e0851d187e2ebc10e8c1287831ef47cd8dbf09c60f042974dbf8bda1852014c6f910c603d4014862703ee1bc415593dd12e252a40f0832916732ce42994a1192e23fec5084dbb8bb215c42974b5f885617aa2d2c41d0b4a169c5af4db7acde0f24a234d49800a3dc404443f790260fdc2fb4a679a9249545334dab931a01ea6ccc1f701ba3a9c367902d27ba1a8c37f890d260a1fd400c4d8d85da4b12449c2b1112535ee089810b03bd35c650e81e0949f0d7411d49f393e644747ed825122091a7610d88b103ee52ec34e49f393e6293c12e825b1fdd35b610587f70eca0bf261acf810f121f140f04a659d5e091c71e492ba1a20374753901f09764f7424a94030fde1fd4532444f813e113a484c92b121230d26b1d09d049a42a26a5d1e3224e2f04ad846ab885613ca2f9c21b047a0fa645883e8878707842f9859907861aaa6a4d25924aa42026a3c24b22c5270e02189c3005534d68ce91d323b2458c8ea808f23ad34b65dd8bb50b5a2c52689d145202a09949244d03863233ee27890ea99131df467d4391872204cc183407b805635a403d41898312346206ac0d52b1d2c865908c892081340622b909099fb0c64a7e830699f718340cf445988ce1164231907a834b14cc29781a50ae6175267cc2f92c0533de40d96c499eb076c8074cf1a62e465a672c5870ea12f8e5d58be31801314e64d8c53194517962f297390c6928563b3866a82b3056450a4ce18a5e173a663d1772266093490d4cb184ae098c8844c899642410a640d06d244611948374c7f8da25b72629c551193d30fe5398f87178214cc20e91be987b5b5481e48b99f0222e2428cc011756214461c4c35a24e45ac12491ca96372c6c587834d162523de215852e831b0e5c0c6469d90024ef2239cbad06a232c2047c4570d3a023c23988f71c112f8e10e8c388d571aac3da4bd99afa05a25d4cc6d069635b461c4b6f99465b2c5d5415b87be18d43b2847702b515365d88baf0a9a2ed25b6c7491c552dae11e8e4104752d8e5c78ba9069a2f625adcc9f194a2d0c2d68c9f27ca31b257bd11f23ba40041328af6967333dc2974b358cb61db257bd11f23ba40048ea863d006651c2579cc7f270d2bb602c8e609593219c232845720b52ace01f909c86871d941a14a918eca50a2547c1d7208d284623b8a10951714f40f04a1589ba15123d6d5f70ba90e761ce87ad14292a2650790fe950f025c24c4a85869a2f72541c5870b3214ba538c2c304f504e6184813894df1ffc3f8878c94db02242154a6b8f5a1ec45574a1f8cba5ce210cc3dd03c2086450f4a69900607642a449c39afa270a3c4cf810f11299e22b908e94cb010c04b87111ac610ac2a34a638eba090a530c59926e5297e0e581dd022929763f68c8894b71ddc11d4a5987d21592520c1110212077a51ac63d2d8528ce0e492aa945f1d940f049bd803626f20d0c03f034128b6157802707c2078416687650cce0902515c3e9048128a62a98c70944f4fe456e49f186da27c250fc7ad0c6926f600889bc943b35243b38634943706f452b4a179afa555a50ac7b10c69128e57684a315ed284e7c696389423166409c4a0f8a2a145c2889262941b1ab421b47658ed21d9431a4a0b8e92107a502c4cd0991280e0cf831693fb1df43c181e08fa31a9431a47c98f921f440f049fb87c235f440045418ffe1fc42a049f183924e922a0c6d5064101ae035854093af072c0ee811a93a707bc0d4478b9f021e2a4e7d07501ee03c480949cd8cce284a19ec21b116211dc19e89c98c1a18d24d5cb6f135648c24e3c21b1162077c6e085649387060c0ef49bd803a3e224dcc1d1039206b24dbc1a70346077a4d9c58708ee0c624d8c833275d26be44289530ee219ea4d6c1ef254526ae5b7924508ba48fa4d4c25f04ba405a136cf8104d9269e3e58586934b0104321825f2a41268e0b181610b35267e0b1899d82c2) (ReplayFast.packedGroup 6 0x1c7e0a88a3087231c7c1c84ab5abe6007a554c56f0a42186422980230c3613ca35ac6b50d5e00a400f863487d3086c1f44aa38cce0782549c5e129ad1b9e40886e695131a8c691450b8a1634520a3c033028d299e014948494cb1b0494349c585c65bda447c2d71389079e0f39312820b00f40824135826a5d42365c3a52995096612c888e8cd7462c8c4845b2095075632a81d489bb1adc014801f1ef21b2c3354149829213745b248679592219c8f6845f20b9295615393ce948b2aa45514a29a5a608dcb034a118a1a2842507ca0f1fd928760f7846fa71a263a1a7c46f18660d3c6454a118a262a224f0cab513c127ee29785330b8613d24f9c01500bd27864f08ba093d747a48db91211a1642e24f0caa105ae2dfa481cb7d120526a602180c30847004c2114029aa9600a234dcaf713523f7413591468b1347dc813825d22a90d0e1a1820b067d0bee2c585890a421762014c6b70d6200a417d869b0eca580a4cdd1d92282097c923498d88b2499c849845f24b1116622c8a669257403412e913491c3148427842fb805207dc0a986b7041e1ac43b286b907be57041ae82fb05f21b2c84386fb03c21ed44c68f2f25d9226689a8de724291bf612f92248deb17642ea85730a5d044e2c5852111c100a60898029010a05aa34ecc811336119c833447f8b32151a190cbcd171a2e82089c6b9022611fc9d0972f003a197c44c93e7054a4f4c36883e1064200a434e86fd0d26179c32383128d3b11fc9d081130cbe5354839869c88ff226405b847f02261bd4190802921a224acb2748db8312077a3fec13303bd11fe08988990642236c15580f50dee1be435b86b1017a02dc23f87fd232d236e190802916e65afc014811311324dbc15580f5016e27cc08688db13e5276e6968bb5125e2e6a190c89902261ac4155802901ea19fc415832093570ab44f08c489133044c37c88988eff4194232920a849f22c4124824f1c6512ee53288b085a33cfc9dd427185a209c2190cdff0641044e4f589db0efe044c4d58029055233d425d811119e112ee52e84ba93d7276c07a8029112526ae08782ab0552297407a8397073604cc8434113822626aa1cccb1517760e9c5cd41138efe276c1cc82ad053603d408949e1871e0c42089c1130052236a1cccffb13b61dfc52e839901ea0bfc84349db87661dfa449c6b113291fe65a0834f16591dfe3fc877f017a02dc01482ab01ea35f497647f98efe02fc3fc802916e61b7c07582ab05524f9cab18f670bea5afc8d291752386224c02b920c91670554459948e9387472c8e2846520a922ce40185e48eff22cc4d545f58efe17d24d5c0292cb9266e6409218916700a445995f327ce0a5c495c1f711b702045ec48b38ff200a4ab18f671132044c3d09196913300a4a32487b83ee05a23fcc6b10052265410587ad9ece27723bfc9db074e0e845cc45f5963a2c4458944dd8b6216d469744bba9760e6a1e0c2ff07290c962da81a583ca2054a29402986da00a202cccd5169a31dc5498b4d28ba316a014c6b9034a07dc0148059133604e605e80f5016e464a02cc029034a0aac4cd4029834a05840148371097500a60d280290df2421c01196e10dee1bc43588139292641cc9d0816103ee552c02c93dd113225c450884511ef214c462487b30baa17d2014d0d1064a20ac0144139834a1bdc09c90d1064a00a63bf80288273544c0d282ab0df2058484386b127760f2479f8ffb2dc241cc9d0954b00b204e47ca85f4834b069415580bd016e07dc02c83c101ea464a1e0c0bd016e03d46be9493017e02940fb954b021e041c03e96e11e5e36640448a432c2a270c2ea87231356327a0d2c05903ee552c0d296cd10f5069602c87f9034a22640b087ad0de601643fc81a51132552c0b096e107de1eb40858af90baa07dc0ef86fb010201f435b83711166339426e83c125e24e82459caf90baa14cc4fd90eb19711eb6aa596e107de1ac4a4987f91ff64eec52e908710021eb244cc1f71b6e4e3473c47f9aa9629320d2c3c903ee4f74aa580590d621adc15393e710f601f404081612ac655bc0d283ef0ff21bcc36593bb210e36ac64f8bb515da3cfc7c388b514ce571a43dc1f714be515452d89df17690696a8980592a961adcab783ef02c20f2415393e70d6207dc9ee830f076606943f686fb2776421c3d6cf3f1f0e17d664f8c7718162ed416888b4834b1adcab782a727ce1ac4aa586ff021617d41cf81f703c2077c57c8795034a27ec8758b65190e2f246978ce7183634ac6ed45f5aade07dc3fb88031ae22be444c8a1d21d6349c6438d2f19ce34249fc8c6487df0fbc5da405986da01622d2ca2918f5138e57995ea843b0e8463040598d720162067cb9b17e608746184059819e0dc486884e3016e02f46be805922cd138e271805986e2033c0b080590977434403e8e9f016e041c05281f7125651acac88d452836022453689c315f222cc3da8b350445016606786f9019e0dc486884bb1ed207dc03e892b28d641ccac8816101020d2484380231ff64e84a4990d1283617b41568c490dee19146b482ff0ffa236cb93831910f61ecc27b87250ea601648cb85a5232a352c12391548b4b17b4aea95c92cc217d4533931316b912ee06785a506e2434405b80bd1afa12ec8b345a58976138e4cd80ce89c3303c10e8c428977)) (q (ReplayFast.packedGroup 6 0x2edc5cd828917592e7618c880b21d52c5e58b8b9d2d9e2f0a7b5d25708b6420a287c50f1ed53e0e87e819521313dfe4fb86410c7a49925e2cae5095a33621cbd1412b5e48c21cac397072a1fb45e24a8d997631c45a386c32d9d13e627c8a8c843b087463e450f8a1a143c91c4f6f82aa151c7afc7ef1ebd179610d9285116215243f785e49ed3354cadc8f68951b2a3493184fb24e13dae925851324693da61cb83950e3a54f27b2c6c326111076afc83908293052420e4f5f8fee1ffc6b84391847a296c1c883e890fb0f6443e4bcd815603fa4b2c9650dd12a8655080ab17993d26819845f21b93c1622f8195214506362a4812b0fee063268cd17d245a481c2c79232987300ec8224bc9a6a62e5e3fb87ff100635c25adc6a31a3109c660d8c6d1802327c5d582711871202e405959491b71a8c24288da966739fc5ad48dd847a0fa43d4821b116208f411d8a5b07d2006c00e88dc912700a400f8892963700a458c8aa117922f3c9cf8b9691972ed45c98bbb11962c524a5cf8d0b151fe64a58cd2869f1fe458d4321869e0c824edc39913b51fe63fc835106962cca67bcb2f069a2d42208c4111e0a33da747ce8f1e913d4e0fd96e69e9b30e4636834d1945273e4e780f701f23eda7a4c3c922fd3cfe3b294109d1f030405c8d7d26ed33de2088e8e979b2c645e68b9719ee2e8244fc433086a188444f4f37a0aa11a48e644b5896a10e400d80e515ce225a798cad518da0b5c6004e9d8eba3a72795c48503bd2a1e0488a86959f5b0481e498d931a2b3a793c5a907ed3c9604d81de9e2f11dc2c383148d6b269c3e286ad0d693c563ec93f696eb166c061490392062dd2460c8af11813c1e5d98b1517362eec5ba8a7688ff287c31a883f08fd13b62cc84ec9e0b0a7431a4b7596ea2a72133c25b04ce3f9277ec6d115913bde63b835119a53bbe5938bed07422fea776c81f1a9d23062dd934286af0d5c46082149dd72a745cd8bad1a622eda1a2d73b068901ae03584989d1b3a34a514ee782aa3f5cb9c82408faf1f5c2ec4ee58cba126276fc02916153b7601484c09d93523c8cb4ec3a24e401c13091ca9d7314c431a4eb38c924e5a1a2d2ad08663e9c33283449d271b6c7494ea797563a9654e84ab17693a763af84389d2f03cc54e4e9381ce0b3a747d46f0c693a2e1c78d709d13191489c875d0d211cc6aca852c8e571cc4305872a9b275c8c98a8d9299034b1c94285430a8a199ca6a469d8d3a320490a4d3da076065484d4a11abfa34f24fec57d0a591e0e3c1858713f9283e5088a0e9cff329463683a7168539e60cc90369cef31ec3388c789cbf2eec5cd87db87462e4a2c9cc7d18ee164c63a47a38f461f6a0d2c3a7034938de6388cbf074e2d1a584c73d0e9e3a82562c3b32b0d263658483a31589116622c898d1cbe38da0eac77103a939c6819845b21b927f63da89fc9a0311946804e6f8a2a13ec8704e61ad1220dc3064e5f88d2422a588c1cf162139663518d329cab0f7c09794e28ffb03d474f412f825e1ff2704c7c507d205ba592c82d16490e36624838d05592276909889d1c1211748354e4f96fe518a596cb2d0ee25382724c5d508f1390643097229c7b447c6f391d2986b198c61a4e3b9f5614ca621cc43007e00ec8174e37a0fa11849284bbd977a2f0c2538a9e9c5f03dc55d4e2984d2096c8ab4c4b8c7a312a6dbd25b1b6e49a2711cd851cf61b5c1be4e13a3c6449c8fd86a92179384612691709c1f551c15649ed93da3a8461a49eb8d864f5237ec6fd22691d861ef87610c191cd63c187348ddf29d44f545e58dde1792619c6a51865382e7b082ac9c13484c8334e058b9206c23c5c6bb0f15380e2d58b529bf334b451e40e981d2097c12391869beb1f94a2c4def90461e2a6f1c4691b41377e30686bc9bb7072424c4a2f87be28ba6e4d2452126065487b4dc39e4e56bc90d87712439370681e912108be44926dfcf81229136de22f90949b570dd469f4d9993da3f226b6c43b29e519ae335904d08be463a6a5c8171a9d35163b88b2c9a870e34702830696fb0a645be4d2f8ed2503a505c56914161e3a696c6210c321a425e5c19f14dd2b2e5658bca9a5732ec5d782df18e127ae4f595b1082e44bcb04911a9a4f4e2c64f4d2397422f3c1d38b189a2b0e9c62849ef956a27ba684c0212d4d30d64118c3499f7083409b9595053600aa678c30f16e5339e0e581a899bf45b4900824d225532263c18c8899174a94abc4b8d971a479a643d685239e1dc48e84c6b9a860c42634d12f1fb247a2632cea10599310e82c8037217130fe88f96c123a530ce1de82ac98372eac65186711941304e89d93ef00421af2605d11f1fb2474a5ccc6170c423d825c6d165049a44825bfd56500c2558c06d82ca96fb08dc31a4b73ad121a941564b678c52186c7b04b658a6614bc2dd84f496bb13dc67d4b358fee1372596d1e923e6117c831477d8c76378c20a47358efa183439a4b1d8a5e0c6409b802509e92c4e8e4905508be4712588c1c703512bde55a8ff091532ad4454421f81ea087a22cc49b08b12bce3f78d6c806b1c8401a4ad181ea446226fc5c109bd11ee1db847a959355747f54a318c322b42365c5b50d951dae3b58c688c5f18a431747af956a3aca25dcab51cb1093e12784ba8da71b4c3d742a181be0a82400c3e11001) (q (ReplayFast.packedGroup 6 0x2dea1c8c3970142271c10d88b103f60db41ae8565104e0e4418c49c7872e028446ec21b116207ec1b6835d047a53e46b08667104e17a4b7988dc872f271c1cb82a928260b1a1cbc9c72cd60ab414b8396938f02844eb82a9279e271a4ebd66b01420d7494282e103f6275c43b82ad13360a5467e821c93af028423d882706ba0f840fd82ad05860b047d08318938f130ca4f941321d9202e1848c691fb2446c73e909c8d532cb463487712186168e89686a923cd0e5ea6c84c3072d08fe0ff811501b208fa262c1ff043622c426245659ac221dc121801d00ca01a4ad981f5088a59da26fd1d323be144c71e44c5a8aa15921cac2ad279e192c45b80a118260c2cb0a84c305c213141ca8fbd17821892262c30b098a5a2427b85c90a464adc10e84de8a1f07fcb6644e38bf2377a26fcfed1fd5124ea6c8eb5098511ee23d83ba85c3404c1708ae105be2b1a1afd3cf1a7e2e9a19bc9df1f110ae66388cbb05c62b620c6c7d302735a645de40a182720aa405081172cb250aa050c13905520a1c1a4818d05720cdc05089de866f2e6c5db8a9d25b62de215cc18d02720aa413f80a1866e086cb4c86a509925a2415c8ff910ce02847f091ff0a5e124a19bc21b2d321a9415482a70d76132415c8ff910ce1f1c3e78d3307d2138a15ccad5193e32846368fab18022084452418d82720cdc26f850f0d4a5a2415c84f709920d7c0c68d6d24f90ae6264835f092635b493e82b88a1f0cdc09c83e10d4a083435d89ec89bf0dbc19bd66b066e04e414b82950d4a0aa415384c90d7a5a241cb942506310cde09c8297055213241b68337072f277c873901310ce2eaa19bc33709ee0db426486bb02720e5c93e818c872f08349598d6d1a7e137c5be418d831a4b7219bc36d02720e5c1618336872f277c7ef433786da04e416084c90d76083480a8493057249f495984971ada34fcb80931d0cd20cec5098b7c85733b4c0c6d0292025056689091e704ca400a09cc34905720aac07a8159017e063409c89d7066e1764262850f193232e465d84a9072d0cde0ac81390d760084609833710162664baa8591a95e349c2549022866f056415c86bb18260aac09c818d01ea0d2419b90151c260db494b4397993232fc65c8c711c6e082209cc2b902b20aac0888138866f09fc4ef9297175e2eac5cd85a31769063615c81590556063405f84f70b220e5c40594bb13ae21dc4e3830b2d6e0cdc29980250ba9271e6b080f50632192c39a9689182620dc80b86a103ee2962405c27f13be50522c8c2b9055605640c694bb26d200843a686b30d76275c07a915322a22a0c18c8a2f2d6e0c1a2c4c8771ac2192c25996a7093106361a482b902b202fc24d85891016086c45881091ac20aac07a8111097e4f3c05e80b7138e3a0c4cc9017048600740c6830b0dea14ca0c6c1cf10ee358418c818d0b21202e13f89df13b5162615c8159097e00843a686b30d76042405b82ab014a022429783191512454c8a896070d5a12621cbc589072d189610e8c0a8a1f143c27c8f69043905661a482b9014a30d410d88b1055603d4264880b02b2131472b8b9d0927326465c8ad90956124a262cd6119123d52249cc7119762b6417192dc82b30ae440588771ac213241a480a5186a086c45882ab01ea13dc0ac969913323a0c96e901724fa090c03480652b6626dc7ee849282b313dc15c880b10ee35842648349014a30d410d88b1055603d49e784c52e7649f42c480b901824b74814901306de0d6c117802b02b22c742c8c76d1cc1162610e86251cfe354c2c885d50b123e9a405c349057202944058c3584fe277c7f18b9b176e2ed454e81e906c60b8c9848b790d7e0b22405c2b9014a022435986bb055603d480a8c351cae0c6480f880b1ede185280fd15322a218bc7c7501d817203040155017843622c419d8e611cad40563e287cb0e763e3a527d66b149d26664cc8fe8a0272a745cd82e3176d366606080b903de464a61ac21b11621acc35d8c351b3140463cb92c72b69266e88f90010066266a6afc99904fd266e88f91dd2002357c8ea44c5855e4f3c262927d2c2a266c8a091a92026491c91f80330c7a522a807d0a9032a41222c8c5910b562d2a649c4930922039464942e185c20b7463c44bba79e5cec25d9203058d403689396c123c517362e696349ff33fe49ef91f69ff35b4482c846320b934d610e8d349c1707440e481a8847f358411f42b986da0ab41cf941328560ae41a483c906ba3fe44ef8e0a9ff340349e78ff8a01b358411e45659ac215927fcceeb098e49f47f9d029224e47e413290069c173f8c4ed4d159bce449a5deca7317790d1eb5b834685731acc35d8e0a843b0ae410e8d1506f20e9415c4ff198f233641d38b4e9fdb3fb489e90a1228618ec8054fedab5e3fb4903934b21b13fbe3b88bb89fdb56bc13290109fd7451cad792369fcf3fa411d94f900ca12627f1ca9d176e12bc5da4fdd896614ca67ec17b19f93f6e07091729fa3019424b4fb79c2a3e427d5d27f19413e9e92c8de722a93e8609785e69f3732846368b43268a30027cac0a302cd2f265e486149f2310c450a4f8f87d23f22795cd331e553e266a58baa9f0f1f1c38e90509a972a745db8b151772352c5bc4eed8cb617a2546ca8d18092ef65a38c71197632646028eed15b12c5e5de8b168513) (ReplayFast.packedGroup 6 0x22404389c700be00740d189911781043609c836d01420d7408682a716fe518c03e808102c6058400c88b7252e1bba086c0a106da04e41ae80191ac237b407a807d01020d740b18161063204341568cfb0a5e43ac69586ee827302841b680190c4a0aac15383c908460d741b88d611bda04e4a6c82c909861fc4a4f82e103111896050836d06ba00646b08ded0c4a063c170815994e625940ac86cd2b5e1ff2312c0a106da0d7400c8d611bda108cb55899d29b2439c26182ad05c20a544338624933b02841b684232d560d7400c8d611bda0dc409cc9870271264600f804309863f6c2c449659efe27dc8a786392299237656a8c6d05c6328246dc0bf116b0f2410f410d814a04340838e9f011204ba400c72709391ff629d909c8e0f0b2416682a91c1519867ed8496893b479c6f3912c83130a2470940218142018c0c487ff100e0df424e96e5004203740b19353277610ac15587fc886f0a5c163437d80c65bba0c4c01901421274383808102c6018c6b088b70cc210dc30c80dd06fa4eec0c480a501122672383c0a1093a00640878cf1093a0284042835d003222dc040816302c24a1402b80630ddd19866b095930e0d12761b8849d014200641b6830f2a9a010c5b9449d8142058c031801906da2fdc1ae842300ae553494280150086127443b8801027304e4544866090030f2467e46ef94e629d40ac86cd2b5e44bc84e912d0ee24cd473e900b27221c0488d9129023e0c1c1848cfb13220ab224ecb8529b2480c24e46cda3ce47a489081d52171168e5398c4318d2237437787710b4519865398f8902b21aa4270449d89760a54153967685a332ec3388cbc831b378415640218cc239ea00cc371031a008405082d10086063400c93ed2ca90066168818d0ffe006405084c905121b3424e96dd291e5ba48cb46cd8512132436d961520320db446d82e117790b460c68021031a0b4436693ed28ce1fc40508163099a59c409c46cd8fe21b6c01094a085a306343ff80a100320b4424e90190d761acca4792970042007c264842312ca314a24ec6cd0042132414491e3162e0fbe28a90bc85a31acc35d80a1156a1b6c36c84bf06da058c80c8a6705c2236c2118964831b0b44a33882700321acc35d80a106924fb40c681ff29624f6c457849b02161f4c3e383ef010a01f45398a2d15190fbe042807d145a4a5a0c6c827293e4fb4a3388270142130c0b184cd0fbe18041af818c85a3006435980a1116a53fc400816102c60214040807d07de5d5446d849d177a585416848db993e32846518c6d17562cac64b43ef893612fc087810b09320fbc6bd88db2502009c07a8a51144226fc1cf934487df0d241f083df1162580400283ef1b4e271c6f180ce900353fc0508a5902c2021494b83e101b64fbc4008af905520d7c25f8ffa893b52bc24e9279195d29660138a5105b2288245ac4c9051222d44b8d1e323f242f428a932311ce2234178912692cb3fe443387d30f9e3f845448bc8916b4064451c36d05c109c600f82e70e2100661b880a100c61acc35d8a5f0032209c13881ff099a1f7ca5886012a9e5bbc08787d31b8a29cc4518c9884e3209c05080630d661aec138836d010e108c0b180430c021f646ae8a5884e3018cb72866117f210e200ccb9d004202845e18163173a53fc52f86b30d760d2445a8271014a0aac05b8107011203d4797801914da114c7b78e2284e3058403889711ff629644008ff906ba09c245ac49b097e043c24088a3193e32846368c1b12ca4bea451c7b7116a228c3e98a59165a3b64b6b800497872e7404280a094b31f6407a8a58973b297c050806309920a248fc8b9d2dbe2f0c0438c1b0086219a5e1c245201a2ef65e087d31c252e7626482891d8e478c00f80a100c61acc35d8a5923ee143458b80871836010c7fc4b17848a3452574c73b1f91297e050836d00ad29663e387cf1ae21ab473d483787e220da4f6c82727b5275e25d95b491bb4274ad890b8907f09d42b644bba79e12ea071d70101c6039c21a44bb89765cec30b94e89017144c28a90f508be40e2287c8270fbe1e9c0e5853089bf20fca4744c584a2091c7f244a9a23e40046a384de872f06640cd9034872b1f143e585d2872300145118de71c650286b8e80a08133026424c4381832e066c87242c78dba0b1a19bcd131f662ba41358f8281430da405042899f5649ec25684a915bd08fe42382ac82b3440cad7916481af47dc84980f1204d028606b830f014203d406b823f16e635840ac81fb06da0e5c05c80c1232508fe05080d901ad056606b80a107c259ac06c8b7305520e5206cc7d32709035e1c882ab073e02840fd834902b2143c08a81172d1a035c24d8d6901b24a5c19b823f13be0a245d5433785560e7c3ec83cf116a3e6a06cc1fb022a0364a2a8a5f06c209fc1c084c50486199c3e44159872202840ac966b05560dc41e488dd066d0566050839113ae358415382ab073e07ec1f093cf098659ac1708eeb13be05641ae880b04823fe44338e590eed275e0fd88272e790e5e94b834906e20d7411e89df138e2e6c5db8b1517722eec1cc96131c790e46050839113ae03d405e80b71afa0e5a4ebc391060a02841cbc1fb02cd0e461a48397072209fc4ef8987153a2eac5cd8bb716f207a42568f64938f2f8c60d916e8acb261c58b8bc30d86)))) (q (q (ReplayFast.packedGroup 6 0xa5c35641cf86ca18bc08380b500520f2c7aa410783ee05a40a781cf22d25434042808113fe02d4014878f15820c5c50b8b5d0d56041a356c1072d7e4292355c2971c9d18be1b2816a8c4f3e04a9a461f8d5a10e22f9cc711b4232e2190d6bf2395041e34a82d106422b2c8e7409f8932027c0838c468b031f4c3c5457798760d2c63844bd962a2d443388b4e86cb02d4014862485a30b445d7435f816a07dc57c86aa865b00a425f430598e230ec1a68cbc83bf336c63e834d1889046690c8d6b21a5041e2c08452816b07dc08380b500fa020446d40bb81c60d7a05ac1f7020e577c05d80b523263ec40a783052a862b440b58631061e27ea083c1f7005204640ef83df02a6166c25e8081010a0cb434a8106865b054c1b28bd517b1041e08c84bd020e077c0a981f707be166c1ae808103ee2f641058085063a07dc72a8f67065a3cba25ece7503bf046425e808103be03d40fb8577016e2f6225ec119016e077c07a80bd03ee464a0efc1df023207dc01480b7017a0a940b5808516fe2f64313861e83bf046405b80a5060a07dc04484bd02c2041c0ef830f076614cc47b8ff50a5d12f61b6837103ee046405e80b70052464c10588bd13be27721c0c5f30b020e0208cc1f70aee292c2bb81f727c615dc08c942b010203d418281f7005205a40a781551afa18bc39e874f0e9a4c6cac984bc8c5f2ce418a96790c5e0c1a051c4b3014504662bb830503ee00a4aef80810232133443b8d61116e0a9c3d28169029e028c2598b64823315dc0fb8a4b0231187e30f86910f590466aef808110f615dc18281f70052046415388b503be4a8c0a78f15116e12fc7248bd90896028a45ac1d902d121ee0e7857710f50926124918c8aef0c14227c02900310cde2bb844e859f1e5c1678e93291104560148115022d0c1645a8305066e55bc30d81f712a345a40b4814f15811d9e6c294270ece4d4a45ac8b503ee0c140b68151029e254474f48b583ee4214182c305017e26d404081f7060a01f445a49b5860a577c05a80bb03ee464c4a8c61f25790456b2c8114860b5b840fb8167029e254407a81511d3e0c124a8c1f72dc2059c0a8814f09ee00a41b8836d06d226d45cc8e9f117a27bc4a849b586d20db41cf81f72dc2059c0a8814f282600a45cc8e9f0236009c4f789e7136a276424d86c3283d2e66b7095de813b077c097809c972f337c5cb9159048e46625cbc25f04a6444219bc64f257a55bcaef40f381e60cda069c0d32b5613d25c2d03d20b240bc6a0905287df0fbc8f14b419906448431e91e6868f47a46f3912e82af0f7c0f08b3902ae0d1a59fc22d29b12b3e5679058967b2d0459f8551167927264d9876d13912cae5958db68a0b141490b4b2d9ede2cb46b8492b867a3cfa133cec304ce24aa37ecb851c521bf25c2d1f9224e098c8e54a1b943631321e2c6b9078a1f542b24aa196322efc4f08aa0928f22344a34a918f961f14359864b15223cfc38b8f8e96e70fa41214aa3901e1eea11fd30f047d28160f493f101f513be1f48f78870308f4a7c9343154503ce1c084ee81af035c50280f2867b0cf45484b5b83f21592596c71d1ef12cae6808f6a962f149cb064a93909a002403b4a8d8c7a33ac33c458f9a32379c8989107227e163c8a148b99e92436239cc7390f8a1f2c7c7478b8d661f3c3c546858d0a22e2054c4ff015103a607496d295131d94b0b4271ab6609c253dc20b2029027604e8d4294db00a46844a67956a31920c4c0650311297e36b8f9094b31a847c34a31956a28c23e8c20d0fa1294600f802914a1279e00f802913cd28b63d38dba942f18c450b407b8c6201ea514c4f71a0522e641588b8867b083c19e472f956a1cba0c5c7b303150bbe0f182ee876f0edc7e44a2187ae2a4a251c0f51f91109651492ac87eb5b84aa1426f884a09bc25143f387ea44341f943819f6609ac1c08e7920f109be257826e872f0e5c6e44a0581f203dc7dd49f7904e16f491d49b996b63c94573499d9d424ac23fed38d19c51d963f78b968e634eb43954721ad521dd43bc926e8d1f054c3b28cf288b743d422d90388cc70054b3b41378e4204dc3fe40c39f8a4ac44dc80c28acb0dc4089c0192dc2198c153836d003219341a4835d07963d845b383c9173233fc35086250d1e183c00f864d28264d449588113047a277c39888971a961592398d5bd0c9a13240fd954302ce1db40a784e325c5198e00c96e106da1a54398866306da006432689df0c4a18cc15686a50d7a13342e6941505c2417485e91d9032a2c52398c0190c9a18cc4ce8e0e8cc70d741b68625043622c418c89f700c237b4ab189cd0cc635841dd85e90e6127de1ae821b1162007c4fb82a928263664ad982ca93ef0d7400c864d055a2dac94c829500220054ae88240938f4a145d38fe6933b281420c4991a5663fa464947fd9fb6385444b46efa3f61ee48fb41d5a17a47ec89391f903aa45aa1cbc39714f51b360fd954281e74024079905e8c4b502400c4189858208ea09cc22f1e050436781824280335c745fb8018814335644ee4021ada638f200cc139021a0c2c187864b01420db41ae802100323584b4495931bda1a9489d92b7055a043c05f92971a6904e61b680a10846043418780f50c960d741b88163004200646b096892b2637b43528a31055a261c05280430186) (q (ReplayFast.packedGroup 6 0x1ae41ae8349003e108c0fd81611ad2180404c8309054e0f241d980d30bae04cc4a480b91ef2166487580f282674bc417e95630f2a296415790eb064a04ccb3382dd15b104ce14d85a31a8a32f205cc01f129202e46c280f321d604d44f98a6081e727843548cbc81a7180435b86b1003e14bc54185bb07020d944a48d7101a5026637d81fb0c0212dc35b86b10de61ae4b708107063226cc1568f7919fa02642eb80b91b0a13c426e943b0fee179c099858a81733dbc3e08a14813314bcb5b85bb2b2a3a2c27a4025804a126c04c80f309820db415493cf2aa2006435c830f06920d741b4935101722e7c19640b9803e0cb406080b9034e464a196d5b32e12276a079c0250132554400c86750df61ae4154864b01e50b2e60882d715c903ceb1e836d01e506264b08c0681e70dc4052875125ea56cc1ae941303f60b2c9e8860113be16ec783409986da0094325818909921ae437d86750de61ac400f8f7901e602641b896f3061e1324156801f1ef21bec35c84c10c96126c1a487510a560d741b489db13be271c1f4857b1a7d026604c830f2919026618782ad09820c2c2ec85d50a461d241ba832d04fe08c404c432d8baa130400f835d1ede465c4ef89c70aea0fa2079c025061e062426484c10c960c2c24d81bf16da21bc1b696f3055a1ac435c86df0692007c1b4835d1ede276c4ef80f3138e4a1459e8dab06590626012864b0312006435c86fb0cea1bcc3588347071f0c3c7058b111c0a49cc0fa84450f061d421a3d63d061e0ab4024830b003e0dc41b681fb086a464c3a8860100360a5c27b8523149e277c19cc3990b1d06d65d58b93162a2a743658bba8313192c18781bf1c561d3470781578df64e0a05acb5302362d0a012c36d016a18cc00c86fb05561bcc4d983190552055c72b802503121302012c9c7279e378411d801d00490626a0981fb27a210720abc0b50c66006437982a905921bec15589b3003e1ac435b863506321e240c484c11f6e28a40da8347163a0ce40ab434786d227820c4c0190df61adc35889df0de626cc31a86b906320d24b1e8189158a28bc9a1879506ca2bd419285f51ff9062637986fb28264d440fd84351f422cd41cd412f87ae0f4c618410786320ab40838189025d0c966918bbf17422c641928bce847b297c7c64107936613bc15683191366395c1c78306816b0d741b680b5250a504c1b4837109360d2400f85650df61bcc35886b711660d1c210801f0d6e4a1435888b30d724d44a0982a707920ecc9e882cb070208f452d801d0c4607ec9b990eb13c20524083442186320ab44e483e9071e0d947d081fb0c290d1e37986fb256a2dac00a942127a2179c5fa41b593be0d1c7f7849c816b504c1b6836906e20d7400f85650d721bec37986b10d6e4aec21082a707920ecc4ef81b5009202d445991970df6007c25b81fb1f2a18046e2858d1c7615bc8758aa0816b1bcc37d80b51fbe10d69a881fb001e10d20dac9df28264aec37986fb003e4ad4a048011098a22cc0da44c593be007c21a84c1232e12a62188a88886b12dc0fd9543086910861b4856528264aec35b86b10d724d441b6837106ba274c15689df08420e6448184a888431bcc37d89b306324d444e9801f256a198c1c78d71036b502437d9197096e07ec30085bb1766240c1cc8b9b17762eac0da8bac816b14bc1b280b503c10e0654184ef06cb14cc52c852e86bf2b5c5618ac715ca289c56a429fa3e647c43b8829e867f418c81e906120b21dc477f877c86770cec11e432d843a266c16e869a85472b1c1d38ae4833b078c055819c8133357caf5809905450ca63cd8a2085a3271c1c08a5a853f46e48928d0b21750a6e90291f1218644b46bb91a083ff244c268411b8b6a16745a540dd83fe037425c811a8507202494c424f8c9a00620fbcb5118f6333453b8cda839f0a84015410794e617ca05ac53d0cca1c643b640a389ce00aa050c6951a5a0a0c32285cb1bf23e042f44085898a3fda03ec07d014607dc014862f010a0a0c1b290870103053c0b4407d814207dc051862f00fa02041b282af004e2f6401182af004e3a7c99d40a186ca18bc042808103ee02d43c780a117b2028c042878f0142008c84340b58c5e02d4a5c862f010202141b280292a1a02d40fb810701422f64011816922d20554ab196bf1f4642945d78c0505a2280461d410786ca041a085c33f1a5e50a2083c0a3016a07dc0b4814f02aa0ca484340a3820e1fd440180b503ee00a4051810b010a1a5469681cf0f0a191c921948f049e15347788600839f021401486950fea200cb8e878c82db22c45398b708217041c0fb81d906ca05b2083c0290c5e021408580a30d2a100414181cf092a041a0e7c15506be3a62083c62f021607dc1b2808100520214051828317b234b42008695021e041c323877b0f0259040f08743039e1ed4b85832d09c65d220e7c3b305360ab2083c62f010a00a4051836506360f2c6fc40a386ca07dc3d0862f06ca028c05a8d8509721e5c0428f670a99028e1b281f70f4218bc0408365016a07dc0b49169029e028c210861b0c9e2b02051c36503ee05a40a791690c5e043c042808113fe041c0e794b51e06558c7b38c1d13ba1cdc5ec819f053e028a0e7c36503ee05a40a780b50c5e041c7d191692a1a043c04280810052073c07a82ad17b2) (ReplayFast.packedGroup 6 0x3f6422e822319aa2b945dd8cb318fa20846d080cd04c21a5a111c22318ee31bc56381eb10263a32111c3a31f9d026e03380b90d62035c06780d305b21ae437c86f70de21914014801f01362c2c11191d9194a31b41d18c550d0a22cc629409b81721be437b86f10c8a00a400f809a85b31ac435c80b90df21bdc37886450052007c1cf82a705560b6404dc497092207240eb809b137211fc70e8f8d1ff219fc62942d98f2a2c2c82e912723c6467c321808b0446329464f93a703c1088e4338dd71ff1033e0148645019e05aca098a9912064aec1b89394819f2a6437886f90052294c35c8645120626f4a798b0b0446033c4a48287054e0a54383821d036a460c123914084471bdc3788223151e4aea111c6450cbe0b649ca4191854e1c1a0aecae315b6154456f40678df2294c03340d78dee1914014801f044614c46ff869280cf1914014959100ce007c35884df0c8a4a6400880292b22019c37c86f1282605ac24b8b0b019e02141b89196819f197c598972f26f65caa05cc029019e1be437b81cb257207741f083db0de202e424b8b0b12063b1a05cc0b9019e125403340b98d7200a406786f90dee072c95c81d910061bc400f8a69143e151c7bc84db2c5e139424585cf01723b1c767851d0bde32e2067c1d903960eaa033c65d0c8a1a4c37c86f70de200a400f8f790d721ac40338fe9091605ac1a480d7086612d47c681910a6e033a06bc3490c8a1a4c94e80d7019f0f6c0e588b11446033c48192b917c62a745da837b0721035e3c2875b0c8a007c17b859908fe3e340ae963703ae225c6f08ce109f214a465c8cbf15b232642d480d6891719743229299281200446f284392c5e075c0ec848b112d019e1f0806701c61664640452f80125b0a295c25d2ce913d63c2869489df14440cc814089cf19040198261042913766258f7a898b01f4aa644c19fd212fe15484ba888b01f45714375850a111417482e50dbe0dd2222c2af133110fe029974c886b09dc210c061083b010c04343a58c7a09947228c2e871f18f47229328871b00a454f4381951e0b321bac3e30ac90d662b78d3e868f14541788339a5860502196cd710c3d07ce3cd83a5274d07c6b7681b082db208c7048dee817f02fc35c83cf01ea1aec359816d0fa61f2c3e281af2e4a2bf42e9865b188e072c0d641af8e662aba0b6c1d302da03040d7804883a70cb4a0441af817e0f3c13c831a82db0f3c94d802d063502fe35c93ed067206bc05f86bb005a0aa40f9964109920a242b682c9130e3b1c0b641af8c8a1ae434a83390d724fb401681af2c821324144816d01723b1a0d7c3cf01ea1acc7c08339005a208c35c81f10f1a208c07a87d30f8a05bc0d781d30a610cfe0e98ce686734f249e085cc865b18cc2e640fb83d203ea167c2cf174d01ae0eb806a864b00a40104319904a191c3e286af0de2269c75c42fd8db64acc69f92b080b3087402c892f154d019ea6c8066810b021498842d984164df43b0892a85a317fc300883109850aee14f884b09850a7e76e84be853709dca6c426d81061b7211fd6e10031078601d867328e5069e68f928a83470b6472d861c82f736b42348f08815f00e4ac280ae82db1a5435d86910cb6208c0f087c50f19021e03e808682b319141369724829319746c54133885635ca098c5bb09b241fc30087f72b01041e9b9813102d103ce345861501a71be4529409fab6a3f44121405d99422b542538c968043005437c971c802b005401086331749008600a95c3004200b400a83e107b6126c1a4836d00ba22c410d83e107b6357404f84230b1a277c48196808043006425b801509360db401040b987c20f6c481409f9162086c1ee81cb03a6357415681af08460a1c4ef81b480430f841ed802100bb0c24187890302d9008600288b104360f7c1f083db1aba0ab4211828713be2eb45bc890317c60aec22f8da6802b008437c84c900421be400c84a525364f2441383cb002a1d342e3856506b2034a010c0250132008426484c10de61ac4021836d02c60584043954d00be2dd402e94748043009401083710c960c2c18796e101320d7400f8019005a130437d86f30d6219d46728f790172039ca6c87af15e64a1404f899e81730d741b681630846558c3fe8c4914be0dd4724809d802a00740434021804a5b84010802d8d720062010c0252dc2006437986fb06ba00841e481ef02f653f405c4021804a5b8400c83710df60264260835d09360da41b6816300420c2415383b3279e0b444818a73005a14cc58d8149172d00b653985d51f7e1bd4516942f053e465c61e8b8d08be168a010c02502c2058c1b683692dc200641b8809906ba108c37986fb0dbe1304b70849b003e0ab40838319136653641c6809d1ef2017c2428a5f005a28a4079833f02b2008415180ab166503ce5228fcb232d034e3d1831881330094b7080190df60264021836d03f60584300805f03462dd204cc0252dc200641b8963d096e1adc35886f30df61ae424d801f01320c3c18586750ea20e3c11f82ad1ef213dc143836d03f618042dd85230ece03cc19c80e901a6349410e40d39cfe3f2c5c68b8501a656bc78240f383f618041ae82fd2ac6349446040d3968a2d2c5918b3b152a10fc16b82ba81330db404c40b98bce0c6204cc0252dc200641b8963d096e1adc35886f30df6))) (q (ReplayFast.packedGroup 6 0x6c41cb8b4288fb00641278633077a07f615686a520321af208ac3bd005207f4998883515de0064127823f257a045222dc06729350e3631980188717099431e867886eb0dd440c881b18ed0dd6669882118f50ba663b84af18f10926124914c84ff09fc8ab863b229509fe31e864324b5021e0218aff010d09ce021836d010d092e021827d010d0786a6c866929e503e601b841311ce21b407c81e0827f00dc02a819501f3002c09f40f7862e0e2caca40d7ab5215bc3148dfb09e63f0c21540b1816243bc85380410c8609cc10a888b11ca0a3427b96c101f243e406b910101ee006486b888512a638943c790eb0ef2283c5dc93632af2122c142865121e2202c08784f91cf503e606b910101ee02c400c90d721de429c0208643218a09cc10a888512a61b8c3bc867a81af02c487790a70c86431413980d71fa6092c87c80f91c9509ce85390c504ba097c29440b1816203dc712807d04e643e414494bf08a25d02139c0b10497035c1258fd284ab4c0c2c2411780fa09c2058c0b12dc23f4a068c0d126e20952058d0c5016218cc81c40b1a20200bc0788273022e43d404680b110aa222c61790a684e7440432680f1014a045c87a845b08c243e487f827321e25024b9890a709ee43ec78c847d09b6220c00486692e761e5c8088913091214d457b870109a509ce0788272822f440407880a5022e375487882739072429a08bc07101ee43e408b86e315c103de86280f704e63f4c13584c081ef09fc81c82731fa6019c853863321de03dc17496c084ff09cc1ba838d00ce09fa1bac375071b429c1c684c180ce44021c6c2731fa64314078838d005219b474b82e985d243e21bac2731fa6431401486df00ce440485383a5185e43c444388ad01e20dd21e8ce451e3109ce13983d12dc243ba1e8c3d12d82429a1e8c0d722021394853427380525b84877852d04e643c41228063270255341e8851c84e7035c88090a70c7a00a4206852d21e2018c9c083d12072010c139954c87a300a400f846521f21bec2604273a14e010406b91010dbe085c442895307a219ec85782730ef2435a296d0a721de035c88086df134a4312295c097003e010c1388d7d136d1306712846908be43fc87a88a10d4612046eb832c85d34314880825f0dbe0e9461784db21e2221c45684c11baa18cc87a903908c203c487f82e92e620abc80844c180e200a48778e1921ea117c81c84c1002a0a12119c061010d03de01482332072119407b8ad484671ac435b86df14a200a415490a7218a190c02082331fa603e4295825d1e862a740298215215e019c8788887115a0dd2119c041218a035c021910104be1374b6086510ca6195422b863521e242bc87a84c113ae025c13982328a533f4c06b910089cb097c86244df937a021a06bc0d7214d0ff64818efd05c1035eac890ef09be43e471284e507fa11942318457207243fc87a86a31bc215d406b80a087fb43141fe84e52b2243bc26f805729e61b1cb1996c081ef03dc862451d808640e21fed59121de137c87c851d07fa43d228ed0c509be43e4ac890ef09ca147412390af0cbe019c037451dad821194b0a903889cb564487790c504ee42bc4488883252a226c122807d003e3894033851d20720aa485982b10806081c87890f52dbe197435184e48a3b09dcac890ef218a42bc448888b10aa09e426f90f9150242cc153831a89bf137cac890ee89cb19140ac86bc89bf139413c86f900fa137c878849509f31e9426444df89ca429c8628277215e2244441883b0df2137a272d0c50df21a5403e81f905c1137e03e84c9098611c469490af20e64bfc58044dba15e12d631e86c4894b1204b0a424b8c8a1be41028019107e42bc8538051049612940759672894b193471286f9094a10642648201915e08042b2449189ee5022245c6a30ade3f84b58802309e617ac30d87cf0df6564a23fc47f0b6a16a45a6447f9c06335211ec23d1ae111463228afd0d1a3bb46b04069843622c4ad9806500d226da219cb3b05ae2c8a1dfc76314250eae7dc901b08be40820c6cd3f03190e56b0f8ee50d190e461a8834b189d0deeaec95dd182d0c66325831907290cee41893be85ef01f400f8d9885b3145428690c084470f249c640f39962331a069c7f70fde0fa419d40cf968631541d08c6c817301f426440678df2294c37886f70df2019c014801f077e1ac406782790c8a088c05c92990916004c2289413092d02e637880b90dee1be40338029003e0efc0698a8301e5088e03380cf05b21bc437b80b90df200a400f83bf0b321ae413c86810c8a088c17b935112950bde2ea82f70c665a5a17bca830b9d088e37886f701721be40338029003e0efc2c3859901a6088a16cc0670df21bc405c86f70052007c1df82a71365088e29680f2813f1e5ca79809e81a71ac437886f701721be40338029003e0efc2cc86451edd033e37c806701721bc437b8029003e0efc2c38477062d026e7af854280cf02e437c86f70de21914014801f0d62035c3fb80670cba3de47c6859926a612d2033c067077a1bdc9d74067819e02e435880d70d72019c37c86f70de21914014801f01a60b6404d82a90446125c248890d03ae378470e847f0f663e3433f82f723b2474c8ed846318a50bde24b81c9043a0304488866084470294585930f23c64764893919f23da) (q (ReplayFast.packedGroup 6 0x847988c11050a16ac05583a700e21a5c0de8c4c82ff06cc0dd82d72d32240c79081cd09360624b4d81ed26ae206c00f83c90d72304435b806700423cc413e85a90bee25044b5856b17ce05fc20883e90f2a10241fb41bb83760f24481801f06da3a3c0f7808308dd06ee0dd8ac32d32240c79081cd093606cc0c4969b152a1ae40f98ae483775a644818f21039a126c0dd8a950d7206cc0c4969b15ca0a8c2d6892f0692102c4c041bb83660624b4d83b32d32240c79081cd093607b400f817f076a0be400a86b91ef209f47988ae507d21e54793818b8e4a0c6a0c4c1b326ae206cb4c89031e420f4c4188f31039a126c25b82df03762ac456b8a950bc61b249f68ae503162b7496c87990b3a241cae981b10fd62b0c0c48abe83770b7cb4c89031e4220c40e684b703660b5c59193ed182206ec5f383b50576078217cc6870d02104216fd69912063c8441881cd096e126c0d982df05f20b5c35c8c1085f35a644818f211062073424d84b705be1ae457242df9e6206cc0c582df15622b5c4828adc85bf16d41d382d7180625e460442bf80e23a3a0f8c35b081506ce563969912060be479081b3039a20c463b81eb26ae1ae463e880f17e6032c0338f31060209f425585a9050a086c39085f700e21c9449f8a570d2e3c9c98c8b3b014a1f941e482be839b019c37f41b3ad3206cc35c8c7c8367126c17c935717e60f644819699101e06cc63b818b096e3cc463a8c6f0bbe1e642ce86c925b2574c4838c5103621fac61881898eaa0d6cad3818883670be49ab880f0936240c5f98ac70196007c0d983c906da05f474789bb0b1a01c4052869683670be49ab880f12062fcc56380cb2d322cec03380211e620a140388a56802b005437f418bad323cc4418818b073e0f241d981f1158e2cec62885b503661e6c43a897f05f24d5c0e682d518e1062e0f8969912060b7c9ab880f1e622b1c180818b03c62bd459d430186da240a0c5cac71e4220c40c580a506023144a8f96af16750c061548d52831720c493982ad0d6e1ac40338b3b050e1bfc13e86cb096e31440c587b307d10be6481969905bf007c14e41f1ad3220c40f882d583f6589a0f8c01f2d32240c0f8829d878e0dfa0f8d699106207ec300858d0fbe5abc9ab81f105ae10cc6028c110e4e06ec69c8be7069a46145ee41f1a6ae206cb4c883103f618042c687df124e5abc4818ab115b22a5456b8ae50e4e178c364836d1a7226041a291851fae2b0cadb81888377240c79883a30f364d5c40d81e905ae0db40f88bdd0eae0d34b4188d9037621d417681b316460f2418841f18f6e07c41ea8b2283e3570497a81e194fe10120d8c3d7101e1d5c3f5416d849e1af204fc6b90d76045463681b102da027c0f080bf0ada033c1cb894d10a1078651b86bb0d661ae408a8c6d036205b404f8dbf19422eac16f8ca318361a541a891ce83631ae40f8801882db045463686b9194206c408a8c6d053a2d0c0f286b91942207c1f688d712be0b540b696230d82078464b416d879619b408a8a370d721aec35991c305f22eac60d816d17510be612281f1187d078624d86b9194228dc35986bf0d861b8460083e103c24f3c0ac82a723b90b560f29445268a1f9435f86c118020eec64b8c55279e0a1c417429d822a31b435c8ca127da0f3c03e8ad509920a2417191d8813f045463686b91942027c0d8c2e301b701f456a409f8d72036c9f6807d013d036e35c81f100320e7c06d8245022a28dc35d86b3019e0a741898def05f23d3450c40db822a31b435c866d017e2d0c0f280db07e60b541b183490361036e08a8c6d0d72328451b86bb0d66599417183e115aa036c3d7862314da056216ac11518da02fc5a181e50cda1ae465083f305aa30020d8c0bf048a045451b839f019e1ea4b3c81b104f629ec32f831306023f220d8c0bf00fa5aac0d843f3822a31b405f8b4303ca19b435c8ca1146e1acc1f08397245e1afc3608159192e197ca6c4397822a11ec067436398da3284600966513d50a765d58a7b04f907c608a86b90d760f2c20c874d063601f42b241b197561aec1e5836d036238b420c41b197561ae41b681f1022a31b46508ad505c60f2c1b18c3f022a1ae46508ad517560db4067847b180206c424d829c83e30f2c0f84363822a31b435c8ca115aa0b8c567429d814a027c1b6839f053a0d8c0fa87fc86c70e7c08a8e7f14f60c6a14ec115013e02941b6829d104e4fb406786bb07ba1ea413e94bf0ba50a761cf811518da32941d18c5504fa0ab414e8a3c8363032c08a8c6d05c607a440f94e5114a258c10d885f020601c413d409f86da04546368ca115aa0b8c0f4881f048a327c14484c9013e300406586c306c6539445289c51faa02944b1839f10be0e5c08191e30a1a54ea04fc11518da0b8c8e58c9f03d2207c12282af013e53648b58c972692494c6988d93014a258c1cf805b0806217c1cb8895264e213498f8076813f327c08a8c6d05c608b47a6809f192e4d245328d310b1a0e7c0cd817d1685027e1178231045a28dc36d80e7013e1d7c4029139166504561de89b1022a2b541de8ca108fa4d0464f8289099207ac40e84c10362029415493b507e630020d8c58d036113069a08c9f103a07ac6118941128625ac4af94e5180252647a7882918aa2d0c64a8ca4872f06c40df831a8363) (ReplayFast.packedGroup 6 0x2bbc89d817e82cf01f40b390d902cb030c08a816482cf126c06190b710c618ccb7089cf15a9036e3199033018642dcb708fc701e2036a0b2c0c3216e2b5463682dd019d04a603e8288819f5b0485040c382523f1cb7090d9019e030c871846908ba118c81990dd21be043c6f0827115ea1322061c001019e030c3db81291f8e5b8486c87d30f8e1f3c05886bb02ca14c42e980a12142128c3b7824500821c04394416582523f1cb7080c3005a431c3e980b1019e42dc07a90e50b021dcc0b290df0dc6335a0b2c1291f8e5b84061802d218e1f4c05890e50ee642dc134816506fa436c3298a8d2141059600080f502523f1cb7080c3005a16043e9831517b61acc35d87cf0f8e033c85b85e9145e35c423b876d0cce124c0bf40cf8d72030e0948fc72dc2436485b80cf21c611a422e84632066437486f80430552025c6f086a7021e030cb558af5099251f40bf40cfa14204a47e396e121b2033c0b2903311721194351874121bd059600081291f8e01f4b7090d9216e10d415490ab2162091c44882b11106226c94a82070806437486d9615091a14aa067c1291f8e5b8485b90e502ca1b7c37180191ac221dc86f80cf0552043c2619541279e05fa067d0b704be04a47e396e101ea22e425980cf0161059687281291f8e5b8485b8165216e436412f92d1110a254c7a2867b1ffa39bc3b7864b2b35059687290d909ee3d12094d0b700e204a4326863321423ed412e82ad02ca551c36f816721c606fc05880670c8243944d7821482cf04a431982ad0c9a0594aa386df0d4a4284819846708c2437c86e87411baa43941d290da82cb04a4326841902ce438c3a6816482cf1ae40948633055a01f432684190b82171c69f84c90821059635c81290c6601f4819846708c2437c86e84c913ee0632094d0d9216e428412e92d11bce04a444184f71ffa39bc28682a91136192c0dd90b12b3607e40bf82af279e081cb0a90dc825342dc86c90a125a2222c4269033055a22e40788465087e211c86f848121b5033e00090d92d82379c45c84f70a0e122c870408980fe0592039d55912ee23146c6831680ab01fc0418186809708bc16340058c7a4cca000c04b116238cc000824d00aa3b52000cd8f1d5e001476c830f1d62001476c80011c6637a46c78eaf06163ab401e80891daa085c445886b0c7a0494b6184ef00e63b3c7428da6811300040ec81cb2b22059a002ce331bd2190428b80051daa01544b383bf1d96565c75681252afd01560009591144500167198de9007a22c4126821711120efc4ac8ecb2b7e565c75640018112001401d80011162012c02a8eaf04ae38cc10b888512a604a202ac44f000219b440387f5002a0062025c3e107b605fa000c00507ba0f84000804b019e2e946e8845f00aa3dda067c089174a01f40258001000a0f740ee880307c20ab420495eb0d4a19140338f7115563bc426484c32a6a0e5202ad5eb0559012e000804b019e0c7c1f083dd1d5257ac7bb8ba51ba2023478e80051162387c02a88551116224473340cf80023ac41ee83db019e2e9419f404b850e00040254073886637a2000c00100e605ec18fc3e107b601f4033837a856b01fc041802a82f701cc0008089014a01f4002845f11620f7c1f083db0c8a102415a8067157a0c7c0bd8c1f1e010ad6044807d000a117c40182b51a922aac77487d90df20c346b084c92a6a5c9215ac6a30c8a019c7b0407380020ad4044800508ca3b1c37c8072856b37a40028e3308de56c2039c00508d2117c7678ebf0fb221ca000c8b1000a3b547338891111621ac441811d048e387c044803b07920f2c0398fad0a3e0a9c75482b1000215fa039c8b11daa399c1238d4d04360f7c1ed8725061a0c3c779827d1e16049418f82f300e60bd45878b89171e0ad4385819707ce5882128c0530cae094471c405995da016223ec19520b911be28a80048867065475844119ce2437a204c06700310fce0148ad4857b1b0c15e42418c465704120438b8716430c033909d2dc23f040198de9037e02c49e4973108a213dc85f876f1b9d0e2e1c581bf01610e2e3b896e1092242747e08c2f110a254c1c586111112256431e872c8467011411943d99552243a1ebc03d12ce55fc549888a84c30984abf43d5a58222244b942df87aa01f417390971f4615c416f81c90bf6132414f86cf1516126216fc1550b360b7a1eac5f90f9a17621e3c25d078359d40048974877f222c01e8e808777019c4ca43b58c764c82167c0e7059d0e5e1058738857718c415d437f87c605fa1b1c07d17f901ae3ff806a81c30384b85418383060f02127c6b7049d0d1612086230416185c4ce823a8603082c2f242f9916e162203dc7ab00f50b7e03e8b9085972aec61e420f9eea2e3209bc20f026d0aee31183be8547209435a429d841a2df20f3c4ad094232ba0bfc07d02fd0786b3d828483771f543e990e283671d743c84189905a1e445928a6282ff007cb4c8903053a06ccb4c8903003e019c0bf81bb05ae062459141bbad3205fc4818067003e2a540c4c3c906da07bcb21846e82ff06ccb4c817f104a0b2c798890300ce0624b4d9357103606ec1d3836d2cd601c4b708a1b1302079c2a987251b8506eeb4c89030d621adc00f868e82ff06cc0dd82d702fe2c8cb4c89031e42073424d81892d364d5c40d86b900ce))))) (q (q (q (ReplayFast.packedGroup 6 0x4245423d800208f218cc001063110ce0008450885700044d1432d80020cb204dc00101350266000809882b300040ac441d8002187a099c0010265028600080a088230004271440980023dba1fec00109d90a8e00082a287cf00045af43e180021f221efc0010e690f760008d7087b7000467243c380020f0a1d2c00115050e760008a4086fb0004506437b800228aa1b1c00114b50d1e00089ac867f00043e0433980021dda007c001001d0c7e0008674862b000430642fd8002166a166c0010b310b2e0008586858f000452142c5800214c2138c00108ed09be000847484db000421542278002089a135d4ed09b25b6a12bc0630839094e021816a845f5a045dd8bab0b522ed210cce771735083e76f859083b3004c0118138827f004c0ec40a3827e0db4051417b8d621adc3688ab5052a50844a481d1046218d410c871b073903e639d874b0c69028e0bd813f0146037e0338284814703e455a813f0146037c0bd806703ae020c13e823103a201fcaab8f788147000409f80f902f6019c13e82310da22ad49e880a310623de41538f16814703e455a813f02f64f4435283bb00ce09f41078f1b027e03e4118808300fe2ad462981550a924d4ca1382fd2566112c051420f82f603e49e88ab50d4a0eec37d8c53000203e455a813f02f64f44352806704fa08c436886b71659077600081ef132507660118436839707ec48541bb956a0ecc23d829510ee3584150818309761c7c015831b010627c445441a187965af209cc1391591052e0a5822d0ffe09ec166856304d9036e74783c901b505ee03e8bf711b904fe09f807d17ee291a09fca99005204fa0b3c15310d105962d685da827f2e545d5413583f645a207ccbf702fd03a641882d481b7020c08a408f80521adc358882b00ce007c3c440698d9e0732012c001006e091406d91f1004a479ca70845d240201a420e808e804b5b8467a80012dc2009206dc00101b6479cb70808e81b744b401b824501b60184351840d0416108c04e871120c211a49008fe123fa56ba06dc001011f009467a405f80020114ab794b90846017c30c864f08a634cc4fe403793be00dc06d808f2dc2479a047c24513be01f4211808f01d22e5c15582cb08d2036c641817b0a2a00dc896803d082e239c42b80f923420b2c583920881d305ec28a80db006e44b4ad8800113be091403e8f67081a108c04782ab059600dc0b0816301b61194a7081dd2dd1023e4ef817b01b600dc896807d01d20d1c0c781952d560b2a01bcf6700fa023c1658165041e00dc23281ba806f05947b380db02f6023c1658135041e2d0401b841511ce223442b886d027e549c0e5830f034225cc881865502cd072e7b38771061e068209ac17b13be13dc28b8515034255b4107408f82f6023c28b85150a2206841078e85172d023e07c89df0086091403e954d01b618cc5a08f67041e05ec01f841511ce223446f883b026a0bc488191231a5211c4b0a9125011e06ee01096e8826b4574126911681f30aa47b3817b026a068428b80db059603e48968bf5061203a40c3c1950672282207cc135034218e40bd82cb006e3d9c3b8850b0a2e01f406d80212dd22fd418480e9030e06540a0886525822484444855d0ab228242f7853501f244a20d0c0db225e38449024187859605ec0748195026a036c107896514e614ea09ac17b026a00f40c3413d808a131209ac9df01b63d9c09a862b027a44b40e581bb01d205ec15482cb032a5b840d0820e839719bc1ae84e0830f277c06d81872dc22d020c3c1bb01d205ec4ef92d7111621ac47284ef172e165c0bd820f0a2a0a3209ec1bb01d23d9c0bd80db220645bc01e863d25ae222c435813d024a0c2c8af413d82f6036c881803d09de050c09e8b970a2a403c7429164826b06ec12289df026a061c4de83630395061e4ef8f6702f62e5c28894d902c601f400f87f10da2180458484c704a504d60008f67061653644ef807d003e076436882c5133e08bc58489df02f6083c28a80db16821fc4129837d026a061a129c07d2dd2527c137422f8b2e277a0e5c2cd039603a20ecc9df137a0b3412281bb01d20d8c0e5c9df02f6083c28a80db16824e4429d811f032a1b7402182ca83770c3c7b34187a01625b49c8417b81b6358c861411580fa007c50e40db81b6083c12289df1e5a0da4022818681b7072c06d85130a2a02c206dc17b215a036c4ef80431e5a09140dd40db8002277c79681cb081a2594122816102c601f416580db172e108c0ec95c7022a3f2c0eec6a31e5635a208ac115172907662328e2f15a9072e79683691e5a277c122807d0396061c170817f0086252495d829503b20f2470541d9861e03a4016821c839756944ef417b9e5a277c122825f04a605ec81d804303770da40c3c07d013a0ff20bdc25304be277c84d80a502f603a469e96e1041e18ec0d0417b84a6097c1349105213600dc0bd830f222905ee12f825313be091413491052136015c88586530a2e1dc40b2820f02cf1df436f801882cb5b844ef40f991c22e5a06dc469032e03e2067c0010c8e019c77887d32d4e358435082272e49030e06196e121b201f40b240c3818642dc7e3816721ca09ac06d80cf21b1059e0b390df0df21914061809f2a8e05ec86c93c1055905ee0b390df0df21914061809f0d7a42dc20681650032) (ReplayFast.packedGroup 6 0x391c01c825f042e220c442891312a63b8c79a82cd0c6a194479c4105814611a47d28f451cc502c63f1895d08d22752017c0190d6201a4051801b000a02c43f189d508be00ec3e1802f0ade368c3c9402f8052177c2ee8d3f089a4f3c36781cd106220cc581836d005d02a6002851313aa02a4058c325003102a603480050036144c4ea80b1014636d427b85e11df6041478983e5015202ac723807d04b6029c44388ad05d61b7c26485f907f62b343ba838715a502a600285131c8e001400d80690a263bec27b8db50162041478983e504b6029c44488c3119a02a41d4872706f20d4c18e81451e6a5654189414589fa0012082c9d50146163402387e70fc20e7c15387d91c8e3a6c01c825b014e220c4748e271e5211ac351843512021d0479a897d1e821c143df82de81630014289840e815b22340538e4681530f941d640a78c82096c9994099a5be39ca034c01b000a178c2ef85dd1b52278c71a806901323b4423084691d823adc35196e11baa50246b28ebb09ee37ac4b981971106222c41d893917d616e476b87b70e81026604c8eb7014e222c47285130519029e04c82f11d6d01a6320803900d23b4404c8eb705e2278c441888b11d2239422184171d8213dc28384351d990266b98838b12f63b32034c0691d6e502427b8deb028a25ca034c5192b61006e00282a900d2278c74a8e350036043c6b2803312de220c41d88e91c4e3b0425284711d75006e0348e35000a0aac4f182a91d2a006c319809909923adc76b82f10c8a220c4748e271d8237844fb959280d30aac00d82a90bc2177403e86330032029c43f887113aa24b4178825b110623a471387c32c2a4f3c0348b051ab62f5a034c63300320aac99f8068814f18cc00c82ab0992130c99f93cf00d31e9455b401b8552001400d86f900d23a5476b80998c6638d475b804112de220c41d88e91c4e3b042528e731d7501a6154801b00d20a7c9e7863301461bec37c86f3005202940dc87e10bc2177415586b70d621ae404c8d53014e2bec6338d371842547c16b8b692b423232053c029003e0f743b2823d1f1a19a40bf802928f656840e381c905ce152c1e18498813300a42ef85dd1606309416b82d3192250e45e94069803618cc37d86f90de600a400f80050bc6177c2f084b705561adc35886b9267e01a45788d0f190a52541ee82d705ba18dc60c8bc71a0e05ec1b240698d721ac435b82ab003612dc05186fb055202942f181b90fc217846a996af00d22d84631951f1a2d01a601495b30df61bcc00f83dd0eca3e340348669291d01a637c802902c202640b5401b803620c431989d5055221fc0028871008225bc44188e91c4e1f0c03496148037278c31989d5055221fc00285dd05561ae44388291008225bc44188e91c4e1f0cb0a8de10d9e4f3c6a9801b00ce515c202872280371ae4014801b131a00be0568ba305a62fea00dc45b2c29001600d8dd905523aac73686e50036376476d86331e8e00146c8864304ba118c9688f63110612944748e271ef9006e2338e6d020a3df435180051b221b94101801b1d5601f4ad68d3f1ec602a47a3864d005e029c41c8faf0df21d0426482a713ed02a60828f7d0dca006c75595ad1ec600146c8864308f1006e0828f7d000a3644372801b0c8a22847d78f632e9639ca00dc08b040604147be80051b2200bc7a38643091600146c886e51c320fe42408e910036379425a8fae805f04147be80051b2200bc37285e30bc2177495a94091baa004c00b80b109ee3d8c5738d6907fe014c054824b1f3e15f412a86511bfa2f7a125d75f024e2102054c6e51baa3d8c05880051b2217741ec80a91f3d04162ef824b1e8e502405884f71cda119c2308fa92e623e7cbaf8105122e3c7c47c82a708ed001617e86e508ea12347d780051efa5b847a38e6d00820aa47558e271db6251c47e42fd9bb200147be96e11e8e092e22f846682c3043c02f81fb2d560bf40b0824a891b197403e86f909921fecb9282791e7a54d2002ce6d08ea1b94b708f471c3202cc2528e911f5e3764126800511162394246828c88eb39b47b186e52dc23d1c2f185e108ea3ebc32286f90cfa3a4402d8657085e23cc44688911db511d67b196e11e8e39cc476883b11f2237c14684911efa11d47138dd905523aaa248d6e11e8e123627b86e50a1a13ec7cf84351f51122e7b1847988c63b6a23bce271d5511d63218a3888e3178c2f0975688df097410a446781463b6a231c0410bc6178412e8053042a2ffc21442478bc61784123900484e729bc34f873f2d4d0846138831683531dccaff8ef4820307a4080405f8506017c03e801914a620c437986f90029039603e801f010601fc0ee405f835207bc03e94b9008a1724a7d92f504220b443f8816105ee09cc03f80e500be1262139c1ef035252e42e4804500fa084400f827323010bde03e801f0912018c0ee41a9a6a207bc1e482f703510a0e0b583c91376010c08a421180fa007c0f785c925ea1e8410887ed0fe205ac0b4804302a2053c5ec8711280211e41688283150d114e392949488a3214c35c875d00dd113e0aa8868876f57041db444b80fa130a21fc74b0e761eba1bdc8112a3d0ce619c837a86331f5407a831885bf1dcc3944249985e00ccae240f3998e03cc124400180020b7a06bc00101ad10de000899e886b)) (q (ReplayFast.packedGroup 6 0x1f2c3d380ae825b030c00b8e01012e011c09685fb0bf2066c03e81851c0200145a181951e260c3c3d241858bc6177c00f81a901562d145a58185168d06a600f85e30bbe2b7456c8ad7030b13fc0c2833f1e69066e2f185df0b762d2c6558c9d097202ac56e412d8186005c70085df0bc21774664812d09ee13646888f34825b177400280171c02011c5a681950fae3c4a061c0171c02025c2f185df0bba030c096805f199232b452685c31972061600284ff1e6a1c542b7864b2c1a38542a78b82825b178c2ef812d0bf617e42df85c9195632dc243848909fe0f9c79a412d8bc6177c2ee8cc9195a0604095c489068d030e00b8097008e178c2ee8f3b018604ac65684811e52118464f412b802e3cec04b80470bc6177c0fa81ab030232ac2408c9d08c23ca2061c097000a178c2ef80c327da07d40d581d1030232ac25b82f88187177c2ee89e91991005e04b80050bc6177c2f085dd0c9e005c061858d025604b46648cad198629345e881810b0a38540d584311bb504b600b8f9d03ea06ac0c080050c9e177c2f08cc1083221bc82b92f48257005c2c68f9d000a177c2f08dd5025607d40d58181198221bc2a2412b9baa005c2c68f9d000a193c2ef85e10bba1064664812b1985030e00281bf0185026e04d87450881030e70d800510de061200bc017008d01ce1858df6802f0014327956f037e106494c886f09ee005c03981a91aae386c70b819b018604b41868df0825b178c2ef812d0442362448b8e0711f237547068461088506a60cb81859e1e3e4a039c005037e193c2f185df0bc217745a28b4d16922d2c03984311baa160a04bc047000a177c2ee89d513ca061404b895d032e2d342588b4a830b00140df96f2815f132426193ed09060f745a44047808e365a045c70f025a135a023c04711c6248c0578dcd011636d42f085dd0fe502b635183190e81011e0458db5008e13dc05641618c761052059c63b27865d7a045c04709ee0014292864f1b8e049cbaf891d10da55bc6a880310285011e0578dcd0fc6178c28881611b6a011c6e981451b723264653845d090236f2023c1611b6a02bc6e68511008e1fa42f181b903821f842ee80b300fa022c65c8ca715b206146c18cbb18e20b8c9ac40b3815e373428885e10bba32e43668cb481171f8c0598dbd1b3a11743c388e70ff6223404541619c560012057c005015e06fc6da40af8a2a02ba0a2c099264504163508226815f025c6da85e10bba155c49188e3015b0a346ce4097837e0012034c097012a01a2017c5e30bc217742ab891f124620ec471802e815324dc471878710e102362ef8c9c811709149684073aa0a1fbc098401b811a178c2ef84611266006a034ce9b1c4e3ca202dc0a313c500be2b084288037177c2ee84612ec1003613283d6800b001400d8069005e022c00686a31baa4ad40098d6915ce005ca04864d0bc201f41018d1b096e16ecac98d8313ee295455b400d805e001400d940909ee00346cb8d9d1b7a25cc441888b11d2244c4358e271dc636946e382a70a4236c42778dcc801b00bc0028069281213dc326956f001a35e470680731ca50036017800500d2502495a80a30c9a55bc230805b001a36042908d8680b703c40518461281213dc05480ad0a42386c02d8e62815b385c02d8e5c815302342f185df1dc6247448b886d111a23e471384470c1202a46ee825d266502a66cd89731c860a9c718408b8fc65024b7084f713ca2744438807381e2016e32083c6805f01a400d8005015200bc02d87e313aa18fc05687c30d4601cc4e580a301621914033843302c228f2039c05b0152006c3f189d5000a18fc05687c3005e24b403485df0cda1dcc05180b100e6022c3c940ad88be110c47a8f5a814f09f402b408b8ade1e3c66640739dc61c144898e6480b701cc0a2802f015201a402d8e3f1e8a3c3202dc07300d20514054805b1df239a202dc07300b601a4051845f08d2051401780a9000a178c2ee82690ee604148ad8e531cc639343518481089a1e3c68685bb1a3901ce0a2805b005e02a403480050fc23d0477d863904d21dcc05180ad073e0a9c7238e9b0072029c879808b11062224309861111362564147935b03521cac16d80af0b6a01ca056c00500d2016c0178efb028a3d04054801b0bc6177c78980ad1e76391c15680a721e6220c309870511d23cd41ac8f29011a111a056c5df0bba1ee40cd80ad127616e20a2c0690df219140178145038e2bf4346865f0d7a124c5ed817e838f051437c8645005e1af40b0c5e10bba208c1c3878d1f0203d400f968f14f90516034805b005e001435186a5028a3bec7948e9b1c4e02b447e41458df201a40548d2d048a028c351805b08be379c729405b803636d40b086f900b61a8c3528d2d1b7a369412281cc80b7006c03481610df219140a2802f00b61974b928a6f02b21af202dc01b00d202a40b086f90c8a05146da802f1b72083431386450bc6178434a868d048a194432f8d9f00b610bc0e388f2841b19142ef85e10bba332465c8cc304071d94a8241cd9c4e23f40e3c88d25a236720b0c01b015236d40178daf1ba601a41348f8b1b390516106820b004e36941588d9e820b322c739402f815201a400d8005049e006405186b1005e02c437986f90df604146da8dd31e8a3672082c029003e1b7c0828f410c72) (q (ReplayFast.packedGroup 6 0x17746778160801f005c0078e68802f00040018515005d003e0048063001e010c00080030a2a00142628245002e278c71a81491d824abc22e80cf1da1005e007804300fa002403184c5092a055404382790f4a09dca3594d90bba019c5824009801200040018515005e3932001c009001e001400195511e45000e000800f004627540018d6f0086043caa6801711fa223472382452aa9005e4ea800f021e007c02180691afa5aac02f82f7053d000e01180031e821974002864700e205ac3c2836d0d25000e0118e47185e001401180011e1e3cd438a85e10bba222c49285570ab613dc288876f2c1a3cea000c00f000a0004aa88e008003000c004800f000a27947038001022204241368017007613dc0588fa3212e15cc29f839c8077177c2f085dd198625a46644017801e0424088810f0bc6177c2f080dd195232ac51d80bd016e13641378ca70ae602c2000c0170012381c4f28003001e00142f185df0bba05ac023803b195a332424084d9197202c424780008077005c0b580470012381c4f280030bc6177c01d8cab09b2329c05885fb0bf20cfa01dc9e5081a00ea023c9e5081a178c2f085dd198632a401dc4b70031005e00789e50012381c0318043003e000c00285e10bba005c27b80b101ae00047c2805f198604ac14f4017805e3772001c5df0bc2177470b84fb002e155c00181ff123d00be2f085dd19de0a3200bc5e10bba13ec2ab85df0bc2247c491891311c6133c30584148013005c004802f1c4100260178ddd001239cc479888d0c760a2a017c009002e14540a28e6900121454321802e8013005c0118009001e001479a89d51e8239cc47688f90076148c06b8f291c4e0aa474d403b80463cec01180171e8239cc47789230bc2177470085110aad005e00280170e2a019c00dc01b0faa00ec07a8f4a803722dc6b0801a80770c643e2822680373d2c3239725020a18d200bc009002e360423888ed11f223cc4248793001e00141548ecd1d4609447138e8700de3db200bc06700120014323800f055219f47518e5d1d0e091c7664009802e002427b84ff003500262f085dd0012245449085568047001432792bd001d002600b85e30bbe1784baf808b09a2133c0048611085e23bc491800f000a17842ee85551c0237c49e08e210ef201ca00dc00f000a35d470040178bc6177c2f084fb002e1344267800300b5005e2f185e1122a246447588e3084e10a43038560801f006c0078099008e005c01d85e30bbe178427d802309a2133c02dc0090c1645ec2144023802e003c04c801b09f6011c01d85e30bc2245448c88eb11c6246c213401b801e02640028023003601ac02d85fb0136005c70b8515028a02347cc400f8046006c035805b0bf617e424083371bae003a04cc0050046006c035805b0bf6026c02380170076381c04c8f510a2a02cc7ae409b8ade37ec0994099802e381c28a8005011b191c02d802300d617e402385df011a32dc97a819a811b016c035801b000a17842dd85bd0ade28fc04d8cb480d701ac02380170186386c234808c80d7030c00d805b0046001403580ad1c4101ae02380170186386c234806b0036016c01185e30bc2026464c8e07015e120465440c380d6006c02d8023002e00142f180c30d4602a40968fa5028a3d5c240889f1b8a04c4653412d80b60014011801b0d4602a49eb806b002e011c2ef85e108d2065c5aa8b59015e2d5a061c01b00b6008c00280ad8d46019c3a080ad13da007a04cc0170c76011c01d8099082501ae05880168037005c035801b016314542868e1a8037011c03580b10186110c47488df002e1e1c00d8ddc818701ac0588017008e177c2ee8f731c1a05bc0cb85b7126e238c3c38e5280d7016c06185bd0b76163400b804700d6117c22180a311d2237c43c812d0a2a37aa096c047002e117c051805b0046001439287e90fce178c66e8ced0dce12dc674406b80b605bc06185bb0bc6329c02d80c30b7a008c002864b0bf6005c20684b70032104403581688187008c02d80050bc6177c2f0812d0c961f4c0c08d211a0e030c7aa875f08210606023802300b617240cd412d80b6011c00b85df025a05bc22f805f16b105be00b85151c1904b60c784f70bae1f4c002405b8bba327c02d80470bba02ac096802915bd016e02d85dd169904b603e84c90045016eb7985df0bba3324002805b0046170c68d80c30fa613241e48c3681871f4c32580290df61b3c03383db0042323a058c017008e117c2348f72815f04c43f780ae8153192c3e586fb0d79016e14f8022801f003c1be402393ca001402d87930e2a005c02385e10bba02a429180232c1a1f0c3b7845f088623ec28a893c8153011c00b840d0bbe1774058895d0a36065c05485b680471a8c7f080231ae5016e023801700760014284975f1232238c32580c30fa6016c22f87c32b26019c0b089ca8187005c284975f122e24d420680470bbe1774058976112b9006e731801b1ca502b632386a3015a564c3c0816f0f8a0b12037c65f04161be403797250d4606bc51e40af8fda09aa04bc6f90052008413e4017812e011c2f185df0bc2177400b8cc1198632a425c8c9b15b602ac5a485bf030207d40d54017802e380404b8047000a178c2ef85e10bba030c0968f3b032e2d145a68b4b137e2d0c25c84b708c23ca4224864b2b26) (ReplayFast.packedGroup 6 0x10401c907c808f0dc43ce40439872452a01fc31502d900f67f494f9092d002e0059247228248f401f803d2aed00fe923914104c6483a018c647019d00360b580f51376010c4c7400ba41e1de49234007806247e4006800b23f642f4893863d000e00fc27b852523ea049c18586fd2afd00fe00591fb001a193c20f803123f2401c85e8ff3000e449c31e800b23f60034327830d24ea476482e8077032a14ba003d127008e00c48fc800b23f6003432790bd1d8a46ec092803f22d6082c0728085200e3fcc0378c2f146a13fc1248883111647d48f5889b023a213493a87150cd23fa4942907700f2417431a82af063a001c027804d03c6065434c828f05e60bd43cf80be810b46ec04280e5a17a449c0928047001a002c8fd84f70a4a47d4037813d23d617c46e5959880df449c01891f9217a3fcc9a5403f806247e4126803f217a00c48fc803d049a085c445884d010a16548034047808e091401891f9001647ec006864f217a449c01e863d01ca401c03791d9042e222c42690770a5e49d423e40e5808e021600591fb2ada0032037c031001647ec1878284808f00c485e800b23f6003429291f5024e13dc12291f92b06449a01fc03123f218f485e800b23f6003429291f50a4e47dc27b864f085a4af40374031a17a0034ac89007006200fc00591fb224e099caaa888b10d603bc43791f4807f003400591fb0f0a00fc02380671d65011e0069591200e002c8fd8785007e08a48f58053217a449c0428076807f42f40069591200e449c122827522d6014403b400da3c6449c1f7800b23f642f4006830b008d0036893800b23f625c4323800d217a478c01f83ef01ca4b040a180ef0282047c09291f523760c348ec84ef032a47dc82e85231ae6010c278813728d63f5c6f390731211039644492d1048a046448440479a8246ea006d0bd200e0fbc8f1800b23f6449c6a091bb06164ba48e5400b80161c94709400b81ca003400595910df9002e85e9127007a03948e586410eea142c8fa8725062e0bb428b8ec512ce0d5cabf88831116222400581230242226c435895911860504395872d06aa069c0f2928b0c261c0c18e88d511b203dc45d805b233e0cd415b8292801b42f407291cb0eea449c320803d0a2e3b148038267001a0f04273826106ae47e44458889024604840f493c110d6256482e81410e5603b4023928a81cb42f489380e5048a259c445886b0266401c0a492c923b204940984133a24e190485e80e5048a259c1df91f51112256401e85170e4a56448fc877102661cac8ec97310ddd03968938641217a00f4392814523760c248ec8149200e56441ae91f902c61dc40ea850b01ca4c1c8fa88e123ed052685e91270a2e00348fc93c1030e41720a2d127217a04941ea90bd224e145cacc400d8a2e0032096c6fd025a42f2099c21711122564ab58131861246ea096d12723c6140c8fc412b8dd221845e6411b95c6335c1718c7a805b046c01686d1047d00b608d807d09be0b240c88045050e0a5400c802d00ce00dc0da411b87021b4403e87f126d60b8208cc0670ad90456a5f927c8037006c6f9873310ed0446839816a821f04646b5850480df01bc82e41098c42186406741058c9255bc0b54077807a4b8403b40e58a2e13bc3dc873081bb079c57040b581ba02d42d0859f1949037664e811b199d033e033868c817f05d402d88c90711005603386d10d6200a400f882b002a0eea050c245046600da046c16b014e01f4ac8808d219209142e580a10df22a6485a90cf014605fc23284df008640c2050c0bf0142234a046c0cf219e01f4ac890c9011a09dc03390b5017e028c1fd845702fe433406bc13f21cd023603e80cf219e2eac0468ea4819f01f432286f90992130c33e94d9216a0fec0bf40a7adc2432405390b500fa02fc1fd81fb02fe05a4170814f00fa007c03f80831afa3c0c91086db2941029e05390cb21aa42d436f89a5213d029e053807d216a007c03194271cf6015c0aa87a5010602fc9c086b9153205fc25d80e728420a9c0ee821d218d029e85a80cf219619a405340cf8ca2435403e90b5213e097cb7090c9134a010426e8f450dbe433c27b8d61017e130c85287a503f6209c3ef86d707f9030eb038342817f132414490ce817b02ac05140b794d64d52059c44b297d02c60558100815f07144d040ad962e1f4c43b400d8c72003204dc771007a259ca3c88890c22256426a409981e23d0a047c25b2aa90236a5f8a530d29022e6b6823a810f0a7c211805f2d5501ce16c85112171011e02388d080df065c85e4001800206c2035c00110f901a6000936080b700040e140478002211201dc001130500be000894e8047008c55991208047010401e90b8801301f400f802f017e008cb21828504fa01847c281ef079e00243e981ac8047008c03e93390d720b82017c1d30059008e05f81d300fa007c01686b30d7636fc35c93ed00fa0a2426481d3005a002400f8a910fa60f3c99c817d0641005e1e6817c801f07bc0d58f9d03a203949a64009879a002400789ba80130304004800f80fa4ce435c856480130f3408a4005a8ee0ed2001c0671126000c047864b105600a400f87850e6e1ef2001c029003e1ac401083ba8003000400b8e69000a000c3c280090cba005c4c58870800705ac00780018002000c28a803f0bc2)))) (q (q (ReplayFast.packedGroup 6 0x14c92d8779024904a68a58007242a096c01c924f0ede049490a81f9229600e4003907d00fa014c03382e080a7001c12d82af0036085444192950806462c13b80532035006e320801a80a7096c0298146824b493cabb925a8037006c92e408fa9b20abc8a5918b048a001c90a827b28d6493c20192951106023c874411381960b6c88940a982d601f434e80a90225047e5a78a9505c62cea054c1250d3a2274026811f0992360c24284831e6e05fc95882a709921a8c9c180a90635049634e889d09021b7c37c812520ce48448e2921b22662a6c12f83d0824b1be436f8481024a11a481f905520d226948384125a39a44dc90f89a52455047e264921b1b06047c325921d0f1e1dc408d91c4823f1a8c9c286bc8227130c0ab829e821f0bfc3d496790569042603e84c31491041e4c080ab19ee2cea037c81f019601ba046c10f0119039606683512119038e1e58e568027390400940d786e2114459440ada94e542a04cc8130b5224c2048c3c900cb0d24072405d8fba1f94376405996a20dd46698a1b15c500fe59d8b4d095624ba010c23129b100461b680108033079c02e401180fa00fc0108011024a0804008874d0249004601080190c1e093c01f81fb00fa3584b5392992dc20fd4a09801108721264261952505a218140568112807f01f402c802100320e34127801f28124a6400889cd00ca15940fe83c507e200fa032c24f072e3584aa3803f07be20dc1564059804201f42648059004208fa02cc09100b200840328a79000e028c1c68019026e06fc8aa926d232a424c813863d01310246010807d012240642b24091804201f400c816d0c6630cc2b2408b80c61072010c07d00420034032c06700fa1a5427a8b5a80b301f4144806700fa0a2424d800c809307bc044917f0106087a01ec1d902720ad412980488027129c993400d81ae00340098aa5007a2a6435b86b10d7200a400f8059006e26440bf94f3279e038c6b6806d263a0a742548d3f020e047a02cc0d7001a004c367970f007a028c1a48a990d7200a47538058801b035c1a48a990d723c6c0148a5300ca3a9c5d5813717362ed404889db001a24ba032d6e10052108c06b803718fe108403086ff011601946b480a31642097c595408b86ba022a06bc6b70d623c6c4cb816b14a6024401b8c7f00ea1bf41078093951e125a048ca5300523a9c00380571d9101ee14a9461279e0a7c37f405982fe2eec5cd8bb501ce50843ed82088027019c0498a53041e01ec3269299002635a43199351282600f452e8a99069205fc3688f3325620a1c1538295291a0bec02c407b953200f40498a53041e1b7c0bf86d11e664efc0bf9733055e028c7f9827f01222c841d58e5100f640d2048c17f097e3fcc0bf82ab28c20244b358e5e8123491c9189141134a48f203dc27f16562c8412c838f1ca219acb9d9088807b01f4033802100f64c94418803c80cb20c4032407b94a6019201ec36d00fa001c753803706ba35b401e4065841e001a01ec23b00ca00f203acfe9250a1e5c21292c680e70b6403991e48037019c00d404d80fa007c0b08279009a191432c82732c3d0136026801b02c209e4322807d003e01ec359882702b201d4287865b08660f8430085fd031a07241ca84c280f7013400d816104f2191403e8a3d2b2604240fd95351e7a50742618a8f09310136026816104f20242026c0d703f201340b080d70d1209e413b807d003e04a4a6c813f146228f47c08aaf001254dc041807f00f61742094c0b9025205fc003404d82c2035c00d8689017209e40b1807d003e5644026845910461a8c03a40d7817204a40b0800704f209dc0b1959100fa1914219845902d2035cb4c416997b601320b0d591003205820b1c07d0512028c05c800682c31a546968e89147905562c6839f27c901be03792ce81b701f400f80da80ef236403b885f29a500361cf81ef271a0dc4006415186da0da41704149a442072a0a2c2631771050e2da91908283078c09ec0ab06f504de09b8009177616a45da805f026f2c5409b85b5177504de09e8137176904f62c69384826f16ac58a41338c3618a431194d5060103960f780e48263017c63b41278b6a542c1d394a481db03b467c41258d721892091c36f034102260a88088809700440254121806611ba08fc61b0575047603e801e8233028c599410b82a6042a08bc2632bce281a083c2410ea1041633483e90df6125a07bc2cb096503d63d287530a463e8c275810681df16bc6fa944481db1da41db40e58446003206ec7370e8e1eba053c4c3000d026e2648006812b04145b6878e812701f4010400b822e0214005827900ce0246155801b0635002e042800b00fa18ccb5580930122091421b80952435002e3198085048a01f4b5580910126002c21b91c5012b01e46f3400b80fa5aac0498091086e037403e82ab0cda021413e96ab0122025400f82452a82029c0bf809b27a24f3c11884bb0542130c005821d15d2489a06ec07d2d56024404a849b01ca028c371842b055655040bf92b327a20372072c07d2d56024c0488633010a10dc12291c9238a115c50c408580fa26a203cc515011901de06581e9103e5bd40d188d10cda4c64494828080df1b0c42c885f2632258c15e94bd0dd9013e1f693f314210136ac984588087131c93e8006808308b413d40398086) (q (ReplayFast.packedGroup 6 0xc74942965f00433b9c09982391ef1007600f801d00422fdc0bf82e1158e00ac618802f0236205c0a8812118a22a3c06d811f03c605d40188c7705d207cc63e8033879610fc18d403182fe048462881fb010200c4118803303b20ad40b540338ffe1afc36d8c6f021240940668c7d065231ca018c13f056a09ea017cbf705c20dbc5fb801d00623144563802f0012017c0988c7d05d207ac3cd80a31a763c9c1cf818a805f2fdc00e803118a200ac6188ac702fe008408f81e302ea00cc01784bb279e06dc6378c73019a1b045948c7d10220ca2017cbf705c205fc017823100660a6400f812480672fdc01c82e080632fdc0bf812105c100be5fb82e12e262fdc170836f006500ae5fb817f05c208b4203835b0065008600e8bf718f1007600f83e306fe0b8400e81e905c600ac02c804b00f2336440a879b011a029405e803f11922314463885f11a22614010802f050e32bc066804b03d20f4c00f814b18825b1c05f8031169e0afc07e402f995e03340f483d3298e0344b63802f00621afc07e92b100e227c201fc0bd003a0b8c1f182e106fe007c02d807b0daa1b6401f94c717965b1a01fca71058600fa068c4bb298e3104b638759022101ee1bf83e3003a0b8c04680bd00560164025807919b201ec54792b080f71e6c14382a5070a0bb4188402180422cfc9e796c705320a940cf831a80b70f8c00e802b00b20b8c03c8cd90f36012c1bf80d107120a1c9e78caf019a0dfc1f180bd003a00ac02c82e3009601e466c879b01a20e2414393cf2a520bb40f4881507d623641e9805b00f6331418887a50792334493e8165023d034605e801d05c60f8c0158059009605d40688b4f19a20f2475e84c9241d034600e82e307c600ac02c817502f22d3c66580c187922bd205ec3e31145023600883e3017a047c046801d05c601e466c802b00b2205402581e905c20dfc00f88812832332c2d985ad057233440a482d4817f05d43cd945d017e23240a68875198a4d1c3d28cd0817b0f8c09482e0811b02f400e407b803a0b8c1f182e106fe053403d8c4080f30f8c170812307c6002408f801d05c2034406e404b87460e8466c8009169d00ae00e82e307c60b841bf801f00f211ec7f89289018203c200ec3e305c20db406d80a306fe0f8c170812115860db40a5811515c2047c00e80a505ce0dec57283cb01ba0c1c39d831a803b028c1bf83e305c20484561836d02962b8400e93cf055a2b5c26183cb093e2b940f9879b0b6a2b7c0d294bf130100761bf83e3052e007c170812115860db40a58137003a00ac0258ae5079603740918e2d0636565418189810572583420d808c826f0db4a26412986da0f24024404b86da052c1f1801f050e0a64a2e88c511a2542c4c0804b2e2608c4092c19f0e19012e3418aaf0606280a00ec01d00fe04e4538804a82430db40dd411583da079456f805f152904460db8cc481e30a541d981830096073a06ec3cb065503461f1811b05c60dfc170807b18821d5cb6381e905ae0b74176847b07960db402c817507425a0c46a88d1066222ec462814d065e0e0c47882870976483203dc361029501e6171837f00f2341466540798766157c1f1807b023e0b8c1bf94c1195e0a540f482a101a20e6c0e892b11f2e01e2068c2950f52336440a924080f70b8c1bf94c1195e0ee4b5a8fcd05421ec422a8ccb00f3028c26180192b95016662882e318b900fe026827c80370db435c8bf702fe1b44033801f0036034419d401b97ee05fc00d86d100ce0ecc03d401b80362fdc0bf8067003e0f2413e823106360c4438b8f788037019c5fb817f080e087406e93bf2e8a203400d8285014601e4038847f00b203c401f407980ce028c10793cf054e0a1415496e10efd006e0338bf702fe4efc4069745080e091435b82852ade0464038801b08fe016401f80f100f22262078c98114361fe201fcb3b165e2a541a6803e81bb019c5fb817f0da2007c068c27d019f08c4020408f98a2317c1a68c2c80831bec7bc831f042100e6028803904ee05fc020811080a3019cb8e403980ce00ce026827a8063126c08a402da55a13c41a0401b805a00c400d80330cba19143488015019d00c601c802d0066006c1a4816b053651aa00dc03300ce01340038033005a00e41a4805104f656d418e914b04b6006c80d81211112230c1aa876f0cba00c4a9f405180ae05aa01cc011242900ce92d802d000e00cc157803920fa004490a84bb04d20a9c918914b04fe0f941098889110e233445682e501e2406c02b827d00a21edc05e83ac80a30b0411882a700220c6c39780dd18d500e601984bf005900ce019800702fe0ef46ad4033a4b600b400380571fd2406c8c58011242a452c13f803301a100b6003802d00fa00e40288bf7130d01460168007153205fa01cc02d000e05fc01c8373242900e61a48f58805b53cc157914b007200b4008921521d2496c503888311360492016c02d048a452c157924f0036023c90a827504f2462c80d80510449023e8a5802d003609149278349011e579480d408f84ee023a092c2a92c2a46bc1039250805b00e40038053084200b2029c01102d500e600880392296001c90a825b20fa01f4029901b01e22a72029c1292296001c90a825b00722ee40298645272a00b2029c77924b500e68a58007242a096c01c907d249e) (ReplayFast.packedGroup 6 0x569c03e8001258e132c0178ac718f22cec63a8c5105d20e4a017c02b002a007c0118021074247bc5b7402b9dee2ed2014c6db01ce01f4000800506922ddc11540258692052c002402397260d4462f4021962a0d445a8401f801e01f40008288801f003c002401783e20872007c15306924e22004ca9d06a22b8a002c07d130200840028f4d095a0004b634005800a0084007800919ed003e00f818f002e0014010807d13025afc1a480151e9a041c35c96c72cd25b14047847b004601bc007401f8796001200bc00500425afc2c6801f002e33da00fcf4d000a16ac2d887f9099a0c12002c00503bd003e5428c0e800b0d240078869001e008403e898100025b1c02f87f9095e0014b5f834903de022400f814f2039003e01080012d8e01f44c0802900420004b63807d1302003c5a88d551e99003e010807d001e041c7a6402180420092014c4ad1e990086b5f802117e61b7c090807d130200ac0ef802900062cec047813d1e9900a6015802117e631ec03e801f2d7e0d2409881ef0052022406288052cbd00ae0008c790dbe00845f9807d13025afc1a480151e9a12b405380e7006500a603e898103be5afc7a681eb002a0264052812880430084012c00118f1008636180210262017c012800900fa260463d80150b261de44a2402580fa26040f586c3002a17140ef85011e99008603e89811676009462883b30042077c4ad8f4c804b0054097807d130230c463d8757102e1b0c0018b3b02ea00a43cd802518f900a6065803b00d222ac191898880435afc1a48023004100966a7809e80431ae4b35864503c1003e03e89812d7e0d2400a834d001e0e7c0108b2f074e0e840ef8c2d0d725b1c011806f08f62f72011c07d003e015408793748043003c1cf8064801f206c03e898103d25afc00a83ed11b2217c07f800d80e258b2002d6bf0692005402f8049001e05543fc40018022000424d800d000a083c3678092800b000424d8a528007078c0f48b3a80031ae400086cf001a000c24c8011151d000e0008021004a5b840088029003e000c12284b70df21b3c36f80150082008c328800509ee01cc06d85d8804b004406f8002800b2d0424e867712aa255c472888d082a085c89040038002008424286a3096e1bec37c86cf001a00a400f801100a65b8421183bb15321adc45980030c2a00541178c53074a00dc31a8421020a3874054400380220a0c00086a30042014c35b80291532004400f83bb08465b8425b86fb0df21b3c36f80152d7e046423f8f3f005e28bc0ad80031c3a19445a080252256045c86040038002008400a80110d4600a400f83bb090a12dc37d86f90d9e2a745dd8bab176a2ee40f585a9190e1c9407b83f70f2a0412000c05300421be4b70800d0dbe00440158245002a000c00091c5239e44748e3800525a100060108011053e0fec0158031006a005437c827d00c2091437d86f32dc201c435886b70d7200a400081f103be26045b987950f66017c05a810703ee03fc42d896b15461dcc40040018436007c000803913020d7c51782351f1900e601c80cb019a300a000c01518de31ec63e8bf318a2203c3cd93cd0d92035445380010eaa30c43b58c72807300540f4810310b2217498c88d700722cdc60893cd196500e662b89c117cd00d600a80210df20044015827d04360a7c1fd86fb00e21ae41f98c97194a31b406681e90206216442e931911ae270459b8c0102f63152018c6f9002209f43798029003e033a015c029084635a400886b1003e0eec01080870df25b8400a802b1b8253845898779028900ae00a80110d6200a400f83bb00420a7c1fd807107e62eac64b8ca301ca31b2010c015000d00360338011001a09f4033800d00423c6c35886b70052007c008866900da1e5cb9d8f790d9e0a14041802b081213a4086402ba89e057c01a92c680431bec37986b10d6e00a400f80210cd201b43cb8f79065a1c742044021812e00360088029003e1ac41dd80210d6e019c03a800d0de61bec01b8bb900a6018c02b842304ae0cb46438713151e299c4d5400d80ce0032010c06700560034033803100421e5a015c067005600e4008879704f900e601586fb00ce004402987971b0a022c01b970f26aa465a015c03900ce00c4010c02b258e008201cc0670022014c03180391d3a064a01cc6fb0de600a400f801100ae1e9401c864b05460b2c3a886b109520a7a01cc6fb0de6019c014801f0022321c18b8bb904e200dc3348f7880630044033827c805714fc033866900221adc01086b101850086008827d054e275a00ec0112dc205aa00dc3710129005603e801d1532004400e817f0036005495d894903ae0a1c14a8021005600dc43481b48057019c00e40218d72007200ac021003a05fc36880670d72005410d801f10625c3c02f86b10d6e028cb9d88b3005e04bc0158ac718fa31bc59d8c731862599c0a680e905de31d2017c237067900ae00e801b2d7e00e40158ae5152a02b456d402b85ba07a45dc83991762529cb41402182fe007400a801b003e00ac0188021005e465a010d285004100e600e801b17160b7455f4031803a006c033800d09361b4435c801502ce2a3c0b593d12842015c1438fd7119600be16e815c8057019c006849b0da21ae400a801f158e31ec63e8c77005630c40b38a8f167650849cf8c508057))) (q (ReplayFast.packedGroup 6 0xfe00082e3003200fc024c007180900fe02a8001095a0b8c0f4801d003603bc1d1803f03f6012202ac075002d01465938d55182901261bb808100aa015c0b5403b808e007400d803f2896365401d8c2b006602345938141182900fe0238bed00a200fc047805b17e201740248be480bb011c5f6801d2896006a02dc02f008e2fb2028c05f163d01266aa8be8807700749b6801a806f0074036801a803b09145fb801c8063013401b401d801a00bc01580030002019c6008c111aaa2c8a00dc0471702006c02f8b0c8037006c5fb8002803700ec0518047170200bc5c38d5516f5004e00995912ef5004e324959100a20282001c04718ee000c03880528007016c00a8001005e31b4024801b0cda00c400b80031022004c637805d2a622cec0558bcd12b605042da801c80bb000400d8c6d005e005c018881100b60054001801318de19b40248c710b5e017c59d80ab179a256c0a0801d90b6217c5f98c5111fe25ac4b1829508da1bac21e87e5059e114c3dd401b800231b4024805b003600540178031002e000c00e86e91676258ca98885f119e31c407f81030b5e117c0de93fb018231d202dc09b0002017c0188015167631b400ec0490255006e00e801b002a400a00dc05b009a5c8441681fb17360dc400d935501e602bc19c405b973601ec008809b010e45345cd802304b6479a024c4ad006100f61d88d5a805f004406c85668043006c01e4017802a0004017804719aa017c0fd80a518fa207c02e80490152005cb90801b188a0d2c5dd8081015a015c02a821d0042304401ec05b0079015602a9678815b01740b54017808e33540528c7d009202a402e8001103e017c017801519b600141a88bbb0012304400b80208153126ca5f801e809301240528c7d005e000430188d910be01740238cd500be2d4c00a8ca5040a2f3202ec00106e2336c02e867106da2eea053c0ab179a040406380c9253e20f202ec0150092029463e802f00020d2430188d712be011c66a805f16a639ac30e805d196630449e78287052a20bc63040a58022011c1fd8cd48093012465240478bda0032003d77b009a011a000c001000d01660008058814700045db404f8002013a050c0012e05027e00080b2813b000425e409b80020862024c001009102660008400812f000469640958002595a049c0010d21023e0008bee811b0004613408780021a5200cc001003101f61b8878e80f756440504023804600548e24023adc2008a03cc001089501de34181b280eb00440d040738b624642037c00105f1007e1f1801e80db0db406d400383d2000a035c00116cd01a60008d6080cf017c00640658db65942006c0010019016e36c805a809b0004026405b823a150202cc07d15d5015e08e82b4807b047401e4055823a02da025c11d1215012603e8bc4808704741934041823a3e0201fc07d155900ee03e8a96807301f45614035823a18d2019c07d157100c603e8ac6805f01f4572402b80fa2ac2011c0151ffd000e0f581310005001e00381f9001a001ca5f849b00be2d3c03e8ae1002a31e40118cd900624a2c01788d88047003402f8b4f00fa2b840f18007297e126cba481fb006600542de81091942332c05581770f42331401188431882053403580bb1819008e06b8006801b01f41448022800f00ac5a78007001a31e2003c03307f6335c0038579197500ae0158cd680670da41b88c7919ae00d4015c0071976017c2bc401980fa0a2404d4007803202e4019801919a2005475e8006803300642668cd8803358f463c805f169e006466580150b4207941d388be8033328400c85bb2e92532402f802b18f100660198cd11d7a03ac00c4035969e00360068ca0806701f45704031873e0dac7f8402f82863282015c00d169d00a654791690689009e03e809c804701f400cc0150135003603e83e3031e00540068cd1051247bc2d583a11fe2368462e80ed00090036b34807d15c202ac1f1818f002a003401183a11fe2317407680050202032c00c4023801a59a403e8ae10156005499e93b1003330340668027195d003666b807d15c202ac0f283e3002a003c00c8d670046009c46c8bb7181a217c065800d01f5009e1f1800900fa2b84055966903ca005401381bd024e33642668cbb0b625b14a608c5c804f01f457080ab002a009c502807129b21b343cb402380fa2b840fd966919ae0f8c12283510046039c01481bd02e2009c427843a805301f457080ab03ca00540938cd9099a32ec2d896c508f63172013c01529e6328424d80b08047335c63c81e5002a0d446b388d51176091434a9669006e086c7f4802301a6523c662833306ba3102011cc7906a201f4570802300fa2b8460680cb18f200545128a04804702ac650402183d2032c03b83ec801300141a480091ea60094002800900021a5401086db1466054c1a49377055e009c9e794d92842076c1438299046e505446580f901c5008603e8001002a010a004c02500fa000400a80710052002402f8042801301f4000800918f62e6c5638c7918de000c788400980fa00040028349002a007c004966903d20084205802307420fb446c885f264e11ca014c005026a009400283490052569c015802f2986169400294c300560d2400a801f0046113c01083a11fbe4f941a885a7197900be01283490052113c01580050692) (q (ReplayFast.packedGroup 5 0x1c0068087001600440b58011006600345fb800300e2004c0188001000e00ac0488009000a0274007840b0742066401780390226316a009c013000e0034043830d077a0c3c0158009000a00ec1598cf51ea6465a009c01300220c6a009c011000e00340438015001600a401583171afe0f2c1d983bd0ee60bb404e80170006069c62f400d86da05ac026801506da002c003802b04fa0a1410d807117ee000400d80050d8645a43bc81fb088a31ec02c888e800f008400c8099000e191c04b80350cba00440068013002a1dbc01980370056008c00f85150a72007400c8007002200340fc8749175e00b42bb4021803207e400180150066001c3a180170e925dec1b88027141600ac01b8b412016145400e8baf0a7615dc7d183a7056600c2003c371000e01d400b801903f2000c00a803300520c6c18b878f07660bb4009803714ea147c29d81a718b1006600c804d0e11006600a836f04fa00640fd80890041006e012801a8013002400d403b855e042a005c00b225900de00591208067002c84e40318016447a015c00b223900a6005912e8047002c881401f8016448a00ec00b2251003e001800f08160d3c1d3839116c5003e001862d0be9002e0058052801b197c3238092801700440058045001a07ecab78db30c362542005c00d005e01341fd805f0016021400f801d001e01e4011831b06220ab4325871700d21f42011c02f0f4a008c013806b15822a3c037402380c601a421c401f83f6017ca5f97490f3a15a403e80f5003d002e006805f07f6013403f827d003a008401180050015008e3d2827d00fe07ec017800f00f200a40a7802301ce0b1c05d402980fe01940418069021900860fd80810042062200ec1350019003e00a800f025a0074636402380d2090a007c015001e270a00fc0791dc220b401785d726aa1e4404586d30081007600e80712d82007c011401d80620914008801d001a07ec04080af22d20d8c15382952c89007601880610022091400681fb0051006e00e801b006600ac01d83af06cd00ae0158bf28067011c00e801b00562fec01e803a8057007400d802b06da012c02183cb1c5a00fc015804b008601240238037164e0f8c04a89f513f200cc000881f003a30140278eef01da2f841a6860311b221d442f8c15095a16c4053817302760672027c03f0056011c000803307c6025401b8b27180a07a402788d9182a12b4039404b8056011c0198001006e0142015c02f00be2c8c00b802b000235546004049808e30a2021c047185500fe0238c010092007400d836f007e00cc02f882d00ea13dc9c1809f008601dc2eb87a503f60224025843901c1) (ReplayFast.packedGroup 0 0x2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37561 : (runProg 6 (evenMask 217) (s37561,get4 s37561 0) p37561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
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
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h36 h44 h74 h76 h82 h86 h88 h90 h100 h102 h108 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37561 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3258 127),(R Z6795 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z794 79),(R (R Z4430 u36 36) u100 100),(R Z7561 u88 88),(R u79 Z794 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5464 u36 36) u100 100) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2503 u108 108),(R Z6131 u74 74),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u76 Z178 76),Z3467,Z6997,(R u76 Z178 76)⟩,⟨(R Z1020 u82 82),Z4694,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2004,(R Z5722 u102 102),Z2004,Z2004⟩,⟨Z2680,Z6260,Z2680,Z2680⟩⟩,⟨⟨Z377,Z3675,(R Z7171 u74 74),Z377⟩,⟨(R u90 Z1268 90),Z4893,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2141,(R Z5813 u102 102),Z2141,Z2141⟩,⟨Z2912,Z6462,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z648 79),Z3879,Z7345,(R u79 Z648 79)⟩,⟨Z1465,Z5218,Z1465,Z1465⟩,⟨Z2341,Z6007,Z2341,Z2341⟩,⟨Z3108,Z6631,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3274 63),Z6856,(R u65 Z27 65)⟩,⟨Z935,(R (R Z4514 u36 36) u100 100),Z7663,Z935⟩,⟨(R Z1763 u102 102),Z5495,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2530 113),(R Z6159 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3522,(R (R Z7042 u74 74) u82 82),(R u65 Z239 65)⟩,⟨Z1063,Z4777,Z1063,Z1063⟩,⟨Z2034,(R (R (R Z5758 u36 36) u100 100) u102 102),Z2034,Z2034⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6323,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u1 Z408 1),Z3726,(R (R Z7205 u82 82) u88 88),(R u1 Z408 1)⟩,⟨Z1344,Z5091,Z1344,Z1344⟩,⟨Z2167,Z5838,Z2167,Z2167⟩,⟨(R u113 Z2958 113),Z6534,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z695,(R (R Z4012 u36 36) u100 100),(R Z7408 u88 88),Z695⟩,⟨Z1503,Z5261,Z1503,Z1503⟩,⟨Z2358,Z6040,Z2358,Z2358⟩,⟨(R u63 Z3140 63),Z6672,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3323,(R Z6907 u82 82),(R u1 Z45 1)⟩,⟨Z967,(R (R Z4564 u36 36) u100 100),Z7706,Z967⟩,⟨Z1880,(R (R Z5614 u36 36) u100 100),Z1880,Z1880⟩,⟨(R u49 Z2550 49),(R Z6190 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3582,(R (R Z7091 u74 74) u88 88),(R u86 Z290 86)⟩,⟨Z1167,Z4835,Z1167,Z1167⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5774 u36 36) u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u63 Z2814 63),(R Z6371 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3759,(R Z7241 u82 82),(R (R Z482 u12 12) u26 26)⟩,⟨Z1389,Z5146,Z1389,Z1389⟩,⟨Z2235,(R Z5883 u74 74),Z2235,Z2235⟩,⟨Z3003,Z6559,Z3003,Z3003⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4152 u36 36) u100 100),(R Z7498 u88 88),(R u15 Z739 15)⟩,⟨(R u90 Z1539 90),(R Z5281 u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2380,Z6075,Z2380,Z2380⟩,⟨(R Z3202 u54 54),(R (R Z6734 u74 74) u88 88),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3399,(R Z6956 u88 88),(R u65 Z117 65)⟩,⟨Z984,(R Z4602 u102 102),Z7758,Z984⟩,⟨Z1933,(R (R Z5671 u36 36) u100 100),Z1933,Z1933⟩,⟨(R u113 Z2632 113),(R Z6218 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3633,(R Z7122 u74 74),(R u79 Z341 79)⟩,⟨Z1201,(R (R Z4865 u36 36) u100 100),Z1201,Z1201⟩,⟨Z2116,(R Z5792 u102 102),Z2116,Z2116⟩,⟨Z2865,Z6410,Z2865,Z2865⟩⟩,⟨⟨(R u76 Z599 76),Z3830,(R Z7308 u88 88),(R u76 Z599 76)⟩,⟨(R u76 Z1428 76),Z5166,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2300,Z5970,Z2300,Z2300⟩,⟨(R u127 Z3051 127),Z6598,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4218 u102 102),(R Z7523 u88 88),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5439,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6106 u74 74),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3235 63),(R Z6755 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3262 127),(R Z6802 u88 88),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4454,Z7581,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5468 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2510 49),(R Z6136 u74 74),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z194,Z3493,Z7002,Z194⟩,⟨Z1037,Z4714,Z1037,Z1037⟩,⟨Z2010,Z5735,Z2010,Z2010⟩,⟨Z2688,Z6272,Z2688,Z2688⟩⟩,⟨⟨Z383,Z3686,(R Z7178 u82 82),Z383⟩,⟨(R u90 Z1315 90),Z4900,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2145,Z5819,Z2145,Z2145⟩,⟨(R u49 Z2926 49),Z6478,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z659 79),Z3884,Z7354,(R u79 Z659 79)⟩,⟨Z1471,Z5236,Z1471,Z1471⟩,⟨Z2345,Z6016,Z2345,Z2345⟩,⟨(R Z3118 u108 108),Z6643,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3294 127),Z6866,(R u65 Z31 65)⟩,⟨Z940,Z4522,Z7674,Z940⟩,⟨(R Z1787 u36 36),Z5504,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2534 113),(R Z6168 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z256,Z3542,(R (R Z7054 u74 74) u88 88),Z256⟩,⟨(R u118 (R u86 Z1112 86) 118),Z4783,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2044,(R (R Z5762 u36 36) u100 100),Z2044,Z2044⟩,⟨(R u113 Z2739 113),Z6338,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3733,(R (R Z7209 u82 82) u88 88),(R u1 Z421 1)⟩,⟨Z1356,Z5099,Z1356,Z1356⟩,⟨(R Z2183 u108 108),Z5845,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2987 u26 26),Z6539,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z718 u74 74),Z4026,Z7437,(R Z718 u74 74)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5267,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2362,(R Z6047 u88 88),Z2362,Z2362⟩,⟨(R u127 Z3154 127),Z6699,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3328,(R Z6918 u88 88),(R (R Z87 u74 74) u82 82)⟩,⟨Z972,(R (R Z4570 u36 36) u100 100),Z7727,Z972⟩,⟨Z1911,Z5636,Z1911,Z1911⟩,⟨(R u113 Z2570 113),(R Z6196 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3595,(R Z7108 u74 74),(R u15 Z305 15)⟩,⟨(R Z1177 u88 88),(R Z4850 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z5779 u36 36) u100 100),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u63 Z2826 63),(R Z6375 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z512,Z3764,(R Z7249 u82 82),Z512⟩,⟨Z1394,(R (R Z5151 u36 36) u100 100),Z1394,Z1394⟩,⟨(R Z2240 u108 108),Z5915,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u90 Z3007 90),Z6568,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z744 79),Z4170,(R Z7504 u88 88),(R u79 Z744 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5294,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2387,Z6080,Z2387,Z2387⟩,⟨(R u118 Z3212 118),(R Z6739 u74 74),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3417,Z6973,(R u65 Z128 65)⟩,⟨Z988,(R Z4618 u102 102),Z7800,Z988⟩,⟨Z1942,Z5704,Z1942,Z1942⟩,⟨(R u113 Z2636 113),(R Z6223 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z349,Z3642,(R Z7130 u74 74),Z349⟩,⟨(R Z1205 u22 22),(R Z4873 u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2125,(R Z5799 u102 102),Z2125,Z2125⟩,⟨(R Z2882 u54 54),Z6418,(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z3843,(R Z7312 u88 88),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5179,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2318,Z5982,Z2318,Z2318⟩,⟨(R u127 Z3062 127),Z6603,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4244,(R Z7530 u88 88),(R u15 Z766 15)⟩,⟨Z1628,(R Z5445 u102 102),Z1628,Z1628⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6114 u74 74) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3244 63),(R Z6761 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3266 63),Z6829,(R u65 Z19 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z4474 u36 36) u100 100),Z7643,(R (R Z885 u22 22) u26 26)⟩,⟨(R Z1734 u36 36),(R (R Z5472 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2515 49),(R Z6143 u74 74),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3500,Z7013,(R u65 Z221 65)⟩,⟨(R Z1048 u22 22),Z4730,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2024,Z5743,Z2024,Z2024⟩,⟨(R Z2696 u100 100),Z6291,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z394,Z3696,(R Z7184 u82 82),Z394⟩,⟨(R u90 (R (R Z1335 u74 74) u82 82) 90),Z5061,(R u90 (R (R Z1335 u74 74) u82 82) 90),(R u90 (R (R Z1335 u74 74) u82 82) 90)⟩,⟨(R u44 Z2149 44),Z5824,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u113 Z2940 113),Z6494,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z676,Z3927,Z7373,Z676⟩,⟨Z1492,Z5247,Z1492,Z1492⟩,⟨Z2350,Z6027,Z2350,Z2350⟩,⟨(R Z3122 u108 108),Z6658,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3298 127),(R Z6889 u74 74),(R u1 Z37 1)⟩,⟨Z950,Z4544,Z7690,Z950⟩,⟨Z1808,(R (R Z5598 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u113 Z2538 113),(R Z6175 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3555,(R Z7071 u74 74),(R Z270 u22 22)⟩,⟨Z1130,(R (R Z4803 u36 36) u100 100),Z1130,Z1130⟩,⟨(R Z2051 u36 36),(R (R Z5766 u36 36) u100 100),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z6358 u88 88),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨(R u65 Z447 65),Z3741,(R Z7216 u82 82),(R u65 Z447 65)⟩,⟨Z1364,Z5120,Z1364,Z1364⟩,⟨(R Z2187 u74 74),Z5853,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z2991 u26 26),Z6544,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z722 u74 74),Z4042,Z7470,(R Z722 u74 74)⟩,⟨(R u86 Z1528 86),(R (R Z5271 u36 36) u100 100),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2366,Z6059,Z2366,Z2366⟩,⟨(R u127 Z3165 127),Z6708,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3372,Z6929,(R u1 Z91 1)⟩,⟨Z976,(R (R Z4578 u36 36) u100 100),Z7741,Z976⟩,⟨(R Z1920 u102 102),(R (R Z5653 u36 36) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2594,(R Z6202 u82 82),Z2594,Z2594⟩⟩,⟨⟨(R u15 Z317 15),Z3614,(R Z7112 u74 74),(R u15 Z317 15)⟩,⟨Z1187,Z4856,Z1187,Z1187⟩,⟨Z2105,(R (R Z5783 u36 36) u100 100),Z2105,Z2105⟩,⟨(R u127 Z2841 127),(R Z6387 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3793,(R Z7265 u82 82),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1412,(R (R Z5155 u36 36) u100 100),Z1412,Z1412⟩,⟨(R u44 Z2248 44),Z5955,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3012,Z6579,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z748 79),Z4194,(R Z7511 u88 88),(R u79 Z748 79)⟩,⟨Z1553,Z5299,Z1553,Z1553⟩,⟨(R Z2396 u102 102),Z6090,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u118 Z3218 118),(R Z6745 u74 74),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩,⟨⟨⟨Z141,Z3452,Z6979,Z141⟩,⟨Z995,Z4646,Z7839,Z995⟩,⟨Z1977,(R (R Z5710 u36 36) u100 100),Z1977,Z1977⟩,⟨Z2665,(R Z6238 u88 88),Z2665,Z2665⟩⟩,⟨⟨Z365,Z3649,(R Z7144 u74 74),Z365⟩,⟨Z1248,Z4878,Z1248,Z1248⟩,⟨Z2133,(R Z5803 u102 102),Z2133,Z2133⟩,⟨(R u118 Z2886 118),Z6436,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z618,Z3861,(R Z7319 u88 88),Z618⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5192,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2327,Z5992,Z2327,Z2327⟩,⟨(R u44 Z3085 44),Z6614,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4330 u36 36) u100 100),(R Z7543 u88 88),(R u79 Z786 79)⟩,⟨Z1645,Z5453,Z1645,Z1645⟩,⟨(R u44 Z2466 44),(R Z6119 u74 74),(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u127 Z3250 127),Z6768,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3270 63),Z6838,(R u65 Z23 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4488,Z7648,(R (R Z889 u22 22) u26 26)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5483,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2526 113),(R Z6148 u74 74),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3510,Z7031,(R u65 Z232 65)⟩,⟨(R u86 Z1053 86),Z4772,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2029,(R (R (R Z5754 u36 36) u100 100) u102 102),Z2029,Z2029⟩,⟨Z2700,Z6310,Z2700,Z2700⟩⟩,⟨⟨(R Z403 u88 88),Z3703,(R Z7191 u82 82),(R Z403 u88 88)⟩,⟨(R u90 (R (R Z1339 u74 74) u82 82) 90),Z5066,(R u90 (R (R Z1339 u74 74) u82 82) 90),(R u90 (R (R Z1339 u74 74) u82 82) 90)⟩,⟨Z2153,Z5830,Z2153,Z2153⟩,⟨(R u113 Z2952 113),Z6510,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z690,Z3998,Z7392,Z690⟩,⟨Z1496,Z5257,Z1496,Z1496⟩,⟨Z2354,(R Z6032 u74 74),Z2354,Z2354⟩,⟨(R u63 Z3127 63),Z6663,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3317,(R Z6900 u74 74),(R u1 Z41 1)⟩,⟨Z962,(R (R (R Z4556 u36 36) u100 100) u102 102),Z7696,Z962⟩,⟨(R Z1815 u100 100),(R (R (R Z5608 u36 36) u100 100) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2543 49),(R Z6182 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3561,(R (R Z7085 u74 74) u88 88),(R u86 Z281 86)⟩,⟨Z1142,Z4809,Z1142,Z1142⟩,⟨Z2065,(R (R Z5770 u36 36) u100 100),Z2065,Z2065⟩,⟨(R u118 (R u86 Z2794 86) 118),(R Z6364 u88 88),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨(R Z455 u74 74),Z3747,(R Z7235 u82 82),(R Z455 u74 74)⟩,⟨Z1371,Z5136,Z1371,Z1371⟩,⟨(R u44 Z2197 44),Z5860,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2997,Z6554,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z730 15),Z4142,(R Z7493 u88 88),(R u15 Z730 15)⟩,⟨(R u86 Z1534 86),(R (R Z5275 u36 36) u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2371,Z6067,Z2371,Z2371⟩,⟨Z3196,Z6724,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3392,(R Z6949 u88 88),(R u1 Z103 1)⟩,⟨Z980,(R (R Z4586 u36 36) u100 100),Z7750,Z980⟩,⟨Z1926,(R (R Z5665 u36 36) u100 100),Z1926,Z1926⟩,⟨(R u113 Z2621 113),(R Z6207 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3618,(R Z7118 u74 74),(R u79 Z331 79)⟩,⟨Z1191,(R (R Z4861 u36 36) u100 100),Z1191,Z1191⟩,⟨Z2110,(R (R Z5787 u36 36) u100 100),Z2110,Z2110⟩,⟨(R u127 Z2850 127),(R Z6398 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z551 79),Z3823,(R Z7287 u82 82),(R u79 Z551 79)⟩,⟨(R u90 Z1421 90),(R Z5160 u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),(R Z5960 u74 74),(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨(R u63 Z3037 63),Z6588,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4210,(R Z7515 u88 88),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5312,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2400 u102 102),Z6099,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u118 Z3223 118),(R (R Z6750 u82 82) u88 88),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3460,Z6989,(R (R Z166 u12 12) u36 36)⟩,⟨Z1016,Z4666,Z1016,Z1016⟩,⟨Z1990,(R (R Z5714 u36 36) u100 100),Z1990,Z1990⟩,⟨(R Z2671 u36 36),Z6252,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z372,Z3665,(R Z7157 u74 74),Z372⟩,⟨(R u90 Z1262 90),Z4886,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2137 44),(R Z5807 u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u118 Z2897 118),Z6454,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u15 Z634 15),Z3874,Z7336,(R u15 Z634 15)⟩,⟨Z1447,(R (R Z5212 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2331,Z5999,Z2331,Z2331⟩,⟨(R u44 Z3091 44),Z6619,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4355,(R Z7549 u88 88),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1656 u88 88),Z5458,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2494,(R Z6126 u74 74),Z2494,Z2494⟩,⟨(R u127 Z3254 127),Z6776,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3259 127),(R Z6796 u88 88),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4434 u102 102),(R Z7563 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5465 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2504,(R Z6132 u74 74),Z2504,Z2504⟩⟩,⟨⟨(R u76 Z181 76),Z3488,Z6998,(R u76 Z181 76)⟩,⟨(R Z1021 u88 88),Z4698,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2006,Z5726,Z2006,Z2006⟩,⟨Z2682,Z6264,Z2682,Z2682⟩⟩,⟨⟨Z378,Z3680,(R (R Z7174 u82 82) u88 88),Z378⟩,⟨(R u90 Z1271 90),Z4894,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2142,(R Z5814 u102 102),Z2142,Z2142⟩,⟨(R u49 Z2914 49),Z6467,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z656 79),Z3880,Z7346,(R u79 Z656 79)⟩,⟨Z1468,Z5219,Z1468,Z1468⟩,⟨Z2342,Z6008,Z2342,Z2342⟩,⟨Z3110,Z6632,Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3291 127),Z6860,(R u65 Z28 65)⟩,⟨Z937,(R (R Z4516 u36 36) u100 100),Z7669,Z937⟩,⟨Z1765,Z5496,Z1765,Z1765⟩,⟨(R u113 Z2531 113),(R Z6160 u74 74),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z244,Z3524,(R (R Z7045 u74 74) u82 82),Z244⟩,⟨Z1075,Z4780,Z1075,Z1075⟩,⟨Z2038,(R (R (R Z5759 u36 36) u100 100) u102 102),Z2038,Z2038⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6327,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u1 Z411 1),Z3729,(R (R Z7206 u82 82) u88 88),(R u1 Z411 1)⟩,⟨Z1349,(R (R Z5092 u36 36) u100 100),Z1349,Z1349⟩,⟨Z2168,Z5839,Z2168,Z2168⟩,⟨Z2961,Z6535,Z2961,Z2961⟩⟩,⟨⟨Z706,(R Z4014 u102 102),Z7412,Z706⟩,⟨Z1504,Z5264,Z1504,Z1504⟩,⟨Z2359,Z6042,Z2359,Z2359⟩,⟨(R u127 Z3151 127),Z6690,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3324,(R Z6909 u82 82),(R u65 Z62 65)⟩,⟨Z969,(R (R Z4565 u36 36) u100 100),Z7708,Z969⟩,⟨Z1893,(R (R Z5615 u36 36) u100 100),Z1893,Z1893⟩,⟨(R u49 Z2551 49),(R Z6191 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3585,(R (R Z7092 u74 74) u88 88),(R Z295 u102 102)⟩,⟨Z1168,(R (R Z4839 u36 36) u100 100),Z1168,Z1168⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5775 u36 36) u100 100),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u63 Z2815 63),(R Z6372 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3761,(R Z7242 u82 82),(R (R Z483 u12 12) u26 26)⟩,⟨Z1390,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1390,Z1390⟩,⟨(R Z2236 u108 108),Z5890,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u90 Z3004 90),Z6560,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4154 u102 102),(R Z7501 u88 88),(R u15 Z741 15)⟩,⟨(R u86 Z1540 86),(R Z5282 u102 102),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2381,Z6076,Z2381,Z2381⟩,⟨(R Z3203 u54 54),(R Z6735 u74 74),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3412,(R Z6958 u88 88),(R u65 Z118 65)⟩,⟨Z985,(R Z4606 u102 102),Z7765,Z985⟩,⟨Z1935,Z5681,Z1935,Z1935⟩,⟨(R u113 Z2633 113),(R Z6219 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3637,(R Z7124 u74 74),(R u79 Z343 79)⟩,⟨Z1202,(R (R Z4866 u36 36) u100 100),Z1202,Z1202⟩,⟨Z2119,(R Z5796 u102 102),Z2119,Z2119⟩,⟨Z2878,Z6411,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z608 76),Z3831,(R Z7309 u88 88),(R u76 Z608 76)⟩,⟨Z1429,Z5173,Z1429,Z1429⟩,⟨Z2303,(R Z5974 u88 88),Z2303,Z2303⟩,⟨(R u127 Z3056 127),Z6599,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4234,(R Z7524 u88 88),(R u15 Z760 15)⟩,⟨Z1606,Z5440,Z1606,Z1606⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6108 u74 74),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3237 63),(R Z6756 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3263 127),(R Z6803 u88 88),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4458,Z7633,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5469 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2511 49),(R Z6138 u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3495,Z7009,(R u1 Z200 1)⟩,⟨(R Z1044 u22 22),Z4718,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2015,Z5736,Z2015,Z2015⟩,⟨Z2691,Z6280,Z2691,Z2691⟩⟩,⟨⟨Z386,Z3688,(R Z7179 u82 82),Z386⟩,⟨(R u90 Z1318 90),Z4901,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2146,Z5820,Z2146,Z2146⟩,⟨(R u49 Z2927 49),Z6482,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z660 79),Z3885,Z7355,(R u79 Z660 79)⟩,⟨Z1478,(R (R Z5237 u36 36) u100 100),Z1478,Z1478⟩,⟨Z2347,Z6018,Z2347,Z2347⟩,⟨Z3119,Z6644,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3295 127),Z6882,(R u65 Z34 65)⟩,⟨Z941,Z4534,Z7682,Z941⟩,⟨(R Z1788 u36 36),Z5505,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2535 113),(R Z6170 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z262,Z3543,(R Z7057 u74 74),Z262⟩,⟨(R u118 (R u86 Z1122 86) 118),Z4800,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2045,(R (R Z5763 u36 36) u100 100),Z2045,Z2045⟩,⟨(R u113 Z2743 113),Z6347,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3735,(R (R Z7211 u82 82) u88 88),(R u1 Z424 1)⟩,⟨Z1357,Z5101,Z1357,Z1357⟩,⟨(R (R Z2184 u74 74) u108 108),Z5846,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R Z2988 u26 26),Z6540,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z719 u74 74),Z4030,Z7440,(R Z719 u74 74)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R (R Z5268 u36 36) u100 100) u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2363,Z6050,Z2363,Z2363⟩,⟨(R u127 Z3162 127),Z6700,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨Z88,Z3352,Z6922,Z88⟩,⟨Z973,(R (R Z4572 u36 36) u100 100),Z7729,Z973⟩,⟨Z1912,Z5637,Z1912,Z1912⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6198 u82 82),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3596,(R Z7109 u74 74),(R u15 Z308 15)⟩,⟨(R Z1179 u88 88),Z4852,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2083,(R (R Z5780 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u127 Z2834 127),(R Z6378 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z530 15),Z3765,(R Z7250 u82 82),(R u15 Z530 15)⟩,⟨Z1399,(R (R Z5152 u36 36) u100 100),Z1399,Z1399⟩,⟨Z2241,Z5939,Z2241,Z2241⟩,⟨(R u90 Z3009 90),Z6572,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z745 79),Z4174,(R Z7505 u88 88),(R u79 Z745 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5295,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2390,Z6086,Z2390,Z2390⟩,⟨(R u118 Z3214 118),(R Z6740 u74 74),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3418,Z6974,(R u65 Z129 65)⟩,⟨Z989,Z4630,Z7807,Z989⟩,⟨(R Z1945 u54 54),Z5707,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2645,(R Z6230 u82 82),Z2645,Z2645⟩⟩,⟨⟨Z353,Z3644,(R Z7131 u74 74),Z353⟩,⟨(R Z1208 u22 22),(R Z4874 u102 102),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2128,(R Z5800 u102 102),Z2128,Z2128⟩,⟨(R Z2883 u54 54),Z6420,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z3847,(R Z7313 u88 88),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R u90 Z1433 90),Z5183,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2319,Z5986,Z2319,Z2319⟩,⟨(R u127 Z3063 127),Z6604,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4250,(R Z7532 u88 88),(R u15 Z767 15)⟩,⟨Z1629,Z5447,Z1629,Z1629⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6115 u74 74) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),(R Z6763 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3267 63),Z6832,(R u65 Z20 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z4476 u36 36) u100 100),Z7644,(R (R Z886 u22 22) u26 26)⟩,⟨(R Z1735 u36 36),(R Z5474 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2518 49),(R Z6144 u74 74),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3501,Z7018,(R u65 Z225 65)⟩,⟨Z1049,Z4751,Z1049,Z1049⟩,⟨Z2025,Z5747,Z2025,Z2025⟩,⟨(R Z2697 u100 100),Z6292,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z397,Z3697,(R Z7185 u82 82),Z397⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5062,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u44 Z2150 44),Z5825,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2943 113),Z6495,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z682,(R Z3939 u102 102),Z7374,Z682⟩,⟨Z1493,(R (R Z5248 u36 36) u100 100),Z1493,Z1493⟩,⟨Z2351,Z6028,Z2351,Z2351⟩,⟨(R Z3123 u108 108),Z6659,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3299 127),(R Z6890 u74 74),(R u1 Z38 1)⟩,⟨Z951,Z4546,Z7691,Z951⟩,⟨(R Z1812 u100 100),Z5601,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2539 113),(R (R Z6178 u82 82) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3557,(R Z7081 u74 74),(R Z272 u22 22)⟩,⟨Z1133,(R Z4804 u102 102),Z1133,Z1133⟩,⟨(R Z2052 u36 36),(R (R Z5767 u36 36) u100 100),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z6359 u88 88),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R u65 Z449 65),Z3742,(R Z7228 u82 82),(R u65 Z449 65)⟩,⟨Z1366,Z5125,Z1366,Z1366⟩,⟨(R (R Z2188 u74 74) u108 108),Z5857,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2992,Z6546,Z2992,Z2992⟩⟩,⟨⟨(R Z723 u74 74),Z4046,(R Z7489 u88 88),(R Z723 u74 74)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5272 u36 36) u100 100),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2367,Z6062,Z2367,Z2367⟩,⟨(R u127 Z3166 127),(R Z6713 u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3375,(R Z6946 u88 88),(R u1 Z92 1)⟩,⟨Z977,(R (R Z4580 u36 36) u100 100),Z7742,Z977⟩,⟨(R Z1922 u102 102),Z5659,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2597 49),(R Z6203 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3615,(R Z7114 u74 74),(R u15 Z318 15)⟩,⟨Z1188,Z4857,Z1188,Z1188⟩,⟨Z2107,(R (R Z5784 u36 36) u100 100),Z2107,Z2107⟩,⟨(R u127 Z2846 127),(R Z6388 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3794,(R Z7269 u82 82),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1416 u26 26),(R (R Z5156 u36 36) u100 100),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u44 Z2254 44),(R Z5957 u74 74),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3018,Z6580,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z749 79),Z4196,(R Z7512 u88 88),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5303,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2397,Z6091,Z2397,Z2397⟩,⟨(R u118 Z3220 118),(R Z6747 u74 74),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3455,Z6983,(R Z162 u12 12)⟩,⟨Z1004,Z4650,Z1004,Z1004⟩,⟨Z1978,(R (R Z5711 u36 36) u100 100),Z1978,Z1978⟩,⟨(R Z2668 u36 36),Z6242,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z366,Z3651,(R Z7146 u74 74),Z366⟩,⟨(R Z1256 u26 26),Z4880,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2134,(R Z5804 u102 102),Z2134,Z2134⟩,⟨(R u118 Z2888 118),Z6438,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u15 Z619 15),Z3866,Z7321,(R u15 Z619 15)⟩,⟨(R u76 Z1437 76),Z5209,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2328,Z5994,Z2328,Z2328⟩,⟨Z3086,Z6615,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4332 u36 36) u100 100),(R Z7545 u88 88),(R u79 Z787 79)⟩,⟨(R Z1653 u88 88),(R (R Z5454 u36 36) u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u44 Z2467 44),(R Z6120 u74 74),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u127 Z3251 127),Z6769,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3271 63),Z6841,(R u65 Z24 65)⟩,⟨Z917,Z4498,Z7649,Z917⟩,⟨(R (R Z1760 u100 100) u102 102),Z5490,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2527 113),(R Z6155 u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3517,(R (R Z7037 u74 74) u82 82),(R u65 Z233 65)⟩,⟨(R u86 Z1057 86),Z4773,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2030,(R (R (R Z5755 u36 36) u100 100) u102 102),Z2030,Z2030⟩,⟨(R u49 Z2713 49),Z6311,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3704,(R (R Z7202 u82 82) u88 88),(R Z404 u88 88)⟩,⟨(R u90 (R (R Z1340 u74 74) u82 82) 90),Z5071,(R u90 (R (R Z1340 u74 74) u82 82) 90),(R u90 (R (R Z1340 u74 74) u82 82) 90)⟩,⟨Z2154,Z5831,Z2154,Z2154⟩,⟨(R u113 Z2953 113),Z6519,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z691,Z4002,(R Z7399 u88 88),Z691⟩,⟨Z1497,(R (R Z5258 u36 36) u100 100),Z1497,Z1497⟩,⟨Z2355,(R Z6034 u82 82),Z2355,Z2355⟩,⟨(R u63 Z3128 63),Z6664,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3318,(R Z6901 u82 82),(R u1 Z42 1)⟩,⟨Z964,(R (R Z4558 u36 36) u100 100),Z7697,Z964⟩,⟨Z1817,(R (R Z5610 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u49 Z2544 49),(R Z6184 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z284,Z3575,(R (R Z7087 u74 74) u88 88),Z284⟩,⟨Z1153,Z4810,Z1153,Z1153⟩,⟨Z2066,(R (R Z5771 u36 36) u100 100),Z2066,Z2066⟩,⟨(R u118 (R u86 Z2797 86) 118),(R Z6367 u88 88),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨Z466,Z3749,(R Z7237 u82 82),Z466⟩,⟨Z1376,(R (R Z5138 u36 36) u100 100),Z1376,Z1376⟩,⟨(R u44 Z2198 44),Z5861,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u90 Z2998 90),Z6555,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z731 15),Z4144,(R Z7494 u88 88),(R u15 Z731 15)⟩,⟨(R u86 Z1535 86),(R (R Z5276 u36 36) u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2375,Z6068,Z2375,Z2375⟩,⟨(R Z3198 u54 54),Z6727,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3393,(R Z6951 u88 88),(R u1 Z104 1)⟩,⟨Z981,(R (R Z4588 u36 36) u100 100),Z7751,Z981⟩,⟨Z1928,(R (R Z5668 u36 36) u100 100),Z1928,Z1928⟩,⟨(R u113 Z2622 113),(R Z6210 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3619,(R Z7119 u74 74),(R u79 Z334 79)⟩,⟨Z1192,(R (R Z4862 u36 36) u100 100),Z1192,Z1192⟩,⟨Z2112,(R (R Z5788 u36 36) u100 100),Z2112,Z2112⟩,⟨(R u127 Z2852 127),(R Z6399 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z555 79),Z3826,(R Z7291 u82 82),(R u79 Z555 79)⟩,⟨(R u90 Z1422 90),(R Z5161 u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),(R Z5962 u82 82),(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,⟨(R u127 Z3045 127),Z6590,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4212,(R Z7518 u88 88),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5432,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2401,(R (R Z6102 u74 74) u82 82),Z2401,Z2401⟩,⟨Z3226,(R Z6752 u82 82),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3462,Z6993,(R (R Z167 u12 12) u36 36)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4668,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2001,(R (R Z5715 u36 36) u100 100),Z2001,Z2001⟩,⟨(R Z2672 u36 36),Z6254,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z374,Z3666,(R Z7162 u74 74),Z374⟩,⟨(R u90 Z1264 90),Z4890,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2138 44),(R Z5809 u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u118 Z2899 118),Z6455,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u79 Z645 79),Z3875,Z7340,(R u79 Z645 79)⟩,⟨Z1452,(R Z5213 u102 102),Z1452,Z1452⟩,⟨Z2338,Z6000,Z2338,Z2338⟩,⟨Z3099,Z6620,Z3099,Z3099⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4360,(R Z7551 u88 88),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1657 u88 88),Z5460,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2495,(R Z6127 u74 74),Z2495,Z2495⟩,⟨(R u127 Z3255 127),Z6778,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3260 127),(R Z6798 u88 88),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4438,(R Z7565 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5466 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2505 u108 108),(R Z6134 u74 74),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u76 Z184 76),Z3489,Z7000,(R u76 Z184 76)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4706,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2007,Z5727,Z2007,Z2007⟩,⟨Z2684,Z6270,Z2684,Z2684⟩⟩,⟨⟨Z379,Z3682,(R Z7176 u82 82),Z379⟩,⟨Z1277,Z4898,Z1277,Z1277⟩,⟨Z2143,Z5817,Z2143,Z2143⟩,⟨(R u49 Z2920 49),Z6470,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z657 79),Z3881,Z7349,(R u79 Z657 79)⟩,⟨Z1469,Z5220,Z1469,Z1469⟩,⟨Z2343,Z6014,Z2343,Z2343⟩,⟨Z3112,Z6639,Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3292 127),Z6862,(R u65 Z29 65)⟩,⟨Z938,(R Z4518 u102 102),Z7670,Z938⟩,⟨Z1785,Z5499,Z1785,Z1785⟩,⟨(R u113 Z2532 113),(R Z6166 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z247,Z3536,(R (R Z7050 u74 74) u82 82),Z247⟩,⟨(R u86 Z1110 86),Z4781,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2039,(R (R (R Z5760 u36 36) u100 100) u102 102),Z2039,Z2039⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6328,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3730,(R (R Z7207 u82 82) u88 88),(R u1 Z414 1)⟩,⟨Z1350,Z5095,Z1350,Z1350⟩,⟨Z2170,Z5840,Z2170,Z2170⟩,⟨Z2965,Z6536,Z2965,Z2965⟩⟩,⟨⟨Z707,Z4018,Z7423,Z707⟩,⟨Z1510,Z5265,Z1510,Z1510⟩,⟨Z2360,Z6043,Z2360,Z2360⟩,⟨(R u127 Z3152 127),Z6691,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3325,(R Z6910 u82 82),(R u65 Z65 65)⟩,⟨Z970,(R (R Z4566 u36 36) u100 100),Z7714,Z970⟩,⟨Z1894,(R (R Z5616 u36 36) u100 100),Z1894,Z1894⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6194 u82 82),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨Z300,Z3589,(R (R Z7094 u74 74) u88 88),Z300⟩,⟨Z1171,Z4845,Z1171,Z1171⟩,⟨(R Z2080 u102 102),(R (R Z5776 u36 36) u100 100),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u63 Z2821 63),(R Z6373 u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z484 u26 26),Z3762,(R Z7244 u82 82),(R Z484 u26 26)⟩,⟨Z1392,(R (R Z5149 u36 36) u100 100),Z1392,Z1392⟩,⟨(R Z2237 u108 108),Z5911,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3005,Z6566,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z742 79),(R Z4156 u102 102),(R Z7502 u88 88),(R u79 Z742 79)⟩,⟨(R u86 Z1541 86),(R Z5284 u102 102),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2384,Z6078,Z2384,Z2384⟩,⟨(R u118 Z3208 118),(R Z6736 u74 74),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3413,Z6971,(R u65 Z126 65)⟩,⟨Z986,(R Z4610 u102 102),Z7767,Z986⟩,⟨Z1937,Z5689,Z1937,Z1937⟩,⟨(R u113 Z2634 113),(R Z6220 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3639,(R Z7125 u74 74),(R u79 Z344 79)⟩,⟨(R Z1203 u22 22),(R (R Z4867 u36 36) u100 100),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2121,(R Z5797 u102 102),Z2121,Z2121⟩,⟨(R Z2880 u54 54),Z6412,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z3832,(R Z7310 u88 88),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u76 Z1430 76),Z5174,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2304,(R Z5975 u88 88),Z2304,Z2304⟩,⟨(R u127 Z3057 127),Z6600,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4238,(R Z7527 u88 88),(R u15 Z761 15)⟩,⟨Z1617,Z5443,Z1617,Z1617⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6110 u74 74),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3238 63),(R Z6757 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3264,Z6822,(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4466,Z7634,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1712,(R (R Z5470 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2512 49),(R Z6139 u74 74),(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3496,Z7010,(R u1 Z201 1)⟩,⟨(R Z1045 u22 22),Z4722,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2016,Z5739,Z2016,Z2016⟩,⟨(R Z2694 u100 100),Z6284,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z390,Z3691,(R Z7180 u82 82),Z390⟩,⟨(R u90 Z1321 90),Z5058,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u44 Z2147 44),Z5821,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u49 Z2929 49),Z6483,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z669,Z3886,Z7359,Z669⟩,⟨Z1490,Z5240,Z1490,Z1490⟩,⟨Z2348,Z6025,Z2348,Z2348⟩,⟨(R Z3120 u108 108),Z6651,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3296 127),(R (R Z6884 u74 74) u82 82),Z35⟩,⟨Z948,Z4538,Z7688,Z948⟩,⟨(R Z1789 u36 36),(R (R Z5588 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2536 113),(R Z6172 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z265,Z3547,(R Z7065 u74 74),Z265⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4801,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2046,(R (R Z5764 u36 36) u100 100),Z2046,Z2046⟩,⟨(R u113 Z2745 113),(R Z6350 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3738,(R (R Z7212 u82 82) u88 88),(R u1 Z426 1)⟩,⟨Z1361,Z5116,Z1361,Z1361⟩,⟨(R (R Z2185 u74 74) u108 108),Z5847,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R Z2989 u26 26),Z6542,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z720 u74 74),Z4034,Z7443,(R Z720 u74 74)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5269 u36 36) u100 100),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2364,Z6054,Z2364,Z2364⟩,⟨(R u127 Z3163 127),Z6706,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3357,Z6925,(R u1 Z89 1)⟩,⟨Z974,(R (R Z4574 u36 36) u100 100),Z7733,Z974⟩,⟨(R Z1918 u102 102),Z5639,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6199 u82 82),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3602,(R Z7110 u74 74),(R u15 Z309 15)⟩,⟨(R Z1180 u88 88),Z4853,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2084,(R (R Z5781 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u127 Z2837 127),(R Z6379 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3771,(R Z7254 u82 82),(R u15 Z531 15)⟩,⟨Z1401,(R (R Z5153 u36 36) u100 100),Z1401,Z1401⟩,⟨(R u44 Z2243 44),Z5943,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u90 Z3010 90),Z6576,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z746 79),Z4178,(R Z7508 u88 88),(R u79 Z746 79)⟩,⟨(R u90 Z1545 90),Z5296,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2393,Z6087,Z2393,Z2393⟩,⟨Z3215,(R Z6741 u74 74),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3420,Z6975,(R u65 Z130 65)⟩,⟨Z990,Z4634,Z7827,Z990⟩,⟨(R Z1948 u54 54),(R (R (R Z5708 u36 36) u100 100) u102 102),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2647,(R Z6231 u82 82),Z2647,Z2647⟩⟩,⟨⟨Z354,Z3645,(R Z7133 u74 74),Z354⟩,⟨Z1235,Z4876,Z1235,Z1235⟩,⟨Z2130,(R Z5801 u102 102),Z2130,Z2130⟩,⟨Z2884,Z6424,Z2884,Z2884⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3848,(R Z7316 u88 88),(R (R u76 Z616 76) u108 108)⟩,⟨(R u90 (R u76 Z1434 76) 90),Z5186,(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨Z2321,Z5990,Z2321,Z2321⟩,⟨Z3068,Z6607,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z768 15),Z4326,(R Z7539 u88 88),(R u15 Z768 15)⟩,⟨Z1630,Z5450,Z1630,Z1630⟩,⟨Z2454,(R (R Z6116 u74 74) u88 88),Z2454,Z2454⟩,⟨(R u127 Z3248 127),(R Z6765 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3268 63),Z6835,(R u65 Z21 65)⟩,⟨(R Z887 u22 22),(R Z4478 u102 102),Z7645,(R Z887 u22 22)⟩,⟨(R Z1736 u36 36),(R Z5477 u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2524 49),(R Z6146 u74 74),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3505,Z7019,(R u65 Z226 65)⟩,⟨(R u86 Z1051 86),(R (R Z4758 u36 36) u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2027,Z5749,Z2027,Z2027⟩,⟨(R Z2698 u100 100),(R Z6295 u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R Z400 u88 88),Z3699,(R Z7187 u82 82),(R Z400 u88 88)⟩,⟨(R u90 (R Z1337 u74 74) 90),(R (R Z5063 u36 36) u100 100),(R u90 (R Z1337 u74 74) 90),(R u90 (R Z1337 u74 74) 90)⟩,⟨(R u44 Z2151 44),Z5826,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2946 113),Z6500,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z688,Z3978,Z7379,Z688⟩,⟨Z1494,(R Z5249 u102 102),Z1494,Z1494⟩,⟨Z2352,(R Z6030 u74 74),Z2352,Z2352⟩,⟨Z3124,Z6660,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3300 127),(R Z6894 u74 74),(R u1 Z39 1)⟩,⟨Z952,Z4550,Z7693,Z952⟩,⟨(R Z1813 u100 100),Z5605,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2540 113),(R (R Z6179 u82 82) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z275,Z3559,(R (R Z7083 u74 74) u88 88),Z275⟩,⟨Z1136,Z4806,Z1136,Z1136⟩,⟨(R Z2055 u36 36),(R (R Z5768 u36 36) u100 100),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u118 Z2790 118),(R Z6362 u88 88),(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u65 Z450 65),Z3745,(R Z7231 u82 82),(R u65 Z450 65)⟩,⟨Z1367,(R (R Z5128 u36 36) u100 100),Z1367,Z1367⟩,⟨Z2189,Z5858,Z2189,Z2189⟩,⟨Z2994,Z6547,Z2994,Z2994⟩⟩,⟨⟨(R u15 Z726 15),Z4122,(R Z7490 u88 88),(R u15 Z726 15)⟩,⟨(R u90 Z1532 90),(R (R Z5273 u36 36) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2368,Z6063,Z2368,Z2368⟩,⟨Z3175,(R Z6714 u82 82),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3378,(R Z6947 u88 88),(R u1 Z100 1)⟩,⟨Z978,(R (R Z4582 u36 36) u100 100),Z7744,Z978⟩,⟨Z1923,(R (R (R Z5663 u36 36) u100 100) u102 102),Z1923,Z1923⟩,⟨(R u49 Z2598 49),(R Z6204 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3616,(R Z7115 u74 74),(R u15 Z320 15)⟩,⟨Z1189,(R (R (R Z4859 u36 36) u100 100) u102 102),Z1189,Z1189⟩,⟨Z2108,(R (R Z5785 u36 36) u100 100),Z2108,Z2108⟩,⟨(R u127 Z2847 127),(R Z6390 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3799,(R Z7274 u82 82),(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5158 u102 102),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z5958 u74 74),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3024 63),Z6586,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4202,(R Z7513 u88 88),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5306,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2398 u102 102),Z6092,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u118 Z3221 118),(R Z6748 u82 82),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3456,Z6985,(R Z164 u36 36)⟩,⟨Z1005,Z4658,Z1005,Z1005⟩,⟨Z1983,(R (R Z5712 u36 36) u100 100),Z1983,Z1983⟩,⟨Z2669,Z6244,Z2669,Z2669⟩⟩,⟨⟨Z367,Z3661,(R Z7151 u74 74),Z367⟩,⟨(R Z1259 u26 26),Z4883,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2135,(R Z5805 u102 102),Z2135,Z2135⟩,⟨Z2891,Z6440,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z621 15),Z3868,Z7332,(R u15 Z621 15)⟩,⟨(R u76 Z1439 76),Z5210,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2329,Z5996,Z2329,Z2329⟩,⟨(R u44 Z3087 44),Z6616,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z788 79),Z4353,(R Z7546 u88 88),(R u79 Z788 79)⟩,⟨(R Z1654 u88 88),(R Z5455 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u44 Z2472 44),(R Z6122 u74 74),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨(R u127 Z3252 127),Z6771,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3272 63),Z6845,(R u65 Z25 65)⟩,⟨Z922,Z4502,Z7651,Z922⟩,⟨(R (R Z1761 u100 100) u102 102),Z5491,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2528 113),(R Z6156 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3519,(R (R (R Z7039 u74 74) u82 82) u88 88),(R u65 Z237 65)⟩,⟨(R u86 Z1058 86),(R (R Z4774 u36 36) u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2032,(R (R (R Z5756 u36 36) u100 100) u102 102),Z2032,Z2032⟩,⟨(R u49 Z2719 49),Z6312,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z405 u88 88),Z3706,(R (R Z7203 u82 82) u88 88),(R Z405 u88 88)⟩,⟨Z1341,Z5072,Z1341,Z1341⟩,⟨Z2155,Z5833,Z2155,Z2155⟩,⟨(R u113 Z2955 113),Z6522,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z693,Z4006,(R Z7400 u88 88),Z693⟩,⟨Z1499,(R Z5259 u102 102),Z1499,Z1499⟩,⟨Z2356,(R Z6035 u82 82),Z2356,Z2356⟩,⟨(R u63 Z3136 63),Z6670,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3319,(R (R Z6903 u82 82) u88 88),(R u1 Z43 1)⟩,⟨Z965,(R (R Z4560 u36 36) u100 100),Z7698,Z965⟩,⟨Z1871,(R (R Z5611 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u49 Z2545 49),(R Z6186 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3578,(R (R Z7088 u74 74) u88 88),(R u86 Z285 86)⟩,⟨Z1154,Z4827,Z1154,Z1154⟩,⟨Z2076,(R (R Z5772 u36 36) u100 100),Z2076,Z2076⟩,⟨(R u118 (R Z2800 u102 102) 118),(R Z6368 u88 88),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3756,(R Z7238 u82 82),(R (R Z480 u12 12) u26 26)⟩,⟨Z1382,Z5142,Z1382,Z1382⟩,⟨Z2229,Z5869,Z2229,Z2229⟩,⟨(R u90 Z3001 90),Z6556,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z732 15),Z4146,(R Z7495 u88 88),(R u15 Z732 15)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5277 u102 102),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2377,Z6071,Z2377,Z2377⟩,⟨Z3200,(R (R Z6731 u74 74) u82 82),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3395,(R Z6952 u88 88),(R u65 Z115 65)⟩,⟨Z982,(R Z4590 u102 102),Z7753,Z982⟩,⟨Z1929,(R (R Z5669 u36 36) u100 100),Z1929,Z1929⟩,⟨(R u113 Z2623 113),(R Z6211 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3620,(R Z7120 u74 74),(R u79 Z335 79)⟩,⟨Z1199,(R (R Z4863 u36 36) u100 100),Z1199,Z1199⟩,⟨Z2113,(R Z5789 u102 102),Z2113,Z2113⟩,⟨Z2855,(R Z6400 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z556 79),Z3827,(R Z7293 u88 88),(R u79 Z556 79)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5163 u102 102),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),Z5966,(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,⟨(R u127 Z3049 127),Z6591,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4214 u36 36) u100 100),(R Z7519 u88 88),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5433 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6103 u74 74) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3232 63),(R Z6753 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3464,Z6994,(R u76 Z172 76)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4678,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2002,(R (R Z5716 u36 36) u100 100),Z2002,Z2002⟩,⟨(R Z2673 u36 36),Z6255,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z375,Z3670,(R Z7167 u74 74),Z375⟩,⟨(R u90 Z1265 90),Z4891,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2139 44),(R Z5810 u102 102),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2902,Z6456,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z646 79),Z3877,Z7343,(R u79 Z646 79)⟩,⟨Z1456,Z5214,Z1456,Z1456⟩,⟨Z2339,Z6003,Z2339,Z2339⟩,⟨Z3101,Z6627,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z792 79),Z4422,(R Z7554 u88 88),(R u79 Z792 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5461,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2501 u108 108),(R Z6128 u74 74),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3256 127),Z6792,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3261 127),(R Z6799 u88 88),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4450,Z7578,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5467 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2509 49),(R Z6135 u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3491,Z7001,(R Z190 u100 100)⟩,⟨Z1023,Z4710,Z1023,Z1023⟩,⟨Z2009,Z5734,Z2009,Z2009⟩,⟨Z2686,Z6271,Z2686,Z2686⟩⟩,⟨⟨Z380,Z3684,(R Z7177 u82 82),Z380⟩,⟨Z1287,Z4899,Z1287,Z1287⟩,⟨Z2144,Z5818,Z2144,Z2144⟩,⟨(R u49 Z2921 49),Z6472,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z658 79),Z3882,Z7350,(R u79 Z658 79)⟩,⟨Z1470,Z5221,Z1470,Z1470⟩,⟨Z2344,Z6015,Z2344,Z2344⟩,⟨Z3115,Z6640,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3293 127),Z6865,(R u65 Z30 65)⟩,⟨Z939,(R Z4520 u102 102),Z7672,Z939⟩,⟨(R Z1786 u36 36),Z5503,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2533 113),(R Z6167 u74 74),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z251,Z3540,(R (R Z7052 u74 74) u82 82),Z251⟩,⟨(R u118 (R u86 Z1111 86) 118),Z4782,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2040,(R (R Z5761 u36 36) u100 100),Z2040,Z2040⟩,⟨(R u113 Z2738 113),Z6336,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3732,(R (R Z7208 u82 82) u88 88),(R u1 Z415 1)⟩,⟨Z1355,Z5098,Z1355,Z1355⟩,⟨Z2179,Z5843,Z2179,Z2179⟩,⟨Z2977,Z6538,Z2977,Z2977⟩⟩,⟨⟨Z712,Z4022,Z7434,Z712⟩,⟨Z1516,Z5266,Z1516,Z1516⟩,⟨Z2361,(R Z6046 u88 88),Z2361,Z2361⟩,⟨(R u127 Z3153 127),Z6692,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3326,(R Z6914 u82 82),(R u65 Z68 65)⟩,⟨Z971,(R (R Z4568 u36 36) u100 100),Z7715,Z971⟩,⟨Z1897,Z5626,Z1897,Z1897⟩,⟨(R u113 Z2569 113),(R Z6195 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3591,(R Z7107 u74 74),(R u15 Z302 15)⟩,⟨(R Z1176 u88 88),(R (R Z4849 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2081 u100 100),(R (R Z5777 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z2824 63),(R Z6374 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z3763,(R Z7245 u82 82),(R (R Z485 u12 12) u26 26)⟩,⟨Z1393,(R (R Z5150 u36 36) u100 100),Z1393,Z1393⟩,⟨(R Z2238 u108 108),Z5914,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u90 Z3006 90),Z6567,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z743 79),Z4158,(R Z7503 u88 88),(R u79 Z743 79)⟩,⟨Z1542,Z5287,Z1542,Z1542⟩,⟨Z2386,Z6079,Z2386,Z2386⟩,⟨(R u118 Z3211 118),(R Z6737 u74 74),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3415,Z6972,(R u65 Z127 65)⟩,⟨Z987,(R Z4616 u102 102),Z7799,Z987⟩,⟨Z1939,Z5694,Z1939,Z1939⟩,⟨(R u113 Z2635 113),(R Z6222 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3641,(R Z7127 u74 74),(R u79 Z346 79)⟩,⟨(R Z1204 u22 22),(R Z4870 u102 102),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2122,(R Z5798 u102 102),Z2122,Z2122⟩,⟨(R Z2881 u54 54),Z6416,(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z3842,(R Z7311 u88 88),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨(R u90 Z1431 90),Z5177,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2316,Z5978,Z2316,Z2316⟩,⟨(R u127 Z3061 127),Z6602,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4242,(R Z7528 u88 88),(R u15 Z762 15)⟩,⟨Z1624,(R (R Z5444 u36 36) u100 100),Z1624,Z1624⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6112 u74 74),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3239 63),(R Z6760 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3265 63),Z6826,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4470,Z7636,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1733 u36 36),(R (R Z5471 u36 36) u100 100),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2514 49),(R Z6140 u74 74),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3498,Z7012,(R u1 Z213 1)⟩,⟨(R Z1046 u22 22),Z4726,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2022,Z5740,Z2022,Z2022⟩,⟨Z2695,Z6290,Z2695,Z2695⟩⟩,⟨⟨Z392,Z3692,(R Z7181 u82 82),Z392⟩,⟨(R u90 Z1327 90),Z5060,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u44 Z2148 44),Z5823,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u49 Z2932 49),Z6491,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z671,Z3895,Z7370,Z671⟩,⟨Z1491,Z5246,Z1491,Z1491⟩,⟨Z2349,Z6026,Z2349,Z2349⟩,⟨(R Z3121 u108 108),Z6652,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3297 127),(R (R Z6887 u74 74) u88 88),(R u1 Z36 1)⟩,⟨Z949,Z4542,Z7689,Z949⟩,⟨Z1791,Z5591,Z1791,Z1791⟩,⟨(R u113 Z2537 113),(R Z6174 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3553,(R Z7067 u74 74),(R Z268 u22 22)⟩,⟨Z1129,Z4802,Z1129,Z1129⟩,⟨Z2050,(R (R Z5765 u36 36) u100 100),Z2050,Z2050⟩,⟨(R u118 Z2781 118),(R Z6354 u88 88),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u65 Z446 65),Z3739,(R (R Z7214 u82 82) u88 88),(R u65 Z446 65)⟩,⟨Z1363,(R (R Z5117 u36 36) u100 100),Z1363,Z1363⟩,⟨(R (R Z2186 u74 74) u108 108),Z5849,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R Z2990 u26 26),Z6543,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z721,Z4038,Z7446,Z721⟩,⟨(R u90 Z1527 90),(R (R Z5270 u36 36) u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2365,Z6055,Z2365,Z2365⟩,⟨(R u127 Z3164 127),Z6707,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3359,Z6928,(R u1 Z90 1)⟩,⟨Z975,(R (R Z4576 u36 36) u100 100),Z7734,Z975⟩,⟨(R Z1919 u102 102),Z5652,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2575 113),(R Z6200 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3613,(R Z7111 u74 74),(R u15 Z315 15)⟩,⟨Z1181,Z4855,Z1181,Z1181⟩,⟨Z2104,(R (R Z5782 u36 36) u100 100),Z2104,Z2104⟩,⟨(R u127 Z2840 127),(R Z6386 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3774,(R Z7256 u82 82),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1403,(R (R Z5154 u36 36) u100 100),Z1403,Z1403⟩,⟨(R u44 Z2245 44),Z5954,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u90 Z3011 90),Z6578,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z747 79),Z4186,(R Z7509 u88 88),(R u79 Z747 79)⟩,⟨(R u86 Z1546 86),Z5297,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2395 u102 102),Z6088,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u118 Z3217 118),(R Z6744 u74 74),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨Z139,Z3451,Z6978,Z139⟩,⟨Z992,Z4638,Z7831,Z992⟩,⟨(R Z1950 u54 54),(R (R Z5709 u36 36) u100 100),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2662,(R Z6232 u82 82),Z2662,Z2662⟩⟩,⟨⟨Z359,Z3647,(R Z7136 u74 74),Z359⟩,⟨Z1247,Z4877,Z1247,Z1247⟩,⟨Z2131,(R Z5802 u102 102),Z2131,Z2131⟩,⟨(R Z2885 u54 54),Z6428,(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z3854,(R Z7317 u88 88),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨(R u90 Z1435 90),Z5189,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2326,Z5991,Z2326,Z2326⟩,⟨Z3071,Z6608,Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4328,(R Z7542 u88 88),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1631,Z5451,Z1631,Z1631⟩,⟨(R u44 Z2465 44),(R Z6118 u74 74),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3249 127),Z6767,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3269 63),Z6836,(R u65 Z22 65)⟩,⟨(R Z888 u26 26),Z4482,Z7646,(R Z888 u26 26)⟩,⟨Z1737,(R Z5478 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2525 113),(R Z6147 u74 74),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3506,Z7026,(R u65 Z227 65)⟩,⟨(R u86 Z1052 86),Z4769,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2028,(R (R (R Z5753 u36 36) u100 100) u102 102),Z2028,Z2028⟩,⟨(R Z2699 u100 100),Z6300,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R Z402 u88 88),Z3701,(R (R Z7188 u82 82) u88 88),(R Z402 u88 88)⟩,⟨(R u90 (R (R Z1338 u74 74) u82 82) 90),(R Z5064 u102 102),(R u90 (R (R Z1338 u74 74) u82 82) 90),(R u90 (R (R Z1338 u74 74) u82 82) 90)⟩,⟨(R u44 Z2152 44),Z5827,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2947 113),Z6507,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z689,Z3982,Z7380,Z689⟩,⟨Z1495,Z5251,Z1495,Z1495⟩,⟨Z2353,(R Z6031 u74 74),Z2353,Z2353⟩,⟨(R u63 Z3126 63),Z6662,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3316,(R Z6898 u74 74),(R u1 Z40 1)⟩,⟨Z961,(R (R (R Z4554 u36 36) u100 100) u102 102),Z7694,Z961⟩,⟨(R Z1814 u100 100),Z5607,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2541,(R (R Z6180 u82 82) u88 88),Z2541,Z2541⟩⟩,⟨⟨(R u86 Z276 86),Z3560,(R (R Z7084 u74 74) u88 88),(R u86 Z276 86)⟩,⟨Z1141,Z4807,Z1141,Z1141⟩,⟨Z2064,(R (R Z5769 u36 36) u100 100),Z2064,Z2064⟩,⟨(R u118 (R u86 Z2792 86) 118),(R Z6363 u88 88),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨(R u65 Z452 65),Z3746,(R Z7234 u82 82),(R u65 Z452 65)⟩,⟨Z1369,Z5134,Z1369,Z1369⟩,⟨(R u44 Z2191 44),Z5859,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u90 Z2995 90),Z6548,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z728 15),Z4138,(R Z7491 u88 88),(R u15 Z728 15)⟩,⟨(R u90 Z1533 90),(R (R Z5274 u36 36) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2370,Z6064,Z2370,Z2370⟩,⟨Z3177,Z6720,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3380,(R Z6948 u88 88),(R u1 Z102 1)⟩,⟨Z979,(R (R Z4584 u36 36) u100 100),Z7745,Z979⟩,⟨Z1925,(R (R Z5664 u36 36) u100 100),Z1925,Z1925⟩,⟨(R u49 Z2610 49),(R Z6206 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3617,(R Z7117 u74 74),(R u79 Z328 79)⟩,⟨Z1190,(R (R Z4860 u36 36) u100 100),Z1190,Z1190⟩,⟨Z2109,(R (R Z5786 u36 36) u100 100),Z2109,Z2109⟩,⟨(R u127 Z2849 127),(R Z6391 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z550 79),Z3800,(R Z7275 u82 82),(R u79 Z550 79)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5159 u102 102),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),(R Z5959 u74 74),(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨(R u63 Z3025 63),Z6587,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4206,(R Z7514 u88 88),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5307,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2399 u102 102),Z6098,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3222,(R Z6749 u82 82),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3458,Z6986,(R (R Z165 u12 12) u36 36)⟩,⟨Z1006,Z4662,Z1006,Z1006⟩,⟨Z1989,(R (R Z5713 u36 36) u100 100),Z1989,Z1989⟩,⟨(R Z2670 u36 36),Z6248,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z369,Z3663,(R Z7154 u74 74),Z369⟩,⟨(R Z1260 u26 26),Z4885,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2136,(R Z5806 u102 102),Z2136,Z2136⟩,⟨(R u118 Z2896 118),Z6448,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u15 Z622 15),Z3873,Z7333,(R u15 Z622 15)⟩,⟨(R u76 Z1440 76),Z5211,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2330,Z5998,Z2330,Z2330⟩,⟨(R u44 Z3088 44),Z6618,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4354,(R Z7548 u88 88),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1655,Z5457,Z1655,Z1655⟩,⟨Z2478,(R Z6123 u74 74),Z2478,Z2478⟩,⟨(R u127 Z3253 127),Z6772,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3273 63),Z6855,(R u65 Z26 65)⟩,⟨Z934,Z4510,Z7656,Z934⟩,⟨(R Z1762 u100 100),Z5492,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2529 113),(R Z6158 u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3521,(R (R Z7041 u74 74) u82 82),(R u65 Z238 65)⟩,⟨(R u86 Z1059 86),(R Z4775 u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2033,(R (R (R Z5757 u36 36) u100 100) u102 102),Z2033,Z2033⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6316,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z406,Z3725,(R (R Z7204 u82 82) u88 88),Z406⟩,⟨Z1343,Z5090,Z1343,Z1343⟩,⟨Z2156,Z5835,Z2156,Z2156⟩,⟨(R u113 Z2956 113),Z6531,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z694,(R (R Z4010 u36 36) u100 100),(R Z7404 u88 88),Z694⟩,⟨Z1500,Z5260,Z1500,Z1500⟩,⟨Z2357,Z6039,Z2357,Z2357⟩,⟨(R u63 Z3137 63),Z6671,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3320,(R Z6905 u82 82),(R u1 Z44 1)⟩,⟨Z966,(R (R Z4562 u36 36) u100 100),Z7705,Z966⟩,⟨Z1873,(R (R Z5613 u36 36) u100 100),Z1873,Z1873⟩,⟨(R u49 Z2549 49),(R Z6187 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3579,(R (R Z7089 u74 74) u88 88),(R u86 Z287 86)⟩,⟨Z1155,(R (R Z4828 u36 36) u100 100),Z1155,Z1155⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z5773 u36 36) u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2806,(R Z6370 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R Z481 u12 12),Z3758,(R Z7239 u82 82),(R Z481 u12 12)⟩,⟨Z1388,Z5144,Z1388,Z1388⟩,⟨Z2230,Z5879,Z2230,Z2230⟩,⟨Z3002,Z6558,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4150 u36 36) u100 100),(R Z7497 u88 88),(R u15 Z734 15)⟩,⟨(R u90 Z1538 90),(R Z5278 u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2378,Z6072,Z2378,Z2378⟩,⟨(R Z3201 u54 54),(R Z6732 u74 74),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3397,(R Z6955 u88 88),(R u65 Z116 65)⟩,⟨Z983,(R Z4598 u102 102),Z7755,Z983⟩,⟨Z1931,(R (R Z5670 u36 36) u100 100),Z1931,Z1931⟩,⟨(R u113 Z2624 113),(R Z6212 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3632,(R Z7121 u74 74),(R u79 Z340 79)⟩,⟨Z1200,(R (R Z4864 u36 36) u100 100),Z1200,Z1200⟩,⟨Z2115,(R Z5790 u102 102),Z2115,Z2115⟩,⟨Z2859,Z6406,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z557 79),Z3829,(R Z7307 u88 88),(R u79 Z557 79)⟩,⟨(R u90 Z1424 90),(R Z5164 u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2295,Z5968,Z2295,Z2295⟩,⟨(R u127 Z3050 127),Z6592,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4216 u36 36) u100 100),(R Z7521 u88 88),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5436,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6104 u74 74) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),(R Z6754 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3465,Z6995,(R u76 Z175 76)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4680,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2003,(R Z5719 u102 102),Z2003,Z2003⟩,⟨Z2678,Z6256,Z2678,Z2678⟩⟩,⟨⟨Z376,Z3672,(R Z7169 u74 74),Z376⟩,⟨(R u90 Z1267 90),Z4892,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2140 44),(R Z5812 u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2910 u88 88),Z6460,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z647 79),Z3878,Z7344,(R u79 Z647 79)⟩,⟨Z1464,Z5215,Z1464,Z1464⟩,⟨Z2340,Z6006,Z2340,Z2340⟩,⟨Z3106,Z6628,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z793 79),Z4426,(R Z7556 u88 88),(R u79 Z793 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5463,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2502 u108 108),(R Z6130 u74 74),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3257 127),(R Z6794 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37561 ok37561)
