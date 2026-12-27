import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s37658 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 114852675792889672121417788) (lf 122609640030264) (lf 57349)) (node (lf 86441664369572614215221262) (lf 1116999920173121560) (lf 7305757421183091310630) (lf 86441664369572614215221262)) (node (lf 565315) (lf 123155503644696) (lf 565315) (lf 565315)) (node (lf 106390194929471084095471648) (lf 116562057658446) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 22541666230281) (lf 3178761) (lf 1062963874087403600) (lf 22541666230281)) (node (lf 1035927981061849222) (lf 1008913531397734458) (lf 8117450201319434911804) (lf 1035927981061849222)) (node (lf 59929625468997) (lf 1008892084881031196) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040911015) (lf 1004392885984198664) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697059469) (lf 3260741) (lf 8707601870102859120652) (lf 114908697059469)) (node (lf 61026049777679) (lf 684626311284719632) (lf 61026049777679) (lf 61026049777679)) (node (lf 8929206034056095482002) (lf 864793387331960878) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194347) (lf 860285395295158292) (lf 16175194347) (lf 16175194347))) (node (node (lf 14429642887) (lf 3277173) (lf 8560054943508725055508) (lf 14429642887)) (node (lf 66524279136297) (lf 1134986279256686608) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825608357357961242) (lf 981884780365316150) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664461525) (lf 936853736994242598) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1597575) (lf 9445872510601273245884) (lf 990896933999181884) (lf 1597575)) (node (lf 1318945) (lf 1080971123422527516) (lf 990885382684344362) (lf 1318945)) (node (lf 125358554259650) (lf 8855419023669752184856) (lf 125358554259650) (lf 125358554259650)) (node (lf 1925349) (lf 1080977167783411788) (lf 1925349) (lf 1925349))) (node (node (lf 1138699) (lf 3522841) (lf 1099000919389798492) (lf 1138699)) (node (lf 57728185999397) (lf 1135012670153392192) (lf 8560280145480326545468) (lf 57728185999397)) (node (lf 131405666967751) (lf 1008898681950552104) (lf 131405666967751) (lf 131405666967751)) (node (lf 132506789404841) (lf 936853734980976648) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5570207763) (lf 3457359) (lf 882782497342423052) (lf 5570207763)) (node (lf 925713) (lf 9150287701274697891856) (lf 925713) (lf 925713)) (node (lf 121510330785989) (lf 622638) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192074449) (lf 1004418175557320724) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3959660571) (lf 3506557) (lf 8707745989688981749780) (lf 3959660571)) (node (lf 138001394393267) (lf 6715317487938654404632) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398294605) (lf 123157785346106) (lf 51133398294605) (lf 51133398294605)) (node (lf 16577880247) (lf 882810541734133802) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630683653) (lf 1958111) (lf 1004423676336767044) (lf 4630683653)) (node (lf 15100813465) (lf 1597486) (lf 8560226092389193351210) (lf 15100813465)) (node (lf 50033081294923) (lf 927827290380156956) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315726437) (lf 1135039055815114828) (lf 7315726437) (lf 7315726437))) (node (node (lf 42332338626571) (lf 3162407) (lf 6936714436824497684488) (lf 42332338626571)) (node (lf 1400875) (lf 117660831105100) (lf 9003002008747719229510) (lf 1400875)) (node (lf 12396716473473078771788) (lf 7822284270745919422504) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16040960235) (lf 860280996711710732) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190542357) (lf 3391835) (lf 7453367388276404027404) (lf 46731190542357)) (node (lf 133603213631667) (lf 1134986279256440848) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 1008919572671741998) (lf 1761367) (lf 1761367)) (node (lf 7986896947) (lf 122606552809508) (lf 7986896947) (lf 7986896947))) (node (node (lf 51129505521685) (lf 107212047761424) (lf 7453250307880231714852) (lf 51129505521685)) (node (lf 8389140541) (lf 864774695634190360) (lf 8389140541) (lf 8389140541)) (node (lf 105180088500219139439820828) (lf 138551351017536) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16712130793) (lf 1098983323848310826) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 4764803079) (lf 17249050849) (lf 1062972120894373958) (lf 4764803079)) (node (lf 1026913085091496068) (lf 13087719478) (lf 945863679390810168) (lf 1026913085091496068)) (node (lf 44535388921925) (lf 864776895462899740) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676901) (lf 105012756471820) (lf 15906676901) (lf 15906676901))) (node (node (lf 3154255887) (lf 3309881) (lf 8117477194329896861704) (lf 3154255887)) (node (lf 4093992973) (lf 1117009268907638868) (lf 9003074078436385194076) (lf 4093992973)) (node (lf 63228026216531) (lf 1134999473396219944) (lf 63228026216531) (lf 63228026216531)) (node (lf 8389501005) (lf 945860934504169484) (lf 8389501005) (lf 8389501005))) (node (node (lf 14295474325) (lf 3228003) (lf 9002947933666353479692) (lf 14295474325)) (node (lf 1098981675118133396) (lf 864770298393133072) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 16711950551) (lf 837769591349788726) (lf 16711950551) (lf 16711950551)) (node (lf 68727597867109) (lf 1062954526426628132) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 103914654638221) (lf 1080971122617221136) (lf 8707745998485074772004) (lf 103914654638221)) (node (lf 516155) (lf 9150404799263056248856) (lf 516155) (lf 516155)) (node (lf 1135030266232471708) (lf 8855401031261475225664) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16980598971) (lf 1044940128856637490) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 548869) (lf 139105067180221) (lf 127558314950712) (lf 548869)) (node (lf 1564833) (lf 878301993364799516) (lf 8707709970787567370278) (lf 1564833)) (node (lf 1614019) (lf 954846689524023320) (lf 1614019) (lf 1614019)) (node (lf 15101304993) (lf 119861129461846) (lf 15101304993) (lf 15101304993))) (node (node (lf 9740061028098481635332) (lf 3326217) (lf 1004423677276291154) (lf 9740061028098481635332)) (node (lf 22542605918217) (lf 12886237248) (lf 8117459208518689669180) (lf 22542605918217)) (node (lf 100344827939109294114947084) (lf 7896134290838605381660) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076870068535266164902) (lf 860285394489851912) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114909770817677) (lf 3211591) (lf 6567806579146423091212) (lf 114909770817677)) (node (lf 385041) (lf 684626313297985552) (lf 385041) (lf 385041)) (node (lf 51132995624981) (lf 1080966172666970158) (lf 51132995624981) (lf 51132995624981)) (node (lf 16040911055) (lf 846758098034458644) (lf 16040911055) (lf 16040911055))) (node (node (lf 31338296188949) (lf 3375481) (lf 882786895388934164) (lf 31338296188949)) (node (lf 66524816023577) (lf 8855391997673941401616) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003542139035) (lf 9298113876334496874550) (lf 138003542139035) (lf 138003542139035)) (node (lf 9298276040563618513108) (lf 1044940128051331110) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1335443) (lf 2105595) (lf 1062954528037240892) (lf 1335443)) (node (lf 6509830173) (lf 878301994170105896) (lf 7231970447087142141994) (lf 6509830173)) (node (lf 1026937276495052932) (lf 9150593950447406153752) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925351) (lf 1008922871206674508) (lf 1925351) (lf 1925351))) (node (node (lf 5033287691) (lf 3490077) (lf 1099005867393450088) (lf 5033287691)) (node (lf 7046766601) (lf 13826023502) (lf 9002902928456405270596) (lf 7046766601)) (node (lf 8781650092566125265038) (lf 100066832859176) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1117024664621465828) (lf 1004423672310235144) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5570453523) (lf 3342673) (lf 990868890009927692) (lf 5570453523)) (node (lf 63225610002451) (lf 92368640737296) (lf 63225610002451) (lf 63225610002451)) (node (lf 134704470319253) (lf 16107044910) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303419314385) (lf 1044957719029415956) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10537361555) (lf 3408255) (lf 9002920916466635718676) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 8043483061248158040088) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398229021) (lf 1135009369000869946) (lf 51133398229021) (lf 51133398229021)) (node (lf 9150697582724241866934) (lf 909832139498405930) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 11074084997) (lf 8658067577) (lf 1062972120760156228) (lf 11074084997)) (node (lf 303139) (lf 113262784528430) (lf 9003001993354556440618) (lf 303139)) (node (lf 58829979639883) (lf 1116978477548290076) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852630117) (lf 9150666037728258162766) (lf 7852630117) (lf 7852630117))) (node (node (lf 42333143932933) (lf 3359023) (lf 6936741458422261956616) (lf 42333143932933)) (node (lf 129205167022219) (lf 138546787221539) (lf 9002947967751213940810) (lf 129205167022219)) (node (lf 132505178595473) (lf 8855301938875533361192) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040943787) (lf 105012756152332) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182981046450943836164) (lf 3539291) (lf 8707745985290935238668) (lf 10182981046450943836164)) (node (lf 16443220147) (lf 8264961079325340647440) (lf 16443220147) (lf 16443220147)) (node (lf 12618104422856248672278) (lf 1008922871206674478) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846332147) (lf 1004410480049553444) (lf 16846332147) (lf 16846332147))) (node (node (lf 51131384569877) (lf 837748700024881168) (lf 8707628904894762926116) (lf 51131384569877)) (node (lf 106115557187741) (lf 981868287690653720) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103053766869) (lf 981890277923455040) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153058410315284712) (lf 860290894866645042) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 4765048839) (lf 17248952545) (lf 945866985240674378) (lf 4765048839)) (node (lf 56628540203047) (lf 963877534855512118) (lf 1098986069003108408) (lf 56628540203047)) (node (lf 51132458688581) (lf 8265006121918684200988) (lf 51132458688581) (lf 51132458688581)) (node (lf 9003074085041038983332) (lf 122606687084582) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9731956875) (lf 3506491) (lf 666609714423037964) (lf 9731956875)) (node (lf 303117) (lf 1080981571400237142) (lf 303117) (lf 303117)) (node (lf 102158438020455122562727954) (lf 8855446054063609479208) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135039063399416036) (lf 1044940126306500620) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3691192343) (lf 3178857) (lf 9003074034455920082956) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 8265006115321614434320) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354475983060) (lf 9297996782744185028662) (lf 136354475983060) (lf 136354475983060)) (node (lf 13724918087124272316500) (lf 860280998456541222) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 121508719730829) (lf 878301993096364056) (lf 8117504231320823922724) (lf 121508719730829)) (node (lf 1564859) (lf 8855274908481676066840) (lf 1564859) (lf 1564859)) (node (lf 778327) (lf 9298140903429819285568) (lf 778327) (lf 778327)) (node (lf 16846250171) (lf 1098983324385181746) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104664527037) (lf 134155384815672) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 13087506460) (lf 9002947947960004640806) (lf 1564827)) (node (lf 1613893) (lf 1134990677303197720) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 138553095848026) (lf 942181) (lf 942181))) (node (node (lf 92918464454789) (lf 3178773) (lf 1062972121699680338) (lf 92918464454789)) (node (lf 7046766631) (lf 954870336271843392) (lf 8560199080687033729084) (lf 7046766631)) (node (lf 61028331806791) (lf 8265123215508996046876) (lf 61028331806791) (lf 61028331806791)) (node (lf 66528037642281) (lf 860290892048072712) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 936828446616682632) (lf 3162443) (lf 7305676342096147333132) (lf 936828446616682632)) (node (lf 4362461201) (lf 9297843639466133225488) (lf 4362461201) (lf 4362461201)) (node (lf 64327672045637) (lf 927847081589604398) (lf 64327672045637) (lf 64327672045637)) (node (lf 7584211049) (lf 1004410478975811604) (lf 7584211049) (lf 7584211049))) (node (node (lf 10330428900450345598984) (lf 3506553) (lf 7231970434992514236436) (lf 10330428900450345598984)) (node (lf 11511308765289750265880) (lf 9298140877041540218896) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956933029675162) (lf 105565599039546) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121147479) (lf 1098983323579875366) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 872488965) (lf 2105535) (lf 891820491177246788) (lf 872488965)) (node (lf 6509830161) (lf 1080971124227833896) (lf 8117414162626811232298) (lf 6509830161)) (node (lf 12027736546106338197510) (lf 9298275989428408090648) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1990891) (lf 1008926169741606988) (lf 1990891) (lf 1990891))) (node (node (lf 10403029131) (lf 3440927) (lf 6051162634893771505672) (lf 10403029131)) (node (lf 128104447402121) (lf 15033983072) (lf 8707773037675025088580) (lf 128104447402121)) (node (lf 62127843434573) (lf 9150404808059149271080) (lf 62127843434573) (lf 62127843434573)) (node (lf 1117024664621449384) (lf 1098983321566609416) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 14161191059) (lf 3293523) (lf 7231970430594467725324) (lf 14161191059)) (node (lf 11289920813158002606098) (lf 9664053264) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16443416773) (lf 116553870311470) (lf 16443416773) (lf 16443416773)) (node (lf 1153054011731837136) (lf 1099000914557960212) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12550627475) (lf 107212852977692) (lf 747687701855387684) (lf 12550627475)) (node (lf 1548349) (lf 9297861658262689251352) (lf 1548349) (lf 1548349)) (node (lf 53332555767837) (lf 12885524544) (lf 53332555767837) (lf 53332555767837)) (node (lf 66528306077753) (lf 945860936517435434) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221601413) (lf 8658034801) (lf 1004413780866187334) (lf 13221601413)) (node (lf 1351843) (lf 119859854393390) (lf 9003001997752602951730) (lf 1351843)) (node (lf 99740291233316286277107722) (lf 7822239228152575868956) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7852564517) (lf 9298140914424935563348) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321394720901) (lf 3309875) (lf 8707628889501600137224) (lf 86321394720901)) (node (lf 1053944578863022218) (lf 981897981551394894) (lf 8707854105766852788298) (lf 1053944578863022218)) (node (lf 131955422773392) (lf 117659019165736) (lf 131955422773392) (lf 131955422773392)) (node (lf 9224444023324234301610) (lf 882810539720867852) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537312403) (lf 3408225) (lf 7748542315054057996300) (lf 10537312403)) (node (lf 12684927125) (lf 7084387473004291375120) (lf 12684927125) (lf 12684927125)) (node (lf 14430134423) (lf 1117012562409111598) (lf 14430134423) (lf 14430134423)) (node (lf 16577880243) (lf 1004413778584485924) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127663781805736280084) (lf 13087408144) (lf 1062939679261130788) (lf 85837127663781805736280084)) (node (lf 139100906021021) (lf 1134990677302951960) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709890928797) (lf 1135012667535753280) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389615707) (lf 891817741525762098) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 1044957722653294666) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 1135014320695902262) (lf 1044949469739221048) (lf 88859811120682653817520134)) (node (lf 51132458688525) (lf 113260167282716) (lf 51132458688525) (lf 51132458688525)) (node (lf 7047274567) (lf 122609103093823) (lf 7047274567) (lf 7047274567))) (node (node (lf 9346855575561) (lf 3408193) (lf 738667308461096972) (lf 9346855575561)) (node (lf 892941) (lf 1117012567442522202) (lf 892941) (lf 892941)) (node (lf 133605361361107) (lf 864791188308672558) (lf 133605361361107) (lf 133605361361107)) (node (lf 138554371817700) (lf 1098983321835044876) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5838921751) (lf 3342697) (lf 7231871355800711905300) (lf 5838921751)) (node (lf 1107989974220161190) (lf 9664299024) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136354475983000) (lf 7822284278442500816950) (lf 136354475983000) (lf 136354475983000)) (node (lf 16712114419) (lf 105014500982822) (lf 16712114419) (lf 16712114419))) (node (node (lf 8117414157133615939724) (lf 89620398833688) (lf 8707854084876131860516) (lf 8117414157133615939724)) (node (lf 8657575993) (lf 7600923333064909127704) (lf 8657575993) (lf 8657575993)) (node (lf 1827031) (lf 9298276011418640646208) (lf 1827031) (lf 1827031)) (node (lf 70926889558125) (lf 107764957872184) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 1335429) (lf 9445872513900345131196) (lf 1004411581171810364) (lf 1335429)) (node (lf 1826967) (lf 963877533110681628) (lf 846770192461004842) (lf 1826967)) (node (lf 11953868503918561476612) (lf 8043735262827291246616) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 942187) (lf 138554572243056) (lf 942187) (lf 942187))) (node (node (lf 684626317392527492) (lf 3326229) (lf 1044957723861254236) (lf 684626317392527492)) (node (lf 3825541157) (lf 1008911880586788928) (lf 8707800054874742849596) (lf 3825541157)) (node (lf 100949364644900102929465358) (lf 837761893560336424) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13282196222757368004648) (lf 891817738707189768) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1204243) (lf 3391821) (lf 8560054939110678544396) (lf 1204243)) (node (lf 335889) (lf 702640711807500304) (lf 335889) (lf 335889)) (node (lf 14832804051) (lf 1008911876090232878) (lf 14832804051) (lf 14832804051)) (node (lf 7584161873) (lf 1004413777510744084) (lf 7584161873) (lf 7584161873))) (node (node (lf 10805780617) (lf 3375485) (lf 8117414150532183326740) (lf 10805780617)) (node (lf 33539064487963) (lf 9150666003643397701648) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332555817045) (lf 8265006138411358617658) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712130791) (lf 105014769418282) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1409392645) (lf 2056383) (lf 1004417079266902084) (lf 1409392645)) (node (lf 12953329821) (lf 107214866432046) (lf 8707746001783609655338) (lf 12953329821)) (node (lf 1035941177349128326) (lf 837755296490569756) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1990819) (lf 1080987063388209228) (lf 1990819) (lf 1990819))) (node (node (lf 11476885643) (lf 3195173) (lf 8707493781512778776584) (lf 11476885643)) (node (lf 1044928033423917192) (lf 16913031292) (lf 9002956971651933814852) (lf 1044928033423917192)) (node (lf 62127843434513) (lf 8855274917277769089064) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449960523) (lf 860277698176778252) (lf 7449960523) (lf 7449960523))) (node (node (lf 14161436819) (lf 3424599) (lf 8560136003903971360780) (lf 14161436819)) (node (lf 16308953267) (lf 981863889644142608) (lf 16308953267) (lf 16308953267)) (node (lf 121510330671253) (lf 136347495530542) (lf 121510330671253) (lf 121510330671253)) (node (lf 8255348851) (lf 1004396186398179364) (lf 8255348851) (lf 8255348851))) (node (node (lf 14698373275) (lf 878285499884830736) (lf 765702100364902436) (lf 14698373275)) (node (lf 4094124061) (lf 8855193843688383250456) (lf 4094124061) (lf 4094124061)) (node (lf 68725718556749) (lf 119859653066816) (lf 68725718556749) (lf 68725718556749)) (node (lf 13872496543863466164280) (lf 1044940128319766570) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1105927) (lf 8657969217) (lf 990900782491205702) (lf 1105927)) (node (lf 1351717) (lf 136350381572142) (lf 1044938474622779448) (lf 1351717)) (node (lf 981897982089117834) (lf 837755297698627612) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15638241477) (lf 9150666047623862812768) (lf 15638241477) (lf 15638241477))) (node (node (lf 85771571798154) (lf 3506487) (lf 7231970428395444469768) (lf 85771571798154)) (node (lf 892971) (lf 963886881576763476) (lf 9003074071839315427408) (lf 892971)) (node (lf 1728595) (lf 927833887450169384) (lf 1728595) (lf 1728595)) (node (lf 68726792478797) (lf 909832137485139980) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10537345173) (lf 3514795) (lf 7748569336651822268428) (lf 10537345173)) (node (lf 103366039732372) (lf 8855274904083629555728) (lf 103366039732372) (lf 103366039732372)) (node (lf 9076798001593970114710) (lf 1117024657037197358) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056519836713138) (lf 990896932388569124) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86322065875085) (lf 963877532305375248) (lf 7674692301558441803812) (lf 86322065875085)) (node (lf 16980091037) (lf 7822239225953552613400) (lf 16980091037) (lf 16980091037)) (node (lf 1008927827197329564) (lf 8855392024062220468288) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8255135803) (lf 945860937054306354) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 13355901063) (lf 3293443) (lf 1099000918181838922) (lf 13355901063)) (node (lf 819747502366670982) (lf 107214866579514) (lf 1062977062656868408) (lf 819747502366670982)) (node (lf 44535388872717) (lf 138548935098396) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577798375) (lf 1004379691844468744) (lf 16577798375) (lf 16577798375))) (node (node (lf 5435957261) (lf 3547567) (lf 7453223273088327909388) (lf 5435957261)) (node (lf 7315365901) (lf 1135030264486920288) (lf 7315365901) (lf 7315365901)) (node (lf 8929206034056162730178) (lf 1008906378532012078) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7584210991) (lf 860278798225293332) (lf 7584210991) (lf 7584210991))) (node (node (lf 14429659287) (lf 3457393) (lf 6936741465019331723284) (lf 14429659287)) (node (lf 35737953558569) (lf 927820693310636048) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398278171) (lf 9150449851752004452406) (lf 51133398278171) (lf 51133398278171)) (node (lf 139104933028069) (lf 882810541465698342) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 270359) (lf 963859940656201752) (lf 846767993437749286) (lf 270359)) (node (lf 1153027620231151776) (lf 9150449835259330035736) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 70925010313249) (lf 15033172044) (lf 70925010313249) (lf 70925010313249)) (node (lf 68727329235005) (lf 111063492804664) (lf 68727329235005) (lf 68727329235005)))))) (node (node (node (node (node (lf 90117) (lf 114852675792886373586534460) (lf 120959097602104) (lf 90117)) (node (lf 1319067) (lf 1135014318682636312) (lf 7453331373773036159014) (lf 1319067)) (node (lf 581699) (lf 131951596797976) (lf 581699) (lf 581699)) (node (lf 12987084341976450596896) (lf 117661569302606) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 79790579942186610048679940) (lf 3211529) (lf 1062972121565462608) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 1080971125435793466) (lf 8560172059089269456956) (lf 1384489)) (node (lf 51132458639373) (lf 1080949679992700956) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577781959) (lf 860278797419986952) (lf 16577781959) (lf 16577781959))) (node (node (lf 114908697059465) (lf 3293509) (lf 9002749775282748817420) (lf 114908697059465)) (node (lf 91277957943849737030778894) (lf 6715299469142098378768) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1744981) (lf 12482723886) (lf 1744981) (lf 1744981)) (node (lf 16175194343) (lf 1004400583371014164) (lf 16175194343) (lf 16175194343))) (node (node (lf 14429905047) (lf 3309941) (lf 8707628896098669903892) (lf 14429905047)) (node (lf 66524279136281) (lf 8265069165716397735952) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357895706) (lf 1080963973643862070) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980549861) (lf 1004417077253636134) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1204363) (lf 1056887) (lf 1004423675799896124) (lf 1204363)) (node (lf 2214830105) (lf 1116999920441557020) (lf 1044928579018096682) (lf 2214830105)) (node (lf 116561454579844) (lf 9150566928849641881624) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990885) (lf 1135020364117164108) (lf 1990885) (lf 1990885))) (node (node (lf 2885787659) (lf 3375389) (lf 1062977068226936936) (lf 2885787659)) (node (lf 57727112224777) (lf 1135014321366990912) (lf 8707854098070271393852) (lf 57727112224777)) (node (lf 8781650092566125297862) (lf 1080956277062221864) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132506789388457) (lf 945860934235734024) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5570224147) (lf 3490127) (lf 891789696731381772) (lf 5570224147)) (node (lf 7583834153) (lf 9297861653864642740240) (lf 7583834153) (lf 7583834153)) (node (lf 134705007206611) (lf 14227767342) (lf 134705007206611) (lf 134705007206611)) (node (lf 141303419347177) (lf 990896931314827284) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 6107144219) (lf 3539325) (lf 7748542319452104507412) (lf 6107144219)) (node (lf 103916399583387) (lf 7084252369413516525592) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605909) (lf 131953878499386) (lf 68725718605909) (lf 68725718605909)) (node (lf 16577781975) (lf 1004410480452206634) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630814725) (lf 1958079) (lf 1044942878508122180) (lf 4630814725)) (node (lf 12953329809) (lf 10939367470) (lf 8707800044979138199594) (lf 12953329809)) (node (lf 58829174317131) (lf 981870486713909276) (lf 58829174317131) (lf 58829174317131)) (node (lf 7852597349) (lf 1135043453861691468) (lf 7852597349) (lf 7852597349))) (node (node (lf 1946296333) (lf 3211559) (lf 8117306057544056471560) (lf 1946296333)) (node (lf 3959808043) (lf 119859854393420) (lf 7748569370736682729546) (lf 3959808043)) (node (lf 12396716465226540220432) (lf 7896071247040891846696) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16846266603) (lf 1004396184787566604) (lf 16846266603) (lf 16846266603))) (node (node (lf 83418980732527781374738436) (lf 3440987) (lf 7674728317161321299980) (lf 83418980732527781374738436)) (node (lf 8929061901273685835922) (lf 6863008529720864587792) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426781003847) (lf 1117005965339246638) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255332403) (lf 860290893927120932) (lf 8255332403) (lf 8255332403))) (node (node (lf 51129505521677) (lf 878301992559493136) (lf 7674611236765148987428) (lf 51129505521677)) (node (lf 68723839311901) (lf 10200924184) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890978005) (lf 927847081589702720) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249018101) (lf 1099000916034355242) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 2617368583) (lf 17249050817) (lf 1098987173548294214) (lf 2617368583)) (node (lf 1368103) (lf 107214598144054) (lf 990899676335603768) (lf 1368103)) (node (lf 51132727140427) (lf 7600923335263932383260) (lf 51132727140427) (lf 51132727140427)) (node (lf 16443547845) (lf 122605479125012) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301739535) (lf 3326265) (lf 9003001974662858768392) (lf 5301739535)) (node (lf 7315365931) (lf 1135023667417153620) (lf 9003074085033454960744) (lf 7315365931)) (node (lf 50033618214931) (lf 8855392010868080934952) (lf 50033618214931) (lf 50033618214931)) (node (lf 110016824881924623630630988) (lf 1004418175020449804) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7822122132367603810436) (lf 3260771) (lf 8707854071681992327180) (lf 7822122132367603810436)) (node (lf 134153036398740) (lf 7600923328666862616592) (lf 134153036398740) (lf 134153036398740)) (node (lf 15101255833) (lf 7822257256844736544822) (lf 15101255833) (lf 15101255833)) (node (lf 68727597867093) (lf 1062972118612672548) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 103914386137229) (lf 1134996725959720976) (lf 8707755005684329529380) (lf 103914386137229)) (node (lf 516151) (lf 9297978751853001097240) (lf 516151) (lf 516151)) (node (lf 1826911) (lf 8265123235300205346880) (lf 1826911) (lf 1826911)) (node (lf 16846315739) (lf 1044957721042681906) (lf 16846315739) (lf 16846315739))))) (node (node (node (node (lf 90119) (lf 141304224653533) (lf 129755190755384) (lf 90119)) (node (lf 1826977) (lf 878304192388087836) (lf 7748515307749944885286) (lf 1826977)) (node (lf 1630403) (lf 981868287690899480) (lf 1630403) (lf 1630403)) (node (lf 15101206689) (lf 123159932829786) (lf 15101206689) (lf 15101206689))) (node (node (lf 9740061028098951421956) (lf 3522827) (lf 1044950575089516626) (lf 9740061028098951421956)) (node (lf 57727112241189) (lf 13087801408) (lf 8707755018878469062716) (lf 57727112241189)) (node (lf 100344827939109294114897932) (lf 8043735265026314502172) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1908841) (lf 1004400582565707784) (lf 1908841) (lf 1908841))) (node (node (lf 114909770817673) (lf 3260743) (lf 765688906225369100) (lf 114909770817673)) (node (lf 925743) (lf 8264825971336519286800) (lf 925743) (lf 925743)) (node (lf 64327135158341) (lf 1116994970222805038) (lf 64327135158341) (lf 64327135158341)) (node (lf 1080995317913796814) (lf 860290892853379092) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 31337759285257) (lf 3408249) (lf 945837291111645204) (lf 31337759285257)) (node (lf 66524279021593) (lf 9298113855443775946768) (lf 66524279021593) (lf 66524279021593)) (node (lf 138003407855771) (lf 9298140897932261146678) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023543) (lf 1044957720237375526) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597587) (lf 2105591) (lf 1062972120223285308) (lf 1597587)) (node (lf 2214797329) (lf 878307491728326696) (lf 7305757423382114566186) (lf 2214797329)) (node (lf 56630687948871) (lf 9298167903037351002136) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990887) (lf 1080980466318344268) (lf 1990887) (lf 1990887))) (node (node (lf 5033517067) (lf 3522845) (lf 1099008064269221996) (lf 5033517067)) (node (lf 57728185999369) (lf 14228676692) (lf 7674755369545411149892) (lf 57728185999369)) (node (lf 8781650092016033906830) (lf 819747496258879528) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9150666052579048063144) (lf 1044940126038065160) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10134659219) (lf 3162451) (lf 1044912086343680012) (lf 10134659219)) (node (lf 63225878437907) (lf 819734300642885648) (lf 63225878437907) (lf 63225878437907)) (node (lf 14832804037) (lf 16643981358) (lf 14832804037) (lf 14832804037)) (node (lf 9445818464107210014928) (lf 1062954525352886292) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10537361547) (lf 3441023) (lf 8117513229723985657876) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 8264843990133075312664) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605853) (lf 9298140900131284402234) (lf 68725718605853) (lf 68725718605853)) (node (lf 2039929) (lf 1004413778987139114) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221568645) (lf 8658067569) (lf 1098986074036666436) (lf 13221568645)) (node (lf 319523) (lf 116559171977262) (lf 8707908131370195288106) (lf 319523)) (node (lf 58829174300683) (lf 6863008536317934354460) (lf 58829174300683) (lf 58829174300683)) (node (lf 7315693637) (lf 9298276019115222040654) (lf 7315693637) (lf 7315693637))) (node (node (lf 5167620109) (lf 3162419) (lf 7231889363602151653384) (lf 5167620109)) (node (lf 102266058326154) (lf 138551552344140) (lf 8117513259410799607882) (lf 102266058326154)) (node (lf 132506252353681) (lf 9150449844055423057960) (lf 132506252353681) (lf 132506252353681)) (node (lf 16846250187) (lf 122604942196748) (lf 16846250187) (lf 16846250187))) (node (node (lf 10182981046451145187332) (lf 3277149) (lf 9002893890470824935436) (lf 10182981046451145187332)) (node (lf 12013838485) (lf 8855256889685120040976) (lf 12013838485) (lf 12013838485)) (node (lf 12618104422856248573974) (lf 1117009263874179118) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16443662547) (lf 891817740586237988) (lf 16443662547) (lf 16443662547))) (node (node (lf 51131384569869) (lf 878304191582781456) (lf 9002776810074652622884) (lf 51131384569869)) (node (lf 139101174472891) (lf 1008889885857529880) (lf 139101174472891) (lf 139101174472891)) (node (lf 121510733455517) (lf 1008911876090331200) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056315) (lf 1004406082942500914) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9597689991) (lf 17248952513) (lf 1004418179181199434) (lf 9597689991)) (node (lf 88858040197222780681601030) (lf 981891933365026870) (lf 1062958370958917688) (lf 88858040197222780681601030)) (node (lf 59928551710789) (lf 9150449837458353291292) (lf 59928551710789) (lf 59928551710789)) (node (lf 1892455) (lf 12818571320) (lf 1892455) (lf 1892455))) (node (node (lf 9731956871) (lf 3522875) (lf 7231790286609372577804) (lf 9731956871)) (node (lf 892965) (lf 1135024766928781398) (lf 892965) (lf 892965)) (node (lf 120410953392339) (lf 9150666016837537234984) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135039063399416036) (lf 1044957718492545036) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5838675991) (lf 3211625) (lf 6272631656766815633428) (lf 5838675991)) (node (lf 93696104730989123407757334) (lf 8855301925681393827856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123159665344664) (lf 105565330604086) (lf 123159665344664) (lf 123159665344664)) (node (lf 13724936101522781798484) (lf 1004396186532397094) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 6936696433977169445004) (lf 878304192119652376) (lf 8560226089090658467876) (lf 6936696433977169445004)) (node (lf 1564855) (lf 9150422813661565763608) (lf 1564855) (lf 1564855)) (node (lf 778319) (lf 9150593972437638709312) (lf 778319) (lf 778319)) (node (lf 16846119099) (lf 1099000916571226162) (lf 16846119099) (lf 16846119099))))) (node (node (node (node (lf 1106053) (lf 139104664395965) (lf 882810542942093372) (lf 1106053)) (node (lf 1826971) (lf 107212853313564) (lf 9002956955159259398182) (lf 1826971)) (node (lf 55531042086981) (lf 7822347312344609701912) (lf 55531042086981) (lf 55531042086981)) (node (lf 827459) (lf 131956428636256) (lf 827459) (lf 827459))) (node (node (lf 92919001325701) (lf 3195157) (lf 1098993770618060882) (lf 92919001325701)) (node (lf 31338833174537) (lf 963875879145463872) (lf 8707773033276978577468) (lf 31338833174537)) (node (lf 61028197556295) (lf 9298140883638609985564) (lf 61028197556295) (lf 61028197556295)) (node (lf 13282196226605860044900) (lf 1004406080123928584) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 936836693155233932) (lf 3244363) (lf 7453250294686092181516) (lf 936836693155233932)) (node (lf 7583834159) (lf 702640709794234384) (lf 7583834159) (lf 7583834159)) (node (lf 51132995510293) (lf 954868679756480558) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129722695761) (lf 891817739512496148) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268893333) (lf 3539321) (lf 7305757411287486660628) (lf 10268893333)) (node (lf 11511308769138242289688) (lf 8855446040869469945872) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 9224371956933029609626) (lf 864793388137316410) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8121147447) (lf 1099000915765919782) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1409359877) (lf 2056439) (lf 1004411581708681284) (lf 1409359877)) (node (lf 6510092321) (lf 1116999921246863400) (lf 8560136020396645777450) (lf 6510092321)) (node (lf 12027736550504384708614) (lf 756690502392545308) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925315) (lf 1080983764853276748) (lf 1925315) (lf 1925315))) (node (node (lf 11476770955) (lf 3490079) (lf 6272523563778688778248) (lf 11476770955)) (node (lf 128104447385737) (lf 16107462768) (lf 9002920942854914785348) (lf 128104447385737)) (node (lf 44535523155985) (lf 7084387486198430908456) (lf 44535523155985) (lf 44535523155985)) (node (lf 1925227) (lf 1099000913752653832) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 3342675) (lf 7305757406889440149516) (lf 14161207443)) (node (lf 11289920815357025861650) (lf 79169937850384) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14295802005) (lf 119852807847982) (lf 14295802005) (lf 14295802005)) (node (lf 1153054011731804368) (lf 860278799299035172) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14698111123) (lf 107214597963811) (lf 6936723459416915230756) (lf 14698111123)) (node (lf 4362575931) (lf 6715371531134182948888) (lf 4362575931) (lf 4362575931)) (node (lf 68725987057741) (lf 113262583201856) (lf 68725987057741) (lf 68725987057741)) (node (lf 13872528070710259515496) (lf 1004418177033715754) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 11074183301) (lf 8658034785) (lf 1004417079401119814) (lf 11074183301)) (node (lf 1368227) (lf 123156241842222) (lf 882808885621522488) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 9150404801462079504412) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 6778560549) (lf 8265123247394833252438) (lf 6778560549) (lf 6778560549))) (node (node (lf 702640716170477700) (lf 3326259) (lf 882780298319167496) (lf 702640716170477700)) (node (lf 352293) (lf 1008919579315667022) (lf 9003002010946742485066) (lf 352293)) (node (lf 1080987069898670224) (lf 123156577386536) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1941613) (lf 1004410478438940684) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670547) (lf 3440993) (lf 8117477196528920117260) (lf 117108525670547)) (node (lf 16443220133) (lf 837748700628860944) (lf 16443220133) (lf 16443220133)) (node (lf 16577650887) (lf 1080987063388209198) (lf 16577650887) (lf 16577650887)) (node (lf 16846315731) (lf 936853736860024868) (lf 16846315731) (lf 16846315731))) (node (node (lf 85837127663781805736280076) (lf 107212048007184) (lf 7231970443788607258660) (lf 85837127663781805736280076)) (node (lf 12953559197) (lf 6863008534118911098904) (lf 12953559197) (lf 12953559197)) (node (lf 139103322218653) (lf 8265069192104676802624) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389615675) (lf 1004411580500721714) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 1062960575552520266) (lf 11208351879)) (node (lf 100616656707719) (lf 864793393975787578) (lf 1062963868517138488) (lf 100616656707719)) (node (lf 59928551710733) (lf 119857237147676) (lf 59928551710733) (lf 59928551710733)) (node (lf 7047274535) (lf 122609640030271) (lf 7047274535) (lf 7047274535))) (node (node (lf 18143082815497) (lf 3440961) (lf 6936714439023520940044) (lf 18143082815497)) (node (lf 4093943821) (lf 1135026965952036954) (lf 4093943821) (lf 4093943821)) (node (lf 133605361377491) (lf 12214255662) (lf 133605361377491) (lf 133605361377491)) (node (lf 138554573168868) (lf 1099000914021089292) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 10268893331) (lf 3539307) (lf 7748380189865518874644) (lf 10268893331)) (node (lf 1107989974220161174) (lf 113259361976336) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136354475966616) (lf 8043645207327418089526) (lf 136354475966616) (lf 136354475966616)) (node (lf 139104664576213) (lf 122606687027238) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8117414155484147122316) (lf 107212584878104) (lf 8707908128071660404772) (lf 8117414155484147122316)) (node (lf 96718788228421268288241696) (lf 8043645190834743672856) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1827023) (lf 13825065036) (lf 1827023) (lf 1827023)) (node (lf 70926889558109) (lf 122608700391480) (lf 70926889558109) (lf 70926889558109))))) (node (node (node (node (lf 1597573) (lf 9445872513900345000124) (lf 1004413780195098684) (lf 1597573)) (node (lf 1564815) (lf 981891931620196380) (lf 882798990016839722) (lf 1564815)) (node (lf 11953940561512599404548) (lf 8265096191712208519192) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 876579) (lf 954876376337989708) (lf 876579) (lf 876579))) (node (node (lf 756688309476966532) (lf 3375385) (lf 1062970471157170268) (lf 756688309476966532)) (node (lf 2751766537) (lf 1008913531800387648) (lf 8117513251714218213436) (lf 2751766537)) (node (lf 100949364644900102929432590) (lf 864783491727212584) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13282196226605860044840) (lf 1004411577682149384) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1543675923) (lf 3457357) (lf 8707628891700623392780) (lf 1543675923)) (node (lf 925737) (lf 7600761199080276983824) (lf 925737) (lf 925737)) (node (lf 14295916741) (lf 1080969471201902638) (lf 14295916741) (lf 14295916741)) (node (lf 111225898279995991999184976) (lf 936853735786283028) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 720660063086346376) (lf 3391869) (lf 8707709960891962720276) (lf 720660063086346376)) (node (lf 94905178124558541550665754) (lf 9298239956233342550032) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555817037) (lf 9150449853951027707962) (lf 53332555817037) (lf 53332555817037)) (node (lf 16712130775) (lf 122606955462698) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 2483134469) (lf 2023663) (lf 945863686705791044) (lf 2483134469)) (node (lf 15100813469) (lf 105564055535662) (lf 8707755008982864412714) (lf 15100813469)) (node (lf 1035945575395639430) (lf 864776894657445916) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1597603) (lf 1117015860944044108) (lf 1597603) (lf 1597603))) (node (node (lf 13624500363) (lf 3260709) (lf 6051198663690790535176) (lf 13624500363)) (node (lf 1044928033423917192) (lf 113262784528460) (lf 8707854102468317904964) (lf 1044928033423917192)) (node (lf 62128917192781) (lf 105564391079976) (lf 62128917192781) (lf 62128917192781)) (node (lf 8255266891) (lf 1004392886252634124) (lf 8255266891) (lf 8255266891))) (node (node (lf 7748434236364146507923) (lf 3490135) (lf 8707709956493916209164) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 1008885487811018768) (lf 12550824083) (lf 12550824083)) (node (lf 134705007206549) (lf 138546787221550) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852679251) (lf 860285396368900132) (lf 7852679251) (lf 7852679251))) (node (node (lf 8043618171440365453450) (lf 734172510832263184) (lf 6936741473815424745508) (lf 8043618171440365453450)) (node (lf 8389107771) (lf 9150341748868272947224) (lf 8389107771) (lf 8389107771)) (node (lf 51132995575837) (lf 123158187999296) (lf 51132995575837) (lf 51132995575837)) (node (lf 13872528070710259417144) (lf 1044957720505810986) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 1006706695) (lf 8657838145) (lf 1004423676470984774) (lf 1006706695)) (node (lf 10773348921001831055364) (lf 136352529055790) (lf 1062952873400696888) (lf 10773348921001831055364)) (node (lf 1053955576127045770) (lf 9150422815860589019164) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15638241445) (lf 9298240000213807661152) (lf 15638241445) (lf 15638241445))) (node (node (lf 85771370446980) (lf 3522871) (lf 7305757404690416893960) (lf 85771370446980)) (node (lf 4093992997) (lf 981901280086278228) (lf 8707854110164899299410) (lf 4093992997)) (node (lf 50033618231379) (lf 981877083783921704) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727060930637) (lf 1004413776973873164) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117108525703317) (lf 3539297) (lf 8117504218126684389388) (lf 117108525703317)) (node (lf 134153036513444) (lf 9150422809263519252496) (lf 134153036513444) (lf 134153036513444)) (node (lf 15101255893) (lf 1135039055815114798) (lf 15101255893) (lf 15101255893)) (node (lf 2007157) (lf 1004423674189283364) (lf 2007157) (lf 2007157))) (node (node (lf 103914386186381) (lf 981891930814890000) (lf 8560136017098110894116) (lf 103914386186381)) (node (lf 1135012671898730652) (lf 8043600154838469885976) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 9298167940976811344028) (lf 9150539929242110165056) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980599027) (lf 1004418177570586674) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 945870283775557712) (lf 13356032135)) (node (lf 1035927981128999074) (lf 927848738104918074) (lf 1099008059235991608) (lf 1035927981128999074)) (node (lf 59929625501773) (lf 927827290380402716) (lf 59929625501773) (lf 59929625501773)) (node (lf 15638257863) (lf 860268901815189512) (lf 15638257863) (lf 15638257863))) (node (node (lf 5435957257) (lf 3178821) (lf 7674584201973245181964) (lf 5435957257)) (node (lf 3154468903) (lf 1117024662070427760) (lf 3154468903) (lf 3154468903)) (node (lf 8043744303020015894674) (lf 1080963973643681838) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7449960527) (lf 1004393986301149204) (lf 7449960527) (lf 7449960527))) (node (node (lf 12282159251) (lf 3482023) (lf 7231889370199221420052) (lf 12282159251)) (node (lf 35737953558553) (lf 1008885487811264528) (lf 35737953558553) (lf 35737953558553)) (node (lf 67626206978123) (lf 9298023804341949300790) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980582645) (lf 1004410480183771174) (lf 16980582645) (lf 16980582645))) (node (node (lf 270351) (lf 963877532842246168) (lf 1044926379994841126) (lf 270351)) (node (lf 1153027620231151776) (lf 9298023787849274884120) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 12987084341976450695248) (lf 16107044940) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 68726792364093) (lf 122609103093816) (lf 68726792364093) (lf 68726792364093)))))) (node (node (node (node (node (lf 155653) (lf 139105067245805) (lf 122610311200824) (lf 155653)) (node (lf 1319063) (lf 89620667023388) (lf 7674692302657953431590) (lf 1319063)) (node (lf 614467) (lf 138548666662936) (lf 614467) (lf 614467)) (node (lf 15101305041) (lf 123159127523406) (lf 15101305041) (lf 15101305041))) (node (node (lf 9739988966106397196292) (lf 3260681) (lf 1099000918584492112) (lf 9739988966106397196292)) (node (lf 2751782949) (lf 1116999922454822970) (lf 8707746011679214305340) (lf 2751782949)) (node (lf 59928551661581) (lf 1116978477548535836) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 1004393985495842824) (lf 16577781927) (lf 16577781927))) (node (node (lf 88520417976457) (lf 3342661) (lf 6272640659568023879692) (lf 88520417976457)) (node (lf 385065) (lf 6862873421732043227152) (lf 385065) (lf 385065)) (node (lf 51132995625029) (lf 927843783054671918) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175194319) (lf 105013293023252) (lf 16175194319) (lf 16175194319))) (node (node (lf 7896026202252887867526) (lf 3342709) (lf 9002776801278559600660) (lf 7896026202252887867526)) (node (lf 35737953443865) (lf 9150512881256066826256) (lf 35737953443865) (lf 35737953443865)) (node (lf 104576584825607806998102042) (lf 1116992771199696950) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980549845) (lf 1004418176765280294) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1335435) (lf 1007735) (lf 1044940129527726140) (lf 1335435)) (node (lf 2214830097) (lf 1135014318951071772) (lf 1062942977796014122) (lf 2214830097)) (node (lf 125357547602052) (lf 9298140881439586730008) (lf 125357547602052) (lf 125357547602052)) (node (lf 1876163) (lf 963886874261880908) (lf 1876163) (lf 1876163))) (node (node (lf 5033271307) (lf 3391773) (lf 1062977070374420584) (lf 5033271307)) (node (lf 3825541129) (lf 622627) (lf 8707908141265799938108) (lf 3825541129)) (node (lf 8191291231262545068174) (lf 1134999473395974184) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136904835899561) (lf 1004418174752014344) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3422773267) (lf 3539279) (lf 909804095509299212) (lf 3422773267)) (node (lf 7583834129) (lf 756683905322778640) (lf 7583834129) (lf 7583834129)) (node (lf 121510330785941) (lf 14630469678) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507057856721) (lf 1004423673115541524) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3959644171) (lf 3359103) (lf 8117477200926966628372) (lf 3959644171)) (node (lf 138001394393259) (lf 702645109854011416) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398294557) (lf 981886979388571706) (lf 51133398294557) (lf 51133398294557)) (node (lf 16577781943) (lf 891817740988891178) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9463472261) (lf 9445859000902036996286) (lf 1044957722250641476) (lf 9463472261)) (node (lf 15100813457) (lf 13086851118) (lf 9002947950159027896362) (lf 15100813457)) (node (lf 43435877294091) (lf 1008892084880785436) (lf 43435877294091) (lf 43435877294091)) (node (lf 7047258181) (lf 8265105228598277226574) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143965709) (lf 3309863) (lf 8560027915313891016712) (lf 42333143965709)) (node (lf 32438747488267) (lf 123158389325900) (lf 8117504252211544850506) (lf 32438747488267)) (node (lf 132506252353743) (lf 8043645199630836695080) (lf 132506252353743) (lf 132506252353743)) (node (lf 15906726091) (lf 860285394758287372) (lf 15906726091) (lf 15906726091))) (node (node (lf 10182981046451145187346) (lf 3473755) (lf 7748515293456293724172) (lf 10182981046451145187346)) (node (lf 12685041829) (lf 7084369458605781860368) (lf 12685041829) (lf 12685041829)) (node (lf 47834326425623) (lf 1135020364117164078) (lf 47834326425623) (lf 47834326425623)) (node (lf 7718199347) (lf 1004406082002976804) (lf 7718199347) (lf 7718199347))) (node (node (lf 33537050976269) (lf 837748699420712976) (lf 8117333094534983532580) (lf 33537050976269)) (node (lf 8389107741) (lf 83567984361496) (lf 8389107741) (lf 8389107741)) (node (lf 139103322218715) (lf 954868679756578880) (lf 139103322218715) (lf 139103322218715)) (node (lf 16712114409) (lf 105015306289202) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 4764852231) (lf 17249018097) (lf 1099000917913403462) (lf 4764852231)) (node (lf 56628540153895) (lf 927848737836482614) (lf 1044942872669356088) (lf 56628540153895)) (node (lf 59928820162635) (lf 7822284264148849655836) (lf 59928820162635) (lf 59928820162635)) (node (lf 16443547813) (lf 122606552866852) (lf 16443547813) (lf 16443547813))) (node (node (lf 5301723147) (lf 3359035) (lf 6051198665889813790732) (lf 5301723147)) (node (lf 7315218445) (lf 981902379597906006) (lf 7315218445) (lf 7315218445)) (node (lf 102158438020456222141603906) (lf 9150539916047970631720) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104396091627) (lf 990896930777956364) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1237015) (lf 3309923) (lf 9003001976861882023948) (lf 1237015)) (node (lf 1499191) (lf 7822284257551779889168) (lf 1499191) (lf 1499191)) (node (lf 15101239449) (lf 8043618185729653817398) (lf 15101239449) (lf 15101239449)) (node (lf 112434676557187077582389332) (lf 1098983323445657636) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 121506572181645) (lf 1135014318145765392) (lf 8117477209723059650596) (lf 121506572181645)) (node (lf 516143) (lf 7084387477402337886232) (lf 516143) (lf 516143)) (node (lf 794719) (lf 8855419045659984740416) (lf 794719) (lf 794719)) (node (lf 16846315707) (lf 1062954527366152242) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 155655) (lf 141304224653501) (lf 129757338239032) (lf 155655)) (node (lf 1269911) (lf 864780749122306076) (lf 9002893904764476096550) (lf 1269911)) (node (lf 1663171) (lf 1008889885857775640) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005126304) (lf 131956025983066) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 92918464454791) (lf 3326221) (lf 1044957723190165586) (lf 92918464454791)) (node (lf 3825541159) (lf 107215269232704) (lf 7748542341442337062972) (lf 3825541159)) (node (lf 1695823) (lf 8265096193911231774748) (lf 1695823) (lf 1695823)) (node (lf 66528037642343) (lf 105012487716872) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 720655664502898824) (lf 3293511) (lf 6936741460621285212172) (lf 720655664502898824)) (node (lf 4362461225) (lf 8855121781696298680336) (lf 4362461225) (lf 4362461225)) (node (lf 46734814781461) (lf 12885426222) (lf 46734814781461) (lf 46734814781461)) (node (lf 1974385) (lf 1004406080929234964) (lf 1974385) (lf 1974385))) (node (node (lf 10330320810210796666888) (lf 3424633) (lf 1062930883168108564) (lf 10330320810210796666888)) (node (lf 11511056563710617518104) (lf 8855401004873196158992) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9224371956933029675210) (lf 8855446061760190873654) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121147507) (lf 1062954526560845862) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 7158066364012550996100) (lf 2105583) (lf 1098983325056270396) (lf 7158066364012550996100)) (node (lf 4362346521) (lf 11274616867) (lf 7453331375972059414570) (lf 4362346521)) (node (lf 47834057990151) (lf 9150666008041444212760) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892547) (lf 1117009263874179148) (lf 1892547) (lf 1892547))) (node (node (lf 80396297311661228071944203) (lf 3359007) (lf 1099008066416705644) (lf 80396297311661228071944203)) (node (lf 92919941079177) (lf 14362894422) (lf 7748542345840383574084) (lf 92919941079177)) (node (lf 1712209) (lf 7822239234749645635624) (lf 1712209) (lf 1712209)) (node (lf 1117020816129425576) (lf 1062954524547579912) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10403094675) (lf 3227987) (lf 1062926485121597452) (lf 10403094675)) (node (lf 11289668611578869858322) (lf 837748699420803088) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16443482325) (lf 16912449582) (lf 16443482325) (lf 16443482325)) (node (lf 1153054011731837160) (lf 1062972117538930708) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12550643867) (lf 3506559) (lf 8707854076080038838292) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 8855139800492854706200) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555767885) (lf 9298167921729048674362) (lf 53332555767885) (lf 53332555767885)) (node (lf 66528440393833) (lf 936853737262678058) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 10000375941) (lf 8658067553) (lf 1099000917779185732) (lf 10000375941)) (node (lf 352291) (lf 116561319460910) (lf 7231970451485188653106) (lf 352291)) (node (lf 99739700883462732043010058) (lf 7084369465202851627036) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315693605) (lf 8265123246295321624660) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000833945388945089052676) (lf 3195187) (lf 7453250292487068925960) (lf 81000833945388945089052676)) (node (lf 128655344099490) (lf 954876383787122766) (lf 8707809069770579001418) (lf 128655344099490)) (node (lf 131956429430990) (lf 11274911784) (lf 131956429430990) (lf 131956429430990)) (node (lf 16846250155) (lf 860290892316508172) (lf 16846250155) (lf 16846250155))) (node (node (lf 86321931657363) (lf 3318163) (lf 9002902897670079692812) (lf 86321931657363)) (node (lf 16443138213) (lf 9150404794865009737744) (lf 16443138213) (lf 16443138213)) (node (lf 14430134471) (lf 981902372551442478) (lf 14430134471) (lf 14430134471)) (node (lf 16443662515) (lf 1004411579561197604) (lf 16443662515) (lf 16443662515))) (node (node (lf 85835946946058649289785356) (lf 864780748316999696) (lf 846766893926121508) (lf 85835946946058649289785356)) (node (lf 12685107357) (lf 1080947480969199640) (lf 12685107357) (lf 12685107357)) (node (lf 139103053766813) (lf 1080969471202000960) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615731) (lf 882810542271004722) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 10134560903) (lf 17248821441) (lf 1004423676739420234) (lf 10134560903)) (node (lf 88859811120685952419553314) (lf 1008913531129298998) (lf 990902974870536248) (lf 88859811120685952419553314)) (node (lf 42336231399437) (lf 9298023790048298139676) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449944167) (lf 122608700391487) (lf 7449944167) (lf 7449944167))) (node (node (lf 13892722831) (lf 3350935) (lf 8707529812508821061644) (lf 13892722831)) (node (lf 499725) (lf 1008926176385433690) (lf 499725) (lf 499725)) (node (lf 133605092925651) (lf 9298239969427482083368) (lf 133605092925651) (lf 133605092925651)) (node (lf 131957302051044) (lf 1062954524816015372) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 3691175955) (lf 3260777) (lf 8117306064141126238228) (lf 3691175955)) (node (lf 135801968320663) (lf 9150449830861283524624) (lf 135801968320663) (lf 135801968320663)) (node (lf 1117015867253227672) (lf 864791189114060854) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 13724936103172250566740) (lf 860285396503117862) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 8117288054694580748428) (lf 878307490654584856) (lf 8707800041680603316260) (lf 8117288054694580748428)) (node (lf 1581121) (lf 105563317338136) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 9298167925027583557696) (lf 1843423) (lf 1843423)) (node (lf 2072701) (lf 105015977410616) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1138821) (lf 139104127525053) (lf 1004410481660166204) (lf 1138821)) (node (lf 1237135) (lf 927848736091652124) (lf 9003001991155533185062) (lf 1237135)) (node (lf 46734412128261) (lf 8855364980474223640600) (lf 46734412128261) (lf 46734412128261)) (node (lf 876647) (lf 138553498501216) (lf 876647) (lf 876647))) (node (node (lf 92919001391241) (lf 3277077) (lf 1099000918718709842) (lf 92919001391241)) (node (lf 57728185999399) (lf 981890282822516800) (lf 9002920938456868274236) (lf 57728185999399)) (node (lf 43435743043599) (lf 9150593952646429409308) (lf 43435743043599) (lf 43435743043599)) (node (lf 108807751488355205487820840) (lf 882810539452432392) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 936836693155233928) (lf 3260747) (lf 7674611223571009454092) (lf 936836693155233928)) (node (lf 7583686673) (lf 7084252365015470014480) (lf 7583686673) (lf 7583686673)) (node (lf 64327672045589) (lf 963875879145439278) (lf 64327672045589) (lf 64327672045589)) (node (lf 7584194665) (lf 1004411578487455764) (lf 7584194665) (lf 7584194665))) (node (node (lf 10268893321) (lf 3187075) (lf 7453331363877431509012) (lf 10268893321)) (node (lf 1531963) (lf 9150593946049359642640) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 7822284280641524072506) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 7986667575) (lf 860285396771553322) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2483101701) (lf 2056431) (lf 1004413780731969604) (lf 2483101701)) (node (lf 10805813401) (lf 107214597963822) (lf 8707709972986590625834) (lf 10805813401)) (node (lf 1035945575865442498) (lf 8855193845887406506012) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925283) (lf 1117012562409111628) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 3522847) (lf 630578718380752904) (lf 13624254603)) (node (lf 92919873962120) (lf 16107724912) (lf 8707800059272789360708) (lf 92919873962120)) (node (lf 62128917192783) (lf 102265856147496) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315742795) (lf 860268902083624972) (lf 7315742795) (lf 7315742795))) (node (node (lf 12013756563) (lf 3359063) (lf 7453331359479384997900) (lf 12013756563)) (node (lf 12550856883) (lf 927820693310390288) (lf 12550856883) (lf 12550856883)) (node (lf 16443416725) (lf 123151745384494) (lf 16443416725) (lf 16443416725)) (node (lf 1153054011597586640) (lf 1004393987374891044) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12550627467) (lf 1597475) (lf 8560036937906308562980) (lf 12550627467)) (node (lf 35738222026781) (lf 7084306412609045069848) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555702301) (lf 116561118134336) (lf 53332555702301) (lf 53332555702301)) (node (lf 113643749955258445950943288) (lf 990896932791222314) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 13221666949) (lf 8658034753) (lf 945864786217418822) (lf 13221666949)) (node (lf 1400995) (lf 123158389325870) (lf 909830483788398648) (lf 1400995)) (node (lf 120410416439435) (lf 7084387479601361141788) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906709733) (lf 9298239996915272777818) (lf 15906709733) (lf 15906709733))) (node (node (lf 702640716170477700) (lf 3359031) (lf 1044909887320424456) (lf 702640716170477700)) (node (lf 499755) (lf 1080977173353726030) (lf 9003074068540780544074) (lf 499755)) (node (lf 1080987069898670224) (lf 131952670539816) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129722712141) (lf 891817738975625228) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 14295408787) (lf 3473761) (lf 8707773006888699510796) (lf 14295408787)) (node (lf 16443220117) (lf 7600896307069098344464) (lf 16443220117) (lf 16443220117)) (node (lf 14430036119) (lf 1117015860944044078) (lf 14430036119) (lf 14430036119)) (node (lf 16846315699) (lf 945860936114782244) (lf 16846315699) (lf 16846315699))) (node (node (lf 85837127663780156267462668) (lf 927848735286345744) (lf 7305757420083579682852) (lf 85837127663780156267462668)) (node (lf 16980123837) (lf 7084369463003828371480) (lf 16980123837) (lf 16980123837)) (node (lf 139103053717661) (lf 9150512907644345892928) (lf 139103053717661) (lf 139103053717661)) (node (lf 8255266907) (lf 1004413779524010034) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 13355835527) (lf 3260675) (lf 1062972121162809418) (lf 13355835527)) (node (lf 127005875314855) (lf 878307492936286266) (lf 1062964968028782648) (lf 127005875314855)) (node (lf 51132727140421) (lf 123155772080156) (lf 51132727140421) (lf 51132727140421)) (node (lf 6912794663) (lf 127556167467103) (lf 6912794663) (lf 6912794663))) (node (node (lf 1140957193) (lf 3506497) (lf 7231862344203410636812) (lf 1140957193)) (node (lf 7315365925) (lf 1080987068958376032) (lf 7315365925) (lf 7315365925)) (node (lf 133605092909203) (lf 954863182198259758) (lf 133605092909203) (lf 133605092909203)) (node (lf 1957999) (lf 860277698713649172) (lf 1957999) (lf 1957999))) (node (node (lf 10268893319) (lf 3244397) (lf 9002758786880050085908) (lf 10268893319)) (node (lf 1107989974220062870) (lf 123154966773776) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1794139) (lf 8265006136212335362102) (lf 1794139) (lf 1794139)) (node (lf 16980549875) (lf 860290894061338662) (lf 16980549875) (lf 16980549875))) (node (node (lf 8117414157133615890572) (lf 927848735823216664) (lf 9003074047650059616292) (lf 8117414157133615890572)) (node (lf 106115624304800) (lf 8265006119719660945432) (lf 106115624304800) (lf 106115624304800)) (node (lf 1843297) (lf 14362001484) (lf 1843297) (lf 1843297)) (node (lf 68727329366109) (lf 108864469516344) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 1138823) (lf 9445872513899808129212) (lf 945860937725395004) (lf 1138823)) (node (lf 1826959) (lf 1008913529384468508) (lf 909820588183715882) (lf 1826959)) (node (lf 11953940565910645915652) (lf 9298113859841822457880) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 106994141370981130044981282) (lf 981897974504865868) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 756688309946753158) (lf 3424537) (lf 1062972122370768988) (lf 756688309946753158)) (node (lf 7046766629) (lf 1080971125838446656) (lf 8707809062073997606972) (lf 7046766629)) (node (lf 100949364644899552838074382) (lf 11274666024) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13282196226605860028456) (lf 909832137216704520) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1812111379) (lf 3359055) (lf 9002776796880513089548) (lf 1812111379)) (node (lf 532497) (lf 8264843985735028801552) (lf 532497) (lf 532497)) (node (lf 16443416787) (lf 1116998268757737518) (lf 16443416787) (lf 16443416787)) (node (lf 132507192107241) (lf 1004417076045676564) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269787) (lf 3416479) (lf 9002857866071852417044) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 9298275985030361579536) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057755) (lf 9298023806540972556346) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712130743) (lf 860290894329774122) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630618117) (lf 2023647) (lf 1004418178778546244) (lf 4630618117)) (node (lf 10805780625) (lf 107215269134382) (lf 7674755355251759988778) (lf 10805780625)) (node (lf 8486466157489704943750) (lf 10469359644) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8929278100447367282850) (lf 1135030259721961548) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7453250302387237781643) (lf 3309861) (lf 6272631650169745866760) (lf 7453250302387237781643)) (node (lf 127554691580040) (lf 116553870311459) (lf 9003002007648207601732) (lf 127554691580040)) (node (lf 53331750395921) (lf 864783492532666408) (lf 53331750395921) (lf 53331750395921)) (node (lf 7181262891) (lf 860278797688422412) (lf 7181262891) (lf 7181262891))) (node (node (lf 1220629) (lf 3539287) (lf 9002857861673805905932) (lf 1220629)) (node (lf 16308986035) (lf 1080943082922688528) (lf 16308986035) (lf 16308986035)) (node (lf 134704470204565) (lf 954876376337989678) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679219) (lf 1004400584444756004) (lf 7852679219) (lf 7852679219))) (node (node (lf 1286173) (lf 878287698908119056) (lf 7231889378995314442276) (lf 1286173)) (node (lf 68723570860061) (lf 819738698689396760) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556701) (lf 131954281152576) (lf 68725718556701) (lf 68725718556701)) (node (lf 13872528070710125199416) (lf 1062954526829281322) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 1543577607) (lf 17249050873) (lf 1044943978019749958) (lf 1543577607)) (node (lf 11342749829) (lf 138551552344110) (lf 891820483057057848) (lf 11342749829)) (node (lf 1053962173196812426) (lf 9297996768450533867548) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443613413) (lf 9298276029010826690656) (lf 16443613413) (lf 16443613413))) (node (node (lf 85771571798148) (lf 3211577) (lf 8117414143935113560072) (lf 85771571798148)) (node (lf 2885984269) (lf 1008922877850550356) (lf 9003002015344788996178) (lf 2885984269)) (node (lf 63227757764691) (lf 1080956277062467624) (lf 63227757764691) (lf 63227757764691)) (node (lf 8389533805) (lf 936853735249412108) (lf 8389533805) (lf 8389533805))) (node (node (lf 10268876933) (lf 3162467) (lf 8560226075896518934540) (lf 10268876933)) (node (lf 134153036513428) (lf 9297996761853464100880) (lf 134153036513428) (lf 134153036513428)) (node (lf 16711868629) (lf 1135043453861691438) (lf 16711868629) (lf 16711868629)) (node (lf 68727597867123) (lf 1044940127917113380) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 121506572230797) (lf 1008895936393117712) (lf 8707709969688055742500) (lf 121506572230797)) (node (lf 1564735) (lf 8264961083723387158552) (lf 1564735) (lf 1564735)) (node (lf 1135030266232520860) (lf 9298113881832055013440) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599019) (lf 990896933328093234) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 7305658333200028598407) (lf 3326211) (lf 1004418179583852624) (lf 7305658333200028598407)) (node (lf 1035920284480454790) (lf 954870335869190202) (lf 7305793462074738245692) (lf 1035920284480454790)) (node (lf 51132727140365) (lf 954848888547278876) (lf 51132727140365) (lf 51132727140365)) (node (lf 15638257831) (lf 1004384089891045384) (lf 15638257831) (lf 15638257831))) (node (node (lf 82209907356971112272592904) (lf 3195205) (lf 8117306059743079727116) (lf 82209907356971112272592904)) (node (lf 7449468971) (lf 1135043458626453624) (lf 7449468971) (lf 7449468971)) (node (lf 8929188018558074372242) (lf 1116992771199516718) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7449960495) (lf 860280997248581652) (lf 7449960495) (lf 7449960495))) (node (node (lf 14429642899) (lf 3178869) (lf 7453250299084138692628) (lf 14429642899)) (node (lf 66524816023607) (lf 1080943082922934288) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398212635) (lf 12214435894) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712114405) (lf 1004411579695415334) (lf 16712114405) (lf 16712114405))) (node (node (lf 221207) (lf 981891931351760920) (lf 1062940778772758566) (lf 221207)) (node (lf 140750441922720) (lf 10201169944) (lf 140750441922720) (lf 140750441922720)) (node (lf 12986944728738600452128) (lf 16643981388) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 114852675792889672658419804) (lf 114362027737144) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))))) (node (node (node (node (node (lf 286725) (lf 139105067180253) (lf 127556167467064) (lf 286725)) (node (lf 1319055) (lf 107212853067804) (lf 8560136018197622521894) (lf 1319055)) (node (lf 680003) (lf 927825091357147160) (lf 680003) (lf 680003)) (node (lf 17248821469) (lf 138552290541646) (lf 17248821469) (lf 17248821469))) (node (node (lf 9740061023700435124228) (lf 3293449) (lf 990907379560972370) (lf 9740061023700435124228)) (node (lf 31338833174565) (lf 1135014320964337722) (lf 9002893916859104002108) (lf 31338833174565)) (node (lf 59929625468941) (lf 1134992876326453276) (lf 59929625468941) (lf 59929625468941)) (node (lf 15503777959) (lf 860280996443275272) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697043081) (lf 3162439) (lf 6936723446222775697420) (lf 114908697043081)) (node (lf 532527) (lf 7084234350616960499728) (lf 532527) (lf 532527)) (node (lf 64327672045651) (lf 1008908577555300398) (lf 64327672045651) (lf 64327672045651)) (node (lf 16040943823) (lf 122605479067668) (lf 16040943823) (lf 16040943823))) (node (node (lf 1253401) (lf 3252619) (lf 8117369114535909539860) (lf 1253401)) (node (lf 66524816023593) (lf 9298086833846011674640) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733439179) (lf 9150539923744552026166) (lf 121510733439179) (lf 121510733439179)) (node (lf 16443547861) (lf 1004423674323501094) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1597579) (lf 115457138689183988937637950) (lf 1044957721713770556) (lf 1597579)) (node (lf 4362346525) (lf 107213658374184) (lf 1098971775351849002) (lf 4362346525)) (node (lf 1026937276495052932) (lf 8855446045267516456984) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876131) (lf 981901273039798348) (lf 1876131) (lf 1876131))) (node (node (lf 2885804043) (lf 3440925) (lf 1099005865245966440) (lf 2885804043)) (node (lf 7046897705) (lf 1597516) (lf 9003074060844199149628) (lf 7046897705)) (node (lf 8781650092566125297806) (lf 7084369471799921393704) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905372803241) (lf 990896930509520904) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5570256915) (lf 3211601) (lf 945832893065134092) (lf 5570256915)) (node (lf 1466419) (lf 7084306408210998558736) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 15033172014) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419347153) (lf 1044940126843371540) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 6107389979) (lf 3383707) (lf 8707773011286746021908) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 7600761203478323494936) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718605901) (lf 1116994970222952506) (lf 68725718605901) (lf 68725718605901)) (node (lf 16577650871) (lf 1004411579963850794) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 10000343173) (lf 2105473) (lf 1062957277017636932) (lf 10000343173)) (node (lf 15101075617) (lf 113260637044782) (lf 8707854088174666743850) (lf 15101075617)) (node (lf 58829979623499) (lf 1080949679992455196) (lf 58829979623499) (lf 58829979623499)) (node (lf 7047258149) (lf 9150593980134220103758) (lf 7047258149) (lf 7047258149))) (node (node (lf 5167521805) (lf 3326247) (lf 8707601867903835865096) (lf 5167521805)) (node (lf 58827831861259) (lf 131954482479180) (lf 8707800062571324244042) (lf 58827831861259)) (node (lf 123709085573265) (lf 8265006128515753967656) (lf 123709085573265) (lf 123709085573265)) (node (lf 15906726059) (lf 1004400582834143244) (lf 15906726059) (lf 15906726059))) (node (node (lf 10182981044251920580612) (lf 3490139) (lf 8117450174931155845132) (lf 10182981044251920580612)) (node (lf 12685041813) (lf 7822239221555506102288) (lf 12685041813) (lf 12685041813)) (node (lf 12618104422856248672326) (lf 981901273039798318) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577896691) (lf 882810541331480612) (lf 16577896691) (lf 16577896691))) (node (node (lf 51129237020685) (lf 837759150552727568) (lf 8560054952304818077732) (lf 51129237020685)) (node (lf 12953559227) (lf 927825091356901400) (lf 12953559227) (lf 12953559227)) (node (lf 123709890977949) (lf 963875879145537600) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249018089) (lf 122607492333618) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 4764917767) (lf 17249018049) (lf 1004417079669555274) (lf 4764917767)) (node (lf 30239724199943) (lf 954870335600754742) (lf 1062957271447273528) (lf 30239724199943)) (node (lf 44535388921869) (lf 8043645193033766928412) (lf 44535388921869) (lf 44535388921869)) (node (lf 15369543845) (lf 105014367084580) (lf 15369543845) (lf 15369543845))) (node (node (lf 5301985295) (lf 3391803) (lf 6272559594774731063308) (lf 5301985295)) (node (lf 499749) (lf 1008923977362178134) (lf 499749) (lf 499749)) (node (lf 102158438002440724053245970) (lf 8855419032465845207080) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104396091621) (lf 1004423672578670604) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1677910035) (lf 3342691) (lf 8707908114877520871436) (lf 1677910035)) (node (lf 31339772796967) (lf 8043645186436697161744) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711852185) (lf 9150422830154240180278) (lf 16711852185) (lf 16711852185)) (node (lf 13724936103172250681444) (lf 1099000915631702052) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 121508719730837) (lf 878287699444989976) (lf 8707773020082839044132) (lf 121508719730837)) (node (lf 1581247) (lf 8043618169236979400728) (lf 1581247) (lf 1581247)) (node (lf 778331) (lf 9150566950839874437184) (lf 778331) (lf 778331)) (node (lf 16846250203) (lf 1062972119552196658) (lf 16846250203) (lf 16846250203))))) (node (node (node (node (lf 155659) (lf 139104664527069) (lf 134153237332024) (lf 155659)) (node (lf 1269903) (lf 878307490923020316) (lf 8560226090190170095654) (lf 1269903)) (node (lf 1728707) (lf 1080947480969445400) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 136354072559706) (lf 843877) (lf 843877))) (node (node (lf 92919001325703) (lf 3457297) (lf 1062964973599031378) (lf 92919001325703)) (node (lf 2751782921) (lf 927848738507571264) (lf 8117477222917199183932) (lf 2751782921)) (node (lf 44535523139655) (lf 9298113862040845713436) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528037642341) (lf 122604673761288) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7674566190327676371080) (lf 3342663) (lf 7231889365801174908940) (lf 7674566190327676371080)) (node (lf 7583686697) (lf 9150269686876188377104) (lf 7583686697) (lf 7583686697)) (node (lf 64327135158293) (lf 105558217064494) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129856946281) (lf 882810540257738772) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330428900450345598996) (lf 3449251) (lf 1098959680723943444) (lf 10330428900450345598996)) (node (lf 11511308769138242404392) (lf 8855419019271705673744) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8191345281055680184474) (lf 9150666024534118629430) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8121147495) (lf 1062972118746890278) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1089541) (lf 2105567) (lf 1099000917242314812) (lf 1089541)) (node (lf 6509830169) (lf 954870334661230632) (lf 7674692304856976687146) (lf 6509830169)) (node (lf 12027736550504854511682) (lf 9298239960631389061144) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1892515) (lf 1135023662652096588) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 3408159) (lf 5460866824533992112136) (lf 9597722763)) (node (lf 128104447402149) (lf 14631329882) (lf 8117477227315245695044) (lf 128104447402149)) (node (lf 53331750412365) (lf 8855256902879259574312) (lf 53331750412365) (lf 53331750412365)) (node (lf 1117024664621465768) (lf 1062972116733624328) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 12013707411) (lf 3277139) (lf 1098955282677432332) (lf 12013707411)) (node (lf 11289920815357227327522) (lf 864770297587679248) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14832803989) (lf 113254932774958) (lf 14832803989) (lf 14832803989)) (node (lf 1085498367919587536) (lf 1098983322371915796) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14698127515) (lf 3539327) (lf 9003001981259928535060) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 9150287705672744402968) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057749) (lf 9298276008120105762874) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926621122665) (lf 1004417077522071594) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 11074117765) (lf 8658067521) (lf 909835989198389318) (lf 11074117765)) (node (lf 417827) (lf 117660831105070) (lf 8707709977384637136946) (lf 417827)) (node (lf 99740291179273090748661770) (lf 819740899189112860) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852564549) (lf 9150566961834990714964) (lf 7852564549) (lf 7852564549))) (node (node (lf 86321394720907) (lf 3277107) (lf 8117333079141820743688) (lf 86321394720907)) (node (lf 128654337392778) (lf 963883583041880142) (lf 9002956974950468698186) (lf 128654337392778)) (node (lf 123159329751184) (lf 113260972589096) (lf 123159329751184) (lf 123159329751184)) (node (lf 15772246187) (lf 1004406080392364044) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268876947) (lf 3375457) (lf 7674755338759085572108) (lf 10268876947)) (node (lf 16443138197) (lf 9297978747454954586128) (lf 16443138197) (lf 16443138197)) (node (lf 16577650899) (lf 1008926169741606958) (lf 16577650899) (lf 16577650899)) (node (lf 16577880275) (lf 909832139095752740) (lf 16577880275) (lf 16577880275))) (node (node (lf 85837127537679366701088780) (lf 878307490117713936) (lf 1044925280483213348) (lf 85837127537679366701088780)) (node (lf 16980091067) (lf 1116976278525034520) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218709) (lf 1116998268757835840) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615723) (lf 1004410480989077554) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 11208302727) (lf 3162371) (lf 1044946177043005514) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 1116999922186387510) (lf 1062960569982206008) (lf 88859811084653856798556166)) (node (lf 59929625469003) (lf 10469605404) (lf 59929625469003) (lf 59929625469003)) (node (lf 7986815079) (lf 122608834625599) (lf 7986815079) (lf 7986815079))) (node (node (lf 1187857) (lf 3375425) (lf 6272631652368769122316) (lf 1187857)) (node (lf 892989) (lf 1080983770423492698) (lf 892989) (lf 892989)) (node (lf 118211795902611) (lf 837769590141796398) (lf 118211795902611) (lf 118211795902611)) (node (lf 138554573168874) (lf 1062972117002059788) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 5838659603) (lf 3309929) (lf 8707601874500905631764) (lf 5838659603)) (node (lf 855784546461073558) (lf 9298023783451228373008) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136353804877976) (lf 7600923349557583544374) (lf 136353804877976) (lf 136353804877976)) (node (lf 139104933028083) (lf 1004400584578973734) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8117414157133615939732) (lf 13087473688) (lf 8707809048879858073636) (lf 8117414157133615939732)) (node (lf 4362575929) (lf 864774696439644184) (lf 4362575929) (lf 4362575929)) (node (lf 1827035) (lf 9150666030031676768320) (lf 1827035) (lf 1827035)) (node (lf 68727732084829) (lf 122608163455032) (lf 68727732084829) (lf 68727732084829))))) (node (node (node (node (lf 1204357) (lf 9445872513900345131228) (lf 891817742196850748) (lf 1204357)) (node (lf 1564823) (lf 954870333855924252) (lf 6936777505910978658346) (lf 1564823)) (node (lf 11953940565911115702338) (lf 9298086838244058185752) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 942183) (lf 136355548954736) (lf 942183) (lf 942183))) (node (node (lf 6198790635083801870468) (lf 3293461) (lf 1044956072647655516) (lf 6198790635083801870468)) (node (lf 57727112241161) (lf 981891934036115520) (lf 8117504244514963456060) (lf 57727112241161)) (node (lf 61028197523471) (lf 819747494782418984) (lf 61028197523471) (lf 61028197523471)) (node (lf 13282160193960349040680) (lf 1004410478170505224) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 936836693155217544) (lf 3293515) (lf 8117333081340843999244) (lf 936836693155217544)) (node (lf 532521) (lf 85771570872336) (lf 532521) (lf 532521)) (node (lf 64327135043605) (lf 981890277923356718) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194641) (lf 909832138022010900) (lf 7584194641) (lf 7584194641))) (node (node (lf 10268876937) (lf 3219847) (lf 7748479269057321205780) (lf 10268876937)) (node (lf 33539064487979) (lf 9298167898639304491024) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 8043645209526441345082) (lf 1810525) (lf 1810525)) (node (lf 16712130803) (lf 1004400584847409194) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 4630585349) (lf 2056415) (lf 936856487451033668) (lf 4630585349)) (node (lf 10805813393) (lf 102265520603182) (lf 9002857878166480322602) (lf 10805813393)) (node (lf 963883583311200390) (lf 819740897712652316) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990851) (lf 1135026961187029068) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 3178789) (lf 6936606350433440595976) (lf 11476787339)) (node (lf 127554691580068) (lf 16644595832) (lf 9002947964452679057476) (lf 127554691580068)) (node (lf 53331750412305) (lf 7822257249148155150376) (lf 53331750412305) (lf 53331750412305)) (node (lf 7315742763) (lf 1004384090159480844) (lf 7315742763) (lf 7315742763))) (node (node (lf 14161240211) (lf 3408215) (lf 7674692288364302270476) (lf 14161240211)) (node (lf 12282388627) (lf 954842291477266448) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206597) (lf 131948912148526) (lf 134705007206597) (lf 134705007206597)) (node (lf 1990771) (lf 860280998322323492) (lf 1990771) (lf 1990771))) (node (node (lf 14698111115) (lf 117660831105059) (lf 8707610890496253411364) (lf 14698111115)) (node (lf 68723839311931) (lf 92369177608216) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057693) (lf 117660629778496) (lf 68725987057693) (lf 68725987057693)) (node (lf 13872528070710259515448) (lf 1004423674591936554) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 13221798021) (lf 8657969249) (lf 1004418178912763974) (lf 13221798021)) (node (lf 1466531) (lf 131954482479150) (lf 936852081955274808) (lf 1466531)) (node (lf 1053962173398212802) (lf 102265050841116) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443580645) (lf 9298276025712291807322) (lf 16443580645) (lf 16443580645))) (node (node (lf 79174300680324) (lf 3424567) (lf 1062924286098341896) (lf 79174300680324)) (node (lf 352269) (lf 1135020368882270286) (lf 8707854109065387671632) (lf 352269)) (node (lf 131956429430928) (lf 136350717116456) (lf 131956429430928) (lf 131956429430928)) (node (lf 7584194667) (lf 1004411577950584844) (lf 7584194667) (lf 7584194667))) (node (node (lf 86321931657349) (lf 3490145) (lf 9002920912068589207564) (lf 86321931657349)) (node (lf 16443023509) (lf 8264979093723850162192) (lf 16443023509) (lf 16443023509)) (node (lf 16577650839) (lf 1135030259721961518) (lf 16577650839) (lf 16577650839)) (node (lf 16309182643) (lf 1004418176631062564) (lf 16309182643) (lf 16309182643))) (node (node (lf 85837127663781805736230924) (lf 954870333050617872) (lf 7453331372673524531236) (lf 85837127663781805736230924)) (node (lf 139101174472861) (lf 100065759117336) (lf 139101174472861) (lf 139101174472861)) (node (lf 1135030266232520916) (lf 9298086860234290741312) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8255266875) (lf 1004417078058942514) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 1098989372571549770) (lf 11208417415)) (node (lf 127004935774343) (lf 13087752250) (lf 1098993765584617528) (lf 127004935774343)) (node (lf 59928820162629) (lf 131951865233436) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040927463) (lf 860264503768612872) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361882121) (lf 3522881) (lf 7305649320498383061004) (lf 44531361882121)) (node (lf 7315169293) (lf 1117015865977405536) (lf 7315169293) (lf 7315169293)) (node (lf 133605361344659) (lf 981884780365135918) (lf 133605361344659) (lf 133605361344659)) (node (lf 7584211023) (lf 1004392886789505044) (lf 7584211023) (lf 7584211023))) (node (node (lf 12282175639) (lf 3285391) (lf 765693304271880212) (lf 12282175639)) (node (lf 9076653868811560468630) (lf 131951059927056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 8855301946572114755638) (lf 51133398278219) (lf 51133398278219)) (node (lf 16443662549) (lf 1004406082137194534) (lf 16443662549) (lf 16443662549))) (node (node (lf 270363) (lf 954870333587488792) (lf 6936741474914936373286) (lf 270363)) (node (lf 140750441922748) (lf 8855301930079440338968) (lf 140750441922748) (lf 140750441922748)) (node (lf 53332555735073) (lf 14630469708) (lf 53332555735073) (lf 53332555735073)) (node (lf 68727329366077) (lf 122608834625592) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1204359) (lf 9335178535360133824700) (lf 1004418178241675324) (lf 1204359)) (node (lf 8191210140627507527822) (lf 1080953531236483100) (lf 936842186350592042) (lf 8191210140627507527822)) (node (lf 97926681115943859833552900) (lf 8265123213309972791320) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 1008919572671742028) (lf 1892581) (lf 1892581))) (node (node (lf 756688309946753156) (lf 3490073) (lf 1098999268176199772) (lf 756688309946753156)) (node (lf 31338833158153) (lf 1116999922857476160) (lf 9002956967253887303740) (lf 31338833158153)) (node (lf 114912858300615) (lf 927833887449923624) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905372803303) (lf 1004413776705437704) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3422724115) (lf 3408207) (lf 846753699786588172) (lf 3422724115)) (node (lf 925761) (lf 8855139796094808195088) (lf 925761) (lf 925761)) (node (lf 14295916693) (lf 1135012667535654958) (lf 14295916693) (lf 14295916693)) (node (lf 132507192107217) (lf 945860935041040404) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1946378259) (lf 3441021) (lf 7453367392674450538516) (lf 1946378259)) (node (lf 103916399648939) (lf 702645107840745496) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555816989) (lf 12482871354) (lf 53332555816989) (lf 53332555816989)) (node (lf 16577880279) (lf 1004406082405629994) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2483200005) (lf 2023615) (lf 990899682979577924) (lf 2483200005)) (node (lf 12953329817) (lf 1335342) (lf 8707773023381373927466) (lf 12953329817)) (node (lf 1663051) (lf 85767007617052) (lf 1663051) (lf 1663051)) (node (lf 1876069) (lf 1117024657037197388) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3326245) (lf 738665109437841416) (lf 1155085)) (node (lf 127554691563656) (lf 116561319460940) (lf 9003074065242245660740) (lf 127554691563656)) (node (lf 62128917192721) (lf 7600923341861002149928) (lf 62128917192721) (lf 62128917192721)) (node (lf 109412288176133265261412394) (lf 1004393985764278284) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 15944596496403) (lf 3359067) (lf 7305793435686459179020) (lf 15944596496403)) (node (lf 102816619585683) (lf 1116971880478523408) (lf 102816619585683) (lf 102816619585683)) (node (lf 9003002017000365523092) (lf 981897974504865838) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986896979) (lf 105014366765092) (lf 7986896979) (lf 7986896979))) (node (node (lf 51129237069837) (lf 89619861717008) (lf 7305676355290286866468) (lf 51129237069837)) (node (lf 4362575901) (lf 837753097467314200) (lf 4362575901) (lf 4362575901)) (node (lf 68725718491165) (lf 136352327729216) (lf 68725718491165) (lf 68725718491165)) (node (lf 16712130805) (lf 1062972119015325738) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 2617319431) (lf 17249050865) (lf 1062958376529264710) (lf 2617319431)) (node (lf 15369314469) (lf 878307492667850806) (lf 909834881834975288) (lf 15369314469)) (node (lf 8634058124478159274122) (lf 105563585773596) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906676933) (lf 9298276037806919712880) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 3277113) (lf 8707709954294892953608) (lf 1171471)) (node (lf 7315218469) (lf 1080980471888609364) (lf 8707908158857985982556) (lf 7315218469)) (node (lf 63228026200147) (lf 1116985074618302504) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584194637) (lf 1004417075508805644) (lf 7584194637) (lf 7584194637))) (node (node (lf 14295441557) (lf 3195235) (lf 8707800028486463782924) (lf 14295441557)) (node (lf 134152365310100) (lf 105562780467216) (lf 134152365310100) (lf 134152365310100)) (node (lf 14430150809) (lf 7084387493895012302902) (lf 14430150809) (lf 14430150809)) (node (lf 66528306159701) (lf 1044957720103157796) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 88521223348365) (lf 1008913528579162128) (lf 8117450188125295378468) (lf 88521223348365)) (node (lf 532543) (lf 8855256894083166552088) (lf 532543) (lf 532543)) (node (lf 1135028616763703452) (lf 8043744292016778559552) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980599003) (lf 1004423675128807474) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1122313) (lf 3350935) (lf 1004423677142073424) (lf 1122313)) (node (lf 8486322021408760414342) (lf 981891933633462330) (lf 7453367414664683094076) (lf 8486322021408760414342)) (node (lf 59928820162573) (lf 981870486714155036) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911047) (lf 860277697908342792) (lf 16040911047) (lf 16040911047))) (node (node (lf 79724190736521) (lf 3227973) (lf 8560027917512914272268) (lf 79724190736521)) (node (lf 3154436111) (lf 5756068777307456864272) (lf 3154436111) (lf 3154436111)) (node (lf 8929206032956583854226) (lf 1135007169977434158) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7449731119) (lf 1004396185324437524) (lf 7449731119) (lf 7449731119))) (node (node (lf 12282159239) (lf 3195253) (lf 8117333085738890510356) (lf 12282159239)) (node (lf 31339772715033) (lf 1116971880478769168) (lf 31339772715033) (lf 31339772715033)) (node (lf 67626072629275) (lf 136351656640566) (lf 67626072629275) (lf 67626072629275)) (node (lf 16712114389) (lf 1004413778718703654) (lf 16712114389) (lf 16712114389))) (node (node (lf 516119) (lf 1008913529116033048) (lf 7231970444888118886438) (lf 516119)) (node (lf 1597507) (lf 113259898847256) (lf 1597507) (lf 1597507)) (node (lf 12987084341976450695200) (lf 16912449612) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672658288700) (lf 115461539381304) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))))))
set_option maxRecDepth 524288 in
private def p37658 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24fc4a089a7133a253c49b85ff03f215229fac8530b623784114895b03a222ae47c88aaa7e7069c3ec84db0b014fc611e819aa7df1f841d446038bca180a213c04b084d4fb62f885ed0ad14fae33e86aca7d31c0c380863ca7430fac0bb836e9bcb254c4c6c98f131937862f282290b6217fa1c5c38b1bc22ed41be8bb29bc30e241c18ca687170e2c1c0838717a9330e6608cc309b633126eccdd91bc2136c6f246ab8cfa1aaa909c46b090a455a906c667274146be8d792bd0a1a4b72658c4010082051c9d1841c89fb1d5c27e4bbb99622eea62dd3cf18d60ecc62d5175a2ea484c286920ca53f3cc484a850d209946768ce929f0a1a4a1a27ec13909f94f9e9f38c950b5a32129f3c5b10b7638ea9f2cbf907662faa9f1c62d004209fa1d5c3e907554f86101820d0335025e024806f012d32c69f0838506f632c29f0cccb06fe35e29efc20b0432066a9eec05708512eee5f08bbb06f22fe29edd3d1046a08340f753d9826213fa9ebc5f10bda15b29eac06f04fd4f4e2f785f109f11a06342868110890cc61278330a7a308d40cd53cf87720efc6cd53cd881e04c427e53cb8fc20eaa9e4cdcf190a0ed46d3536990be4da29e3c40f09f92f5e5eb837917d94f1633880610d3202249e1c96f110f253444353c1881619ec21c514da29a455c2479160a5534aa4959848f256d4efe129867d04f50fe61f3823f07aa0fe21d6c3e907594ef61f487e107594eee0d681f0a7730f9c11c83f4a237446c88682d92275446e17782d522354c0e1769302a767191434c4419880210621fec86d07f94ec69d893b3228e11ac8b153b3a7624ecc2349148a76f191420e53b584a20dcc14053b388de4ec68aa9153090245029d7c47d08f2119c9574e419c6639042ce8e38a75b11c423692baa75700f49d4c64b083d240e4a68902912f253444b53a787161da29d2c4010906071c99f93652747241444cc8ed11314e8602b80dca73f195433e8260a73b218c40e539b90da091c1fd539987ae4e5e43183faa72b213c1f944bf8bca215c25f8600a727090c1fd5391880211dc325841aa71f232c448538d881617cc2f8843c9197265446541178dba1b7c71e4111822e081c088538b827214021b4c3e306d1021601b841b010a4e2644188fca70f196c06e5385806e106a9c1c04f01b94e0605a8458a6ff06bc0d58458a6fb17c40c0802d0352087a464c9a711914dee2f28601039e4dde4a888a5933a2292130c7dd0fb618f206ec25104c1036606c801501b909f6129827ca58f02d422d52b587ce219c1fe514fa29e4ad49bb92aaa29f453c236846b22bd453e9638485229d4de61f383fca6ef11cc2359142a6eb02d422e53738fc613c42c853718d8a1bb29b7c8f512af25644ab536d8fb2069c1cd536b87d21fa49b4c70110894d9e2f783e90fd62112212c055084907d612383fc83e707cc10181f4a6cb145c9b1c11f02914d86323825aa6bf021c9aec8b91107265c441535b820e03529acc249116e096a9abc7e110894d5642f8816a6a724d44d3889aa6a321c447d534f902a0f6a9a6c7f50a2a1daa9a5c1bd02914d260c3814683bf034c0ec81df043d25d64c38974a68f078408280d2a68b1fdc3b5487790ee26043b553438f4e060c1b949119222265447d5341804e0054212533f8c9e010428b841ea67b1c8c38e8844a677143c0908148a67308a410085ff115a269c4a7533782924cd645d889592ee2252999c16b0f2206443dd9331913e25644c8532f87c605a43c9836b0f7623544d38988a65b1f7c2c850b9a65a0bac17490b8a65b42c417890c6813f02cc069409d813e004c04e47c78d521f063e087c710891cd6206932c8e5f1cbc4168734a65b1b3c05d845aa653001c002932c825704b4095821ea38b232c4ca897c91834ca4460482185c6471240fc81f10522082996c73d0661231e0c0821e894f17cc253487f90fe231a486c94d1219241e4ca891090e321c44835325800e0014992532b920e4ca64ca8968923725ec48d453d881214f2471c87f11c524be43b892e8013002400093278ce210c24b5c69910e721cc4b55325872e1cf419948cf90ee233a484c87312114c8e204853308454c8620486670849230e461899711994c7e4cb88c28a7b198c29e491788121964212453d8a7a109a43dc87b122d4c76299931b8812109a98cc99511814c5e2048424a62b19cc34c488f92aa1bce4bd888e830305f40c0802c8ddf1bcc31086eea62705fc0bd802ca62305d40b9802c87f70f9c1fd530f8fbe06bc2c8530d8e621954399530b879208e41fd530991ca269c4cc5307811a0244016530585d60ba4169911aa6070bc416b9234a6031c6438b9278a4c74c04931846d24d94c06238848324bd4bfe0d581af08b94bf6417882d08161034255526fa5fa49bc242925ea5fb11cc2369266a5f7103420492fb2526121493f52fb88e611b494252f98c861ec43b252f784a600843168280a5eb094c315834105014bce56184db15814bc64188829035a0eaa4f0c9e1153a273c18a8a3c93c34bac52b831113c14ba69748a8ca5df4bbc9768df9097e2dc2977cdfb1c2612f45bb52ed897612c470252eb86260c944e052e9948a0c4c56352e780e601dc10f50bb80a210a2857d2e7215e00c401a90e4a15f4b9c85d803b215d4b9e0198039007e42c2972c23307e5) (ReplayFast.packedGroup 6 0x8e4a45c86b07f5522634c948790e622e2a42c87b1161520e0d083b503a552062db884d0c0151fe0d087d3073951f6434860ca8f71b1c166511585d244520abc86b0e6505360ab814d005951e62958568a8ef248c4b2547592c624e42a5547390da4da2a0dc60328360642a38c1a103a622944a885fca8df22fc482546d812a08f4a30946b842a066aa34c7d90882160a9f9c3f327e60642a33c0e7093551963f58594a8c716542c984eb0bc1518604a945f847a0432a2ec17706e5516e87d82d32229516602680d4a8af229c44e818ea8ab24fc4515453914a22baa28c801134722ac4d1544f834e160aa26c165043d512e42685b30dc24eae9d58600a89319f413e54478476174c3065445835e164aa21c687087551060d185ab287f1f442c1543d91da2682a1dc23502b607b2a1cc8a1129150de47a89570c0550d69bb81d2a867068c0e954318342074aa17c045285b02d406d542b83a650a69bb8600a7ef22a40e953f3913e23d29dbc1a30fa2136c2c053ad8fa216029d5c801275325dc4a843fd87ce0ff29d2c90311614e7e4b0894ea72b21f44a7538584724de2035c06b00da087a9bdc87911614da611f9378a6cb08044b253618e0a12a29acc64f281d4d36475895aa68f25dc40153398ffe1924400532f8c9e4d620efc04d03bd4c9e2f2933883f31e440fc52e584524dea042c401010917fe42985fe977719249a649af8ca24d124d6c383265d26ae2f793f69353179c9f949a788e64eb24d2c4852755267601b93b68fbb1f749b4499b87162eea4cbc253273d26561ef9394931f10049d4498788024e124c0c041274907d643481f492f7100c993495984924d824a6c045268d251e0209364865b093c1964453880a114a300c5e50c0110be201842e8867100c219436b87c60daa138c24b04e109b6125826c84df092c137426b849609aa227c405089d0c0e1f2830284b7092412d4333849e0cca197c24f065d23e61ef92e487e70f7c1f9441b8802106a20bc401082d107e200841e89cf101c2734431880610c2272c40709c9160e2f38582893317ac24c48ad91f222b2056c8f9015923de47c88f691d723e447548db91f2236a450c8f9114108064ac820091532564454492392b2248a476c959128d227e4ac889e802323b400848bf91da22fa446c8ed11192226476888891a723b44694879929a21e2498c94d126125e64bd8978924325ec4904939931e24e24bbc99d133525064ce89409233267448c48e7933a239a4b0c9a712c121f64d3887c927f269c49f4935934e24d248ec9a7123923964d388e491ab269c46a497392ee26024a5c9771295237e4bb88de9227261c4894927932e249a46ec99711b922d64ca88b490df2654437492b932a24aa413c9af104d259e4d4882692cb26b441349639356209a4b0c9a5104d1afe4b986be8c3b258c30e495f92c218724aec95f0c3922d64ae861c9167259c30e48b192ca1872100c8b3040122b645a8200911722c4100487d915a0802056c88b0159004643e801090f321e4008487590ea0042437c86f0021509e02a853926350e6e1f0839a873b0f841ce45858bce16122c0c5e70b01151e2f485468a9317a42a4454b8bd2152a24ec5eb0939126e2f5849a889b10142264451880a1142274c40709d150962f285fe8bf717942fd45fd8bca17f2214c40908514cb62f7932ca2e708cc8b953ff855a4ffa9f7c3e927dd109e2048426812f0ab404b43fd848e0ff29eac25327a942ee20490baa7bb10249ee53cb87d24f2a9ecc40f27b112fe11884bea6ff10349bf5381881a4e029c5c75727154dd62069374a67f100499f536d87c24db2963c40d258d10962048424a6e717bc9b9542380a24c5a98ec65926394c3e2e6930ea647015499144ab8be612aa165c25505950b3e12a82ce859b0954166458d8bde1632211c40908451086204842088bf103422f4459881a116222bc40d08ad12962f984a4894717cc25144a98be612a21b8c3eb06e10dd61f5837486ef0fac1bb44f9881e13e21d7c3e9075d0ea61f483a8874f0fa41d3427f84a609fa13dc25304f50a0612982808a03103c28044fb881e13ea13cc25304f110ee205843a8ab317c42ac436f87d60dba1b9c3eb06e54c2e1f4930a8687095c1a142d184aa0b4221cc40b087110d62058434886f102c21b445b881a116a22ec40d08b913fe20784fe87ef0f9c1fb43f587ce0fd22cac5ef0b2916462f785908b1f17bc2c745938bde164a97fc40d25fd18362f6860c887b102c21e53e38cc24e0a9e9c40f27a518ee31d93e2a73308e49cc534387d64d0aa10c051122d14f602a853ca83f0cc49c78148a83b063ca0dc953113b263c44e48af915e0802a0cc0410839505e0a49415a7461072a09c121196124ee4ac893a91af263c46b5411847a0452a07c769281b10744818982a2eb047c6585171a2e245d2a05c23907f5502611f83faa80f225c4c154058d0a19f43e444298cbe10a2a01c6e50dce18f2996c1b7265910f603d86870879500612b87e10fb60d0a20ec401083945ce2f2885b0bfd2f5e8b98bd7176e0dec6544bd7870a2f5a905c7df0b9a206a8b9cbed1ad60dfc65d44fd881e13f28b8d17122e6145c90551718a1e142c8b853ff84a201249ea93fd8c3e03729fdc227076a4fe60d081d0a7ef06dc074821e83f3214c2f493f309b6)) (q (ReplayFast.packedGroup 6 0x42ea7b6c3e907d604e609c875706853da636286e89df31964aad4e838fda0f6a6cdc2d31ed135de02a931c97d7195498b49179bde0e0c6bb42f989920452170c2e1009e2ed47b48beb270e0acc17c957f1df20d4416a8f7485f32fac170804f270e0acc7418f7107de3dd41a2835106a60be47b68ef91f2200cc48b957697d70b845da8f691ee20fa441883eb107e0f9c7c48beb1df20d5c1a583511f221f247b68f750f62316c1cb8d6702b2366c1bd93e497d73dc47c08beb06a60fbc7ba4beb9f0204f47c482e1176a3da47b8821707d220c4104883f1f221f2432187b11ef255c4741819b03162f3c1618beaaae3097c170804f1ee255c41f78f75068a3db439e95770ed225f446593291f1b0dec183831d167e02545e74f799f220b845da8f691ee248349f18f791f1a010428b95771eda0d141718f749f0355fc7c482e1176a3da47b88843106220fc1f382d52b063dd408383531f021ccc7c887c90e321ec46f755839f120b845da8f691ee220c441f83e705aa3dd41a98f910f921ec4ac0cb6d0612347275ec3e907ce3af2abfc13d05c22ed47b48f71042e0fa410483e71d06066c0c58ebd97ca0b0c5e04bb587d255b2170cf7107d220c441f83e71d7a0b841a98f912afe2ed47c487c90f62366c68e82c31ed255e41788f8c976b55fc75e82e106a23be401c83531f220d147b68f71042e08241f382f92b0248349c38f790092193c741819b2aea062c5da5581aafe0b841a88ef91d7a3dc410b821b04120f9c1598e83021a066c0c580f5160d55fe75e82e106a23be401c83531f220d147b68f712afe3e2417c95770c923e34abc82d71ed10be632d835305f155fe75e82e106a23be401c83531f220d147b68f710c8655dc28185171ef255f602b957b8cce4c6a48bc3531f22193c7bc8057122d0be67c883511df2140c28b93dd1ef10b8675e8f7505f20b847c68f692af30fa4a3d55778e7a047cab9833111a2232c44b897d028e0e243b4557386fa0decab955758e7a047caba833111a2232c44b897d274f4e9c0a3557586fe0e04ab9c147280e1da2ab8c5030a2e4c6c7bc556f8d9e0b42ab6c0b305954cd60a3933512b155ae3388061086555a63318426aacf00fc0a3933504b5559633893b2aac719ec21d55618cc614c4213555f92e622eaaaecf8d05ee3af2aadc04b262d556639e8768aaaf1964213555587d601bc13c536189924d82aa9c3e10fa6258227ac62b087213d42ac555190d64da2aa7c4db08821684965475590ca1a9c39647518eaa1d42400c7d310015536062822503a5552e434824509961832aa4c6c70dd152460739490aa8f24bc30e454b8f2205ac2a554df8462038ca6f8602aa8b08fc1fa5543806a0a7c328935d81124d7412d554180be00dc044953fa7121062a9ec1b90fd61642a6cc84d29b154ee07480eb005954e60d087d30735533e12394ceaa6f166c22084af25890dae3ca817106d554d612192b4aa670f14161947eaa6316dc0e9552f82d61e442a4552d8b7e5142a95c177033554a628f81628d6306841de86b0a8a30ef4a2850d58b3a38d2358c6b128fd42fe153829923e50a6e85f82a90536473a85fd0d5053a42fa9a6d34d2849549e1e993b891b7180ca8e88db12b55496989802d066e0dcaa91c33b07551ed63c983830f695486988819aaa3f08a40d1859f286b50d4a1254cb8452532aa7fc38329fd54761c181690f260daaa8dc2f105d643c2a8cd12d05d2474208bc1171cb61b8471c55178fa25312a8ac6dd1005544e0c18558976316745d855118fa24eaaa87c22f032154363c887b6a9ff05a4a7f4137a762269c957848525a104ce09b8133043d542e3e9944a89d713ac2b84c938b6616d42cd8c92aa130bc48f8550784860fd2a82c4ab0999540e0b081eaaa03090c9bc54ff90a6506e117941aa9fb090ca7dc86b26f153e61ea949ea9ef004c00e80da9c8f03bc06c4b859c8e2e542578b849c8f12f42598e46a9eb0fa40d6821ea9e7171c30654f19862167461154ef90ae1b743e8859d100153460b894d0a9db02cca7554bfa97e106aa75c6c7059d526616780b70166044a72cc3d12931392625784bd16e538fe71f8e5925da38ea71fd4eb1c7e12bc72454eb897637f2a65c1a10fb2167c1ce86b1a996074a357c6af0c3e1ac2a74c04501a5539e2f2816b272a180aa72c05f04e1538e3e88800a8af515c0eb4c95a9c632542df8e3aa9c716dc2d98c84a9c3011c04c54df89325376490895482a706a40a981eca9b716bc11794d9a84a4ea43ff54d786d2236c41354d581c603846a153ab909a4eaa2c7c40f081a163aa69c1ad03dd53463ca8368924b22b449254cf90da1832a66c9a303a5532e45488e8a8a306843e9945103a5532644e888aa98f191420d51e9a2b60ba48f454c583461602a61c20f0b255306439895ca90b521422854bf8d3252f643988fca97701fc13194b98d160af2a3ec23b28f952de0288428a91f0fa4a4754b5a7525092a59c20f022952c60258422a95f22940e954ad8282073aa55c94112a152a6a37841ca88f2184a23539390d64e4aa53c1a903564c1aa52c0d126f921d64678874a94706a40d5802ca943098c15e549f84864e5aa4ec74b2799526e4a0891ea93306b49de549790560dd2a4ac79f1089524e22094918dfe1262a47c7e507561d463a88844a91b) (q (ReplayFast.packedGroup 6 0x423c021956f8a16557ea54825aa65f4cd41418f6d0ce210041f483eb265e3d5439d850b2abe0a04314862b0686008c09782d11dea3cdc020824d0d6e4e9420e555f88020fa41f58059003a007c03783431cfe18c44ce82d111f63cdc126955ea66b0fa41f5827904f6007cacc532f80860924338840104b64cbc45e88b9120621cc20e841b2aca1a5c3af86d511690caeac783e907d60cacab78fe5266a007c03783430c561d3413d904b20c63ac47b290ab0506566e01b95aea66b3f9499a959aab4f01840c58088a66b0fa41f582810c560d0c097827905063db4ac795ad266a3d2c82a95a71e2556b67b0908f1e56569e02189592b4b1434a54533587d20fac140862b068604bc335827905063db499a8f551dea1434a4ec041083a56b447e5335808656ba7f2d58f07d63f347e88f3b1fca010c99a827905062564141949ca66b4cd431483e9003a0b4416f8f94a66b0fa41f58281003a0b7c99a559ba0963d1c8238fcd05ea0d24809556f9eba429c8518fe106920bd4812508192061072195c32b121140de1f486290cd60ca47dc8e6781660b42484c9091eb93736314866b258e1234218490985d6428a22ec1070c0a135a195c32b1212117269bc2eb208d24261f582eb1d5a01bc140862912120b4c7de490987d20b323a0d58f07d619ac338828100de3a62387c8bd1206106a22ec84310620f9c7a38f610e5a1c5422e8f4f08d637341838d3688bb56c416c8f368657093cac783e907d61c3c14182a304f209ec7a38f4b1eca3d8402c801d0c5218ac3358401006e0b4479b86b706523d3c22d848d12f621c448488fb12ba261c3a2845d1ea90ca635b8401049e0fa41f5846b0156106c47d88b510de0cac1948d608e1f563cab7870f20623d2c82f80430e82413c23595a708351d06ac795b12b351c3e421883107ba40dc7a38e671ec21d047a7870f0e563d4c38984771bf51d0601b867100c2100c127846b0d6a106c47d890511fa21c445a88892b491c3e01b8e670ce20184201824f07ba56c479b86b7210225bc45886970d321cdc3a287430e8221443878f5512ca24ec22e841b11f624144388889086654bc044445d87d612042428f591d72148c2c380b509fe117400f862905014206ad88f370d6e00dc33880610806093c4868887120625ec2198089083a261c2468541030e140c24095891eb2161c3028f550ada1d143d588b512d2559281bc67100c2563c421821b006a4204823895905be22dc45e88b91f4221c444388732b6225ec0438697095603bc38684b909a240da840d5b72102261aadbc0352b4d420601a867100c2100c840899d120a23f444488732b6b021c1908696a10300d484095af92b2527633895aea103140c01a867100c256cc438897b086615044ac88bd1172221c4398089010e1a640c384b30f5642042b686052136144c2828f2b293a423aad9c035116e2562ad8c3e90d9e02ec16855af917256b643995ab8e2a1a5aab7c3e920963d94855804305be3f04ad38987090a11ac7789077016a55baad3c905117e2562ad2c87312f610cc3a287430e82022434b86990dee54bc42895a392762592acbd3c72125564601a8958aabf19c420195a480970b84ac7804b0c7e199c32c86630cbe0fac30f827b05060a0403783e90c4200741688623003e0d0cac880590026108cacb955f1e96417cacdc2df1f49565e7ae90a305be3ee2aafc3e905a2565c79b8fc11f7a14cc29580352b363bf47da89592abe2eeaacbc67108060934ad38f651ec2566c29986b7116a3bd4ad19596ab4f00d4ad395a985be42aaad3c24d0ce2100cacd8959116e569643888b512f61af435b848d08b641caad1c97d1775566e39e873b0a363f62ac8cead1cfe0b7c7434d7d8d6e22d2212c013262d0fc635e844e86d7005c98d404bab3617a402582e12b1e0fa4421821b07ba082410883eb07ce1094a1193170842004c00a852b2b220a040f6862908ba12ac6d88d9f1a4235f46fb8c6f1be61e540b881a70fb2089c37f959511b225941f8836aab4315dc63f559bab361082acfc35910261e22acec3831b9d566e02582e12b1e085c41f851b0ab237d2accc62b0685012e170842100964c5aa44c64729122562acac5eb01ce0802ac9cb0306fa2c1a99ac2cb1f29392608f93348097563c1f483eb0026005400b802f00aa012c02b805104f20a0414186290c5619ac33e82d106863924ac98fa505ba3d2aac9c3e905a2564c77a82dd1df9564e1f482d12b2639fc16e8e86ab270fa4168959108ba564c23880a52b2e0924030840307d20fac1a1959510e221bc2198121023e15042808fd8ab2f14ac7ac4e4987d20b447748ed51cee3ae4724806108b6256424688b710e225eaacac881018e021aac9cfa905ba3d3a724cee91d6a3b547628ed91cee3ae47608403049e047c03080ab12b221e445e4b759c9238142598b74ab2320e4108851b0a561642ac7c3eb2b1b1a1c03d8280ab1700fc0c59334ab130fac22b84592b0f18a400e8280ab0b1b149ba55838a064c6aabfc099003a0352ab8c1e501b555762c39374a7cb01c421d531d81561af42284f918c0a15b27c4c8151f0307a41ed4f7983d20fa41f38f7190260f6a799c6631ee1366e1f583e719e20e0c5e042e185c23ccc6cd82e11e662ed4abc955c97d701445f54f758f8a1d2c3c44f718a6e) (ReplayFast.packedGroup 6 0x4156021825b11723e4643993b289730b840258009065612e4acc8401008656b412d88b7117a22e44388887120621ccad98987133a140c28b85110a16010c3ad958f07d63e44335867105023fd4789905920aa004c02c801f2a863db40c3835b03ce058a7c8d3b30d2e1ec47fa900300c2385c2188433030e12c42a08f911ff956ce1958009008656b412d88b910e60fac3a095b300de0a0430f86292b6f4cbc34b55b38eb6563c74c8d371fc956b61f58283054609e413d95550026007430f862907d20b4474382db1d220b743788e7707b2036aaccc04b2af24f361698fa0a66b0d8c268835aa65f1c3437644b985c2012c004832b07d612e4281932f0086107448288bf04b60a0c151827b2aaa187c3148eb10f0a1bc2997c04b05c2412c32e8785058e0a0c15195551d290b1e170958f009640c433882c7117221cc34b870d0ddd0b1e1f5825b006a0b1c74a44b985c2012c004832b1bb612e44b888bf04b6010c01f904b1e1e55e41aa92f79f420b6c8094ddb85060a8415195551d1912e6170804b2b1e12e481886710d2e0b8402580090656412c32e870d1bb6204480986ed0d8e393e16d8fa09bb719743c486310dd112e6170804b00120cacac7804304b622f4481841d1bb6418cabc8fa509723c4c1aa82db202d12e632e850d0a26415482c874b0971376e33886970e1a0b84025832b07d64cd430f86bf8c521bb2268c3e907d604bc1a1444b808e065c04c439982d65434056d331031d0026195958f07d60f9c7a38f5d1e9602b4225800909a2243c438888911f64cbc77a83991eca0d5479f8f43279a39fc01b82ab2aca385c1c183891ad50e66ac78f4b0d7e55541cc8e7f030e00dc70b82ab1e7d1afeac78f4b050655943d88f3e89a30cac7a380ad1eba112c004958f1e9619c47278ef500824cbc482889911124bdc7ac85130d7e0a0c34b84d11bb63d92268c70d1eb23bd41f483eb0cba566414086290c561ba44088f43039213440a4559985063bd4ac78f4b00de39fc70b818b1e7d4bde1958f47015a3d7422580092b1e3d2c33883eb25ee3d9432e880f0f1218ac318827b0dd20a0c9ecc70d0d2d4bde7278ef506563d1c0568f5d08960024ac78f4b0a2e376a35fc3eb04f60e6431581870d7d393e1958f47015a3d7422580092b1e3d2c7278f591e7e4f647b287b12aca0a0c15595551cfd393e225958f1e96393c7b285111bb73cfc1f583e70f6255946ed83791b0d393e727958f1e9619c41aa92f71e7e3d0c4828889279a39fc03082ab2aca1a5c70b8087030e0e2418a8d9aa79b563c7a583eb07ce5554141956507de065c5f683831ad5393eac78f4b0ce200dc73f955505063cfcab293cd0f623d0c1aa8f648013563c7a58f5d0ce225a44b7887112064cbc77a8e4f1eb24bdc7b28511083a105c01e800908d23ae42468f4f2adf1b1496352f7ab1e3d2c1f592f704a619741aa8f3f1e864f3420e841b0a0a11a42418f551e9e3ae43a581310d8a02d4026863d005a01646e653cdab1e3d2c41c821107d60f9c000803d006e10cc75c8e7f0a8201bc14083ef0c5637349e68f4f0b2a3d5423485771b91393e7ae896f12064cbc77a89691c9e3d949ecc65d2add393e438958f1e9619c4200883904220fac9ec899d083a105c73f8001007a002403784331d720a0479f85410c5637343d893cd1e9e16542208e4ea7b321c4200850b1eaa3db40988f3b049e1cf445a93d90836261c017803d1cfe3ae4ac4c19703ca058a9ecd58f1e960facac482810c564f349ec85410b0e10bc2218f4eab131acc02c801d08621234221845b1e9d55be1f5880f0f1218ac99ac27b050201bc15f532f808210748bac50d0a2e144c7aa8f651eb21d2c3ebc65d0973203c3c4444bab1e3d2c338840107d6140c25c8283089639fc03782811e7e187c31487d712d225bc4388903083a105c000803d1d7237347a784691eb245d40208ef4a2eb0fac03782810c564bdc12983e9008e055401683431e76093c0598f370d7a22d439e853b1ec91f5e33895650d2e1ec43868f650f0a1ba235fc3e907d632c4268c119023e0d0c79d44b98a064cd41cc8f3b030e057c8ba8ef4889719c403085030802267447d88710862123447e8873120a222401b80870d2e03bc25c870d09a23d4a1ccc3eb07ce266c79f40ad8f56563c7a58f5d0da620c41f5883f1e7e1f2432e877f0ef61dc40568e7f058f01bc14080c18c521bc2056c671080200dc03082ab278a55940c5896912de3bd443888cb110e240c1a78355086210cc043841b1e763d0c0718541049e4f347aa8745025222d4199886f0df60b1c22587d70732030405686bea0e7145c8ba4fe5808641cc12d4e1780c2022269bceb10f623a32484c03f03160a7c9ae46d981ea021a195c32b1a6e3d1a195c32b2b1e1b644848f4b2b1e0bac82f49099212385c7b080431fca3ab4aaa82832016096c3d89073917221ccab24fe5808619c439e824f0802018415195b32b6e21c445a841d083610c4288850b091a110c84d908f20e6161cac44e1792120bac3ad8843106220fc3968f3f0f921c543d88e168db30cac36c8f5d1fc2010c7b6933521160a0cab746d98802563c7f28f4b1fa2417c12480431eda4cd482a82830e76142c12d88b7117a22ec4818973133a263c3b587410db222d27f2cfe51eda4cd4141932f1ec2)))) (q (q (ReplayFast.packedGroup 6 0x21de327875b0086096c45e89031b0221dc0c5841d0a16376c78f4e898f561da26edcf6d06bd3606327804304b622f4443808910ef39ec28b8876921b3d1c74a8f0f0ca200d40c5825b117a221c04180ef01ea035c768408584f20fac33e8281003a016400993bf05060ac415780851e8e3a54328803504b622f4443890d010e03bc07a8ed103ca0352486c6511d2a00d412d88bb12e622f4443801f003a0164009890d1b02020c07780d69b0319446c08ddb03c60b9c8094ddb830e058c281818707d60f9c0b1851f20761cec3b48383071231326c0c187207e20e410883eb037a058c281851f2076164439d87690ed60e0c2df85ab1b0124361748ed0810b1d6c1f5867d0502007c00e805900264efc14182b1055e193c042890d0a0614442858f591d4e421c0218f6d04b6550c45e8187110e058c043835b01ea078c772490d8c9e21dc01b841d0ebe241407788bf01ae096c485c0f51d7121de32786d91cfd1d0636286550e4a1bb2042c3eb0cfa0a0400f801d00b2004c9df828305620abc04295710e811d7e01b875e8e83193c3a08e7f1d7200dc07a875f883a4e2404347418c9e1b66021955e810b193c3ad85030a1655c404281e70ebe010c12d88bd110e1b643a08ea28db30d6c7b686d91dc11d7e7aa87419eda0d6a042c64f0eb6058c0c3875f1cfe3d5475c8f6d01ea02141ad848508f211b47b08f530e823d3a3afc64f0eb6010c12d88bd1206550c20d8ea31cee3db4242847908da0d6c7568ea11d3a1d0632a8725102a3da213cc3eb277e0abc13c8f3e89731c94354427985a62f947cc400980960b8413c80088887061c658432b921a22c2194c87712150b1e28c859284f70aac01b890511fa2224439808907064eca13cc44309720cacac78be504f20a0c13d90311d2a0b1c4b4896f1196221c7d08ff11d1200cc787835720960d2c1a88fcd264a404a163d58f206219c47f8828309721a6434b87b10e2a0b1a13dc27905062f94ac783e907d61d7c3a080371bb63a647fa8f9904f619c4030808701de035c06c801d004602d41408ff90c3e18a431583431f8a0ca480586f107b23ba616a8fec9d33563c3af82790e82376c01b840105062f941f483eb1d123e941268e990112022c02c80ef01ea0a0476a862b0cd6035c7f08023016a418c1a1904f0f623f4435e93b30e7a530274cc18b1e260d447744e89906220fc0308e17010e062c74487c906ae3bf41a982d51e153a260c383e7063a0c246cd8d1c9bb7097413c4dcd9d6a569c76a427b9fea3b2403086d884f30fac13c801304f51d065f2832b1d0e1d041a98dda8e830cac1f58eb11a6e1d04009825d04f11d066e68be506563a1c3a0827b05064ecc4b78903083a145c73d83511bb70b547484dcd97ca0cac7438741005e010473d827b05064ecc4b488cb06960d4474493251d2109ee1f593fd04f51d7e444897106561d7c01b80410e8239ec74683571a6e0a9c9d9475f911225c44828be50656563c20e841b1b9a376c141875f202e3fd474c86710d2e1c3437786ed101e1b1480184691ff1405e6ed8283111225c419582170412405c33895650d2e0d4c1ab819b0e1a1c5481b83ef0616366a81bd0290dde203c78585132041405e5f2958f1f4a3f861a98ee985aa405a3afc889120a106c20e83e9106220fc1f387c91fc21d7c77490630f62144428b90591e260d440f28c5b202d3ba64448905083a1d7c2818971110221c420086712aca1a5c3d88d370e1a3f04030824d0e2a10cc7748541206e1bb435e80ab0c6222d443784dd0232565a3afc9710802403c7fa8f991d3219c4ab2824d0d2e1d7c38688b30d661bb27f0c9711fc23e6416b8ec89fc33f84242846d1dd240dc16b8fa4a06f19c4ab286970f621c349b890769b9b0fac6e64ee9a1563ba482f4fe19daa3bc4774c7b12ac93a668058ff50ce256aa222d0ab0a22426a221c4b92086110c1f584451b9b187c12f827a888b11148518be51f72563c82e832b1d56018401b83eb1bb60a0c80380870112555407780f503163ba479380d70696007405a8fe1050240dc837444597ca3ee41958eab006e19846ed844305060cac33090072aaa3a64ac7905d1d56018441c883107d6021c04480ef0316036406b8f27088a00740f183570502206c060444386562f947dc90072aaa3a64126958f20ba3aac030803708020fac4408889120a107420d84430502007406d8445212e144428990a706ae3c9a222ceab042e08240f281e91e4e066c812818b07de3af2221c50310e218ac3358dcd086210cc8378443088a150445a886f09ba04649e3908aaaab013c74cc2d71dd1376e1f58279002603725f2c3e907d62f4e1669587059512e625c90430c96428c5e995791f712f4e25c90430c9e429cac7905d06563aac01b8611200e3aac10b83e904120fac1f3834d06a60d5c7f090251e4e066c1cb818b023e2f945e9833306f223444438e16897319043228643058f411c82595791f420d4c163432b855a5552163c2d5202500260258009058e191c3228f46858f410c3298f5c8013012c170832b00120b1cabc82d31f710b1e170804b00120cac418883f09721eac3e4865d0ef6376c74c82c6a0ab01bc1404e999bb60fac021825b1fca22e44398e9900fe415433582bf04f53a66ac783eb0e823a6434a806f0e1a0a04accc6290dd1) (ReplayFast.packedGroup 6 0x96c45e88bb112e221c481897311be393c0c48dcd0a061434289908b2126421c32b874d0f8a1e241a4880f203a0bd48474dcd8012010c143955e933704646e647398046036a0c4cf6d07d20fac1f38517267e1ce475181210e764cec0a387690ed606241cdc38307120e6c1de8d5e8e73145c7b681070e721cdc3b487ab133639ac0c3827921151ce628b875b07d20fac1a193350232399c39c81469cd7041c28b83e9108620c41f5899b030e02540a386af02324c341a1862b0d59266e08380450a2e1d6c7b6825707d20fac1f3899b011a0d8c7338739028e0464090834320f618dc230802d016a41a239cc51703121ce2733c5171eda0fa41f5933b029241ec08c847708ea0d0c84790870c62188c40a86f08e730ec41f483e7037a0e6c741876c87371d6c7b6832707d20fac1f383830712357c6b881a10a7e165c0e988a311ca0e6ca9c87390ed5393e0048043050e096c45e88bb12e6225c45b892b1eda086c1048ee1024214340a38149030e393c778873b09ce13a43b4876b0a8216ac3d585711dca18140894e4f869234de1738ecc935f0e2c042844507ba3b240778f6d1e0a34dc0048fff1d1a14344d74d379e0a010c7b68107200e39ac7ff8ffd02421434054900f0cae1d341a4825b1fda22f444b89030292107c0e484772006402c65bc80f0f8a14b43c440a98152096a4d7c05f0ebd12e632a84b887bb0a14004438b87163b42054c73b0a1e0484203800904960f7445b88bd117624ac44b897309ce13a499d81470ed21dac3c8816b0fa216ac0d1822310921eec999899100be23b4100886f0152160a46fc05f0316020a1c9c50f0e764d121c5cbb52799021622284d10c620d1c0428ed12026117472740858012010c0428985117e0a1412d4085868e134431186310e6e0d3c7b680851dc23bc4766850b0ed626bc3f686f11dd902161a384d10c621cdc097834f1eda0134042838b08ba237c3b582d31f3a1fe41c98fb492b30df41c48bbc91bf40b416d8fc088bb0fa4733439383ca14bc0cb816287170134281838b21261414ac4909e8717140c026850b0a2256248434085809a010c1a3812f069e3db44ac825b071622ec46f808508ba140c65b850b0a2240741c99086996f1174281804312b2096c45d88df009a424c8168505213e0e4e0f28163030e0fbc1c9445d80862564aaf408589a21cdc193808508ba1da24acc009050e0a24746438b8f560d1c26886230e6e18ac1a782591eda34dc004826307d20fac1f3908b214e401c81282bb0a161dac1c5895902be0edc65b4d378012098c12c86d492b30fac1f3838b02be330236ac2b50d5911767b68327010a142c7ff44459eda0024125828b0ce63ab4200804308ba0d3c268812f0e6e18c4311834712b222dc45e88bb11724c6445a8887120625cc4398e7b088a34dc02f80871d4e09ba222c04d001219cc41c8831083a106c34b85030daa1c340cb816303ca206c37484449a6f3a8c7588d370a161da273dcee11de23b2428589098f621da222ecead0086002414582591eda242478f8eb51fc2141479189591e0a22e44398ff51cf6002433986970e1a117438c8f1a9feb0024339868b04c6085c10483eb07ce01fc0cd82bb07164eca7f0c04300120a2ca54895892133ab402180090516256445e89031212145c20e4fd1a8720642484c04300120a2c4ac88bd1206225c200868b04b23db413183e907d624247708ef1024214343a6899d028e0d0c73b8187002e007c15b809a9213010c004828b12b222f44818f6d2b4a3ffc20e8513210e3f44751805f12113f4645c8873001219cc34b870d08ba1c6483d4fa58a1a1072756ced100120a2c7568959007e3c3c5da834725ed3ab676888b910e63e948238715001219cc145868b04b2098c421883107ce1a54756904b0692404c7f8872d056e3f161f78cc89f4b4f347bac3e91ed31b1c7334ead8f623fc2753c3150d2d376e2bb8450921b19c43a0c7190d2d1c3e184831d1a350c96338869685c30c541928bc084f304840a34085a01e0d3c7e2404b8e1e096a004c2e10096002413c8085121a1d046ed490b808600dc73f474187d64efc15882af1d4e3d941aa8f4307de242c1f593bf055e19f4140801306aa3d0c1a78f3b003a0fa41f380d70e82364c1cb8be51e6d1d0610483eb277e086c1588115055e19f4140801d0026036c0f28f59090211a47b087411e9d242e1f78e7f043608241f3810d12162d7a753c3eb0cfa0a0400e801305d20b9c1698be51d823e74750c1e301b53a666b583831b7d376e1f593bf055e376a486c08504f20fac9df82af121a376e7a382d317ca3e826e6c1211d3924361f593bf056219f4140801f003a01640098283055e563c48686530086376c73d825b117a221c04380ef01ea035c6e64ddb8086194c12d88bd1206107428185130a1a3a746ed818b1d323a9a74ec3e907d63db41a1874d2125376e021865304b622f444385131bb6143428180891d333a8c74ac35906be195c4098f749bb7416470b8ea6921b0fac9df82b105060abcac78f4b1cfe3bd47b280370316195c70b8885112a21dc0a385030a2614347ac8f550f8a3db43a5959e90ef047c0908f3b1eda3d52042c27907d619f4140801d00b2004c9df828305620abcac78085121a193c43b8f4b1cfe3bd401b818b0a2e385c6c0d3890839)) (q (ReplayFast.packedGroup 6 0x12e4002800d02523d54004851f09a239fc149841d2712022225ccef500120d9c75c84b90daa193400483670e7a0cc446888cb1262240c4be841f0c2611d423b846109d23d647b08f4f1eaa161cac246d580120d9c000890b09a214d47b29329119a4c7c46e828d04d60c1c1c644d187d6065c5ec44b99dea00241b38eb907d60f9c7a986d509a2057c25c46d58012098c1f58107056a0a345d9815f195919367b2853505830fa41f583e70581184e2ba876b0fda169c7ac81e50a5e177a268ccf5168e0c446b8439387d20fac1f38529058335c45ec8d6306aa05647a183b518a1062679d8eb903123ae4020811f00120d9c1468393008a32c4160805900e23d2c33a841d04e221fc48244b987d60f9c5ea8bbd06222c0a1c9c009051a04f4131821704120fac73f819b056a0e4a0c4c13d1e7600241b38263042e08241f58189020e39fc0cd82b5051a0e4e0c58bb283133cec020811f00120d9c1468189037a05245da88911e6e4c6446582fb071709b430b833083133d4c79d800906ce210c41883eb03123d8439884770e2e360a0c4cf3b027a00241b383e907d60f9c7ba8f3705f633d41ac835f01531e141ed40859eda02140c48f471d723d540548f65069e0d2477a8f3f1e8614345da8f37071600241f483e705f60fbc6808d1318760ef43c28d1e87173d0c5da8f37041208440f78f3f00120f9c17d83ef0a5a344a160c1870316026473f40a9810a062475c80a9176a3cda054c0851eda06247aa873b01523ae47a3850b0716134477a83e907d60d0c00b811900460104015825705820e4c7b095850aea13a449988990c990e4e0428f6d03123d5439d80a91d723d1c285838b09a23bd41f483eb0686005c08c80230daa1dac3f683e707262eec30942c19eaa142c39d86d50ed21eac3b582c1080200241258839108608447a785950d7a237c480861d10ee4cfc33586730da211847ae84b91ea5237e7a787ed0082002444a892f029213a40de85ab1eb217743028f5305f6118469048778802002412589010c3a4cfc335867308d618f47ae86551ec11b56020850b1306225c326c149037a036a1c5cf6d1eaa142c39d86310c46117479b838b1ec2193436a876b12fa24ac274857526ea3d3c2bb8f590de2205416a8f428dab18c431187ed0de1193643b8ef5068e3d0c318845d05aa3cda1c5c63108ba3cdc1c588770c990e2e318845d1e6e0e2c326cef5068e0b8c7a1438b8c623db47aa850b0e760e2c4c1876b0fda19321c5c73b071519361f483e70fee1fd4309cf4307373e047ac438b8a1a24c448184e9267e15d423593751e9d06261c5834507360d341a580a91eda184c7689013176a0622309c6131d6a3c2c5da82d51df9184e41886d310722064309864d02421cec28b80410412084476681eb072625f44c1892b112e240c274933b267e15d40e484771dca17743028edc8c9b2ed416c82ef1f39184e770901d176a0b547d8438b868a0d34778902d176a0e2a222c18b19610e6e1a68085073611143098eed068a40a45da82d51f79184e0548613068a3b34abc82d51d8119263e487b118b5184eabc875b1eda0fa4418883f07ce4f8c1a583450c263bf47d88f991f3a010428b81210c924cec0a3818b1d0e0acc3e48fb90f624f3a324c1210e76145c4488895112e24ac480898309d24cfc3b4876b0aea1ec43f695851f721bbc7d4872508c23eb2309cee927c60b54785901d0082145c39d81211e16002410b820907d60bec309819b1d22062c75e95731779184e3ad883107d620fc1f382b30f9240943d88d1d1f1a33f2054c0850152193c3248f47088b411c1a295792026062616a8fa0815302147b683e907d602a4325839b0e9a0d0c1a6834f02323d540c48ef487373d9485583452af240b41c5c2d51f81062628680410c8a192c31f86110c26002412583e907d61d341a1801f06920d347a18f5d1d723d847ba8f370312224449584e709d215042ba95851e9e02ac43780692ac63d2a0c4c149039232dc7ac40a99e8e0d348254085810a194c328864d1da2412c82383491eea4bda042cf6d00120fa41f58445010a0e2c02181890daa3b8475a81210a1a02a4778874d06863b2400b801f050e096c45e8897028e061c0c580991ced02a61c58085088a062436a8eb51eda3b8428681211cc2010c1f483eb07ce1cec1ee825b015222f445d889712e6051c0a487690ed6088c1cd46d59eda002446f86d52116266c142850d024239d4021825b015222f444b81470292061c0c581bd1b9a3aaa4cdcf6d21161434090804300120fa41f590a70e9a0d0c8038017003e0a1c12d88bd112e051c0c3818b01323aaa36ac0090daa1eac73d82851eda393c4cd804307d20fac12d88bd112e051c0a48187037a26bc6e683430e9a3ac40c5900e9cf7010c1f483eb0a2e0f7412d88bd1176225c4b987690e6e0d0c08c934b135d39ae0218e6787ba096a727c50d0f8a424a36ac6d50a1a145c74e8023002e035a36ac0431eda0f7436a825b117a225c06c81bd2676052c7ff818703163a8c0228099003a035a36ac3dd00860964004826307d20fac4cd825b117a225c0a38149030e06f44d783430c56188c36a8dcd808a55fa4d7c01700460352144c05f05124d720c4c08503123ad446fcbb505a63bf20c4c009135e0a1c077838b0086021422282591eda) (q (ReplayFast.packedGroup 6 0x399c08f88b7117a24ac44b89030292107c281851d0a5a40741c5902084cf010c3298e67117a225c45b88bf065a0e3c3c288cb0802140c1f3811f02920724296851d210e1d141998331072e0ef41da8fb504ce347a196c65300863c047e48e67117a225c25c81c909a10a1e1de876a81530b7c16280a7010a0d7c329804308ba194c0218503065a22f4481841f01523de479183dd08d20cbc78b40a980860cb445e8897176a0fa41f38287097206f405444d18a5a3f7225cc5030292048428e8fd8865b194c7354287823e194c0218503001222dc45e88cb1256225c4818149083e12e41b38287065a0cc225cc5030a3a14b47ff9003071716a41cd432d8e8a047c004838b065a14741618fb088bb00247628eb51d92047c1b3828704b622dc46583310e8a1474770445387d20f9c7c443dd9e46120479542df814e021416f8008858b029c0428009058a0b7e7e68ed11e1e2ed401f811f1f420b7c1ee82fb07150e4619888cb116d0e2e1c588b704b618443078331118609b21c5d31911960e2a16fc0851f9a00241b38ff0858b0e4405380850012010c32982df1d8a3ad408f82c51d823b241b3828704b622dc98c88cb0662185c39b874504e23b8402c80691daa0fa42a6843b278e18a401182d0858b0b14764800906ce1172162c11f0ca6010c28685130a2e3b847728ef10e963b240048367050e096c45b93191196241c198832d0c32185c1368271058a01640348ed50a9a10dc27c848d0aea161c2298ed885bf0fa41f384b905be3c0428985171fba13447f442df8972184c32686d50a2614442828f271e5e3c7c32b874b0f8a1e2440882df1e551b5625c86130c9a21dc286851710fe427c84b90870cae1d2c3e286d50f1121fe309865300860f7412d88b711960d7c004826307d6204c17d887f200e0adc1b38c9690ff145c286811f0012195c74a8e4f1ffe1e241b38737066121de0048f231ef23cbc142850b1e3e194c021800904b621fc45b86150cd619d44838f130a9a10d421d848d003e13ec2ba85871e2e02ac229464d8c9a21da43fc65300861004004824b0e7a142c12d8f1f116e22d435986bd2aba3c5a43bc0090ce60a2c32980431e0a0d9c12d88b7263221da326c0090516194c02185130a2e096c45b93190c9a07a4004867320060d9c43bc2fb04d919361f483e707b6193440986d590220b7c84d464d87ce0fa41ed909f102a56a2309cbb507d20f9c77e85130a2e3ed47e084d183d23dc225cc2d3176a3e547cc800907d60f9c1b38cf5060e35c222ec3e907d6358c1618cf4865f2044197439b82521d142744393ab2a2592133c00904960fa41348267116621bc35980a105a10e460428358871f0b6c5da8efc865f197436286f0858323dc4c9426b9b5636b42cf8c5c83130ccc46988b2814f02147a381891e7d018ea06876a8023092c05380630021062675c818904d60cbc1f483e705823bd4289839a85830fa41f381e307b509ae13585031e7600241b383e907d60f9c7a1835906b60e3c7aa840f02621d2c27f839105823cda1c8c04d0012098c41c821107d60f9c12a95b10166164c01681e5051a0fbc0b18ca7011e0ad21c7c00906ce1d140948331119a237414683ef071d0cbe1358f3b00120d9c1f483eb07ce0cbc7a1835906b60e443bd8f551ace35e428283b51eb2079462943919e863cec1f483eb06b20d6c3bd8d6709a20e5c7ba8f36865f1fb41978f5507b20e441aa877b09710e4613585031e7600241b38f6506be193c39e8767009a04c44c2816311c6061c0cb8391052639fa197c50b0a0a3d944098f5884d73cec004836704d6061c1c48d9b07d60f9c1f48d5f176a0b0c79b426b8f5612e402683930a063cec004836708ba3d9439e850b0a223d547ac813103ca058c0cb8e7f1216017c1498bb51e6e09ac723808284d700241b388812632232c13582c3065d11767b0850309a23d542828f5903ca184c1aa8f430c9a0e5c79b845d0c4218c43c4464d87d20fac1f38d5f1ad20f0c625461390263d0c5da82e31e6d13467b08503107220c410881310e9613fc2688f590b2656c479b861306aa2072309c3e907d60d547a187fb072e35a2268c74b026213fc7b081e50b0e3d3c1aa846b1e860fa41f583e7189e35b41da8d608973140c77a850d0a2e144c7aa8f651eb212e4409835889731d2c79d800906ce098c1f587891d2a18847ae845d052a3cdc15b82fb192d0e4e3d58503072645d477a43939e760fa41f383931eca14447ac81e5269e0d6a1c9cf751e6e00241b383e907d60f9c1aa8f4305830e5c1f78d5e83133cec00483671d7220e410881890c22192c3278f611eca12e426886131dea0e4c1608f550a7604a47ac8591066256144688f4f126215dc2744613823e01040a3938f066113467ba8f3700120d9c1f483eb07ce061c1c48d9b0586357a25ccf751e6e0fa41f384b9072e3d0c40883db06aa06f477a811f0082507a25cc3e907d6359c3bf8d6283133cec00483671d720fa41f583e703123bd425c818709a235c46b183891b0e184c1aa877b1e860edc6c446139e7600241b3804d1eca0d6c39e876903c625f40b188cb02320cc2268cf3b03123bd425c85351eca134428f8f5489a31cf4004836707d60f9c094833111a2232c498897d09d21dac3b4838902c214bc62685ab1eb112e677a800906ce) (ReplayFast.packedGroup 6 0x143c822908d0852005c27d42798a3209e48464e479cea41c423690450cbe10862958420930317b42f781bd038a177440a9026921742944858039007a3ca47239044921742a44d7890b1c8e2604846815f189d26064d7815f1cea41c485490450a222602723ce752152149c84685330a0e41c44c0c8371185149e2938c4e92173ca428a8981208a197c48549818a2a071c73a907108e2260499f8fe3120a307c44c908d0242050a485cf291cea41c44d7890b27be423428d84269c0717c42f785f308b2115c01186310a010b16162890498570d4440e4c258bda17bc2eb4c198bde17cc05d86cf08bd305640985da981f204c2ee4c098bda17bc5d4c7ed0bb9150e2a28543092a124c9b24ba58a0614bc29585190a5a3ca4822908d2152010499f81211c0526be2f789af0bda2e943f685dd037a175c28185f10a5e14ac28c852d1e52411484690a90082193c090873b0286225c4c18e890ae12e9e02b9320974b26bc5d290a518122e9c6078ba8974f30245d289af106e20bc6088ba70a5a20625d3c9af18123044409852f174e3ca2604cba5135e37d441b882f0bda17bc2ec85d7182a302c60484db211a4f4c3a58c1787b2206260ac5ed0bde175c2ec90a5106e20bc6079045182641c42398eeb03d23ccc40c4c138bde17cc22c8457002a188498d4c0f9c8e11ac8384c0d895e12d46074c07980e12ec60a4ba5974a26bc2f78c0d184a203c85493230a5e41146278c190a164232606ccb720e22e944d7852f1bea17cc6278c1309b642325d2c5ef0be632dc8388ba5184a305c2208c10974b3ca465b9071135e17bc2f9880f102a42a45d28c0d296e411428b8c19182730242208c12981b42a44d785030a561464822908d0082193c090873b18192e9e28190a9135e2e9c5d4c52b20892e9e2f885ef0082193c99f8905120222644b981470ed6046409087370a0242325d2d0271e52082c10985ef0be63bac0f581c5174a2ea42208ba6985317b42f88c238f5615c260fc5f10bde35a260ec483083d30360a38be3a80e1daa4d7d099105e26bc5f1883710360f6460685ef183a2ea42da8c0a983b167c2cd8ba4981b17b42f78bab183e16a46064c1b84ea18f25f1d0990bda2f8c60d8c2b0b4e303260dc59d0b3630425f1d0990bda17bc60f8c250b66302a4d7d0990bda17bc5f18c1b135e307460f85b7184930762cf85ab1855306e2f685f10f0a306a5f1d009213220dc10c882f0bda17c41058213107a2f8c81383fb03de05841a7837307562f7460dc77b0ad92f762f78bdd17e62f9c1db8c2497c708642f6883d0bde0f641a483d306e62f7460f8bdb17e630941be85af18461dfc60c4bdd8bda17bc5f18c2b17ea2f742d1837d18361dfc6144be38b3a16645fd8be3183a0df43bf94f09cef0f6440d4e758bde17cc9c08735196e3bac7dd82e5214939ae41b882f284e079c29e865f1031380e9d181429beb380c2f88df49cc3399c3964e039cc217cc2f88e029cc3398483885f10bde11047044e67843a082c32f955b28460432730c5ef0be6115c22c8e470c42005498b90449c9f14f48224e478bde17cc9c08cb71dd612148524ddb8a2e14348548d63211937362f885ef0e6e1cec7718dad826214026d5c97312d9360e2f885ef0232048408f8ee31d8e1d5c2804d67901e175a627c5f10bde360a27eceeb189e3b3c41b882f0416084c41e84fd008600dc0208ebb1cf23adc0cb835706963b2c1fd8ef30f920eac3d893d72a06316a27eceeb1ace313c76786451d9613f420e890511fa226445f887304b6317475d87ab0f623bcc1ab834d1d6e3b1c08f8cb10292061c0e493d70a5a3b9a27eceeb0c8a20bc41e85031b363adc27e93d70f561f2462e835712e23aec45f825a89fb366c75b85030be217bc27e8ebb06ae053c77984fb0a163b8a6cdc5030a2e14347798ee31ac71d2c9e944fd8a0617c412c825b117a221c6b18eb706b2143427e8ee29b1307ac2ec4d83826213ea6bccee31d8e35a6207938a989f313c6b3c2a71d9534de0f385da989f34dc3228d691ace313a6b4cd370c8a106c6b3c90511fa22fc4398c5d1d961ec4779835304b63aea6b0cd611dad358e2f885f3030e065c73c8e1701123b5c02f8d61887a3afa69bc04300823aec1a88eb6989f32dc6278ee7194e140c297841d00823ada65bc5ef0be632b63628456994f17b42f788150bad323e038843698bb19142f885f32aca3b5c21e93151d7d313e23484831db5312e426880297b3323c2ce8c8a97ab193c4be89831196240c994841c97771d0c3e983329767094c12882b6976301eca214b478bca16bc3b185ff1bca1eda581c3cf279526be5d48bb11755266e42f93568c17182c08584d4930b01a4137493384de09c437e879329ad24c605284711bb5242e0528121038e11c42bb81491122241c49584510c3213a2471c39b1262234246fc4e7001a10ca461c4d90b2e230a46ec1c5267523363ef858c918716342bb84711c4d21fe36386f090ef1b1c37647838d8a116a36ac57309722194422464d801610c2309c5d7035e1782268c1af0b2912e62b9879b0ad511761ca82d087bb0a8cac8438f8ce20184218438b8ce65392197c6710d310cb60c3856a85bf24cc162c899028d099e3c1881881531e9ca894085814e021416282df01520d8469b832d0ca6010c28182671e16))))) (q (q (q (ReplayFast.packedGroup 6 0x11b43218503083e23f44398abd0f62401270dc5ed0be61d7c34b8ddb81de1c342694abd8286322c3218699157a0aa47544abd8bda17c40cb857089c700f42999040885310a401e8031007641047548f5b0cce109a214d0a1189e422439d81430c8641b40528abd1d8a10a4820850b08da17c42f785f31c4a389c70d841f09c611246ed88fa885301542144abd814a10148508143213a11cc62790890c8617c42f793231dca4104754850b130e38947138abd1d7a23ea76ac82f107a393a762c249049e3d6c1a58fde991717c42f986730ce2230e7c3843d20b50b767628c8b0a7a230c16e4ebd89c621bc75c905b00c23b947544eb980b217c42f984369bb7241c202844f10de22d402c842d1d790b761ab8f5b05ee0b74179909d1f6e376c81148c39d7220dc77488c31da93b462f685ef0b4a3b4276acd631da9230e28288c29dd311c46b180bf106e17b410582130bde40f42bb88c31c6216bc2d88e3718fe07c4408904906ae0bdc7a44ee58bda17c4770c1970ad53b561ab82e91ead3ae66b180bf20d641b481a84830a0a3ae483a85ed0416084c2f78e271c5216742cf8e2f18fa20440f84c8b9ac602fc10582130bde3c9478c81ed1e4215dc76a8c8b0a0a3c4476ed5691db34f7c4964ed59e323c946b18f210aee11c441b88c30bda17bc768c5b11c613b1629a8ec49d930b5c77f4ec59d8a0bb47864ec586a60ba477b439b8aee0e6a75ec66b271a416a75cc2f706ae3d426edc65d1227204443f41439226376c0a185ed0be2061c3bf85709d6b17bc2f993809d6317bc2f98e1c9d5b17b42f7880f0bb9362679985ed0416084c2f7853d1b113aae40985d69d4701a433a84309d3b041c2674e958aee3a1a748c0510a5610a47284e61908220bc2f685f3099e39842664e878bde37da73dc5ed0be214ac2b545218be217bc2908e7589f64f4c00f862b2719391e281856a9bb7050c0c3892d8bda17c42b549138286061c485c82f0bda17c441e85818f9215c216fc5ef26761dac0de8ba880231cf444c864f0802251c08f876b0ed2088c0d18bbb06660cc42d58581077a05a44a1894911ae23ac456951d002251fa162c52f27ad050e73a907105be1ad4485904508d6050c84c8ddb211a15dc2828003058a42a439d84e9001e00142288911131d0b166ed908d0286426473a90710aee242c822850505be000c1cd8fe3058a0d3c794400388d61ad4496892f122624042288003131d0b164859045028642646ed908d0a0a39d483882df08d6010409082c49bb7050c84c82df1cea41c4485904508d617c42f7840f27163f8c13c8f290082144c08f82c5858a263a13cc51f189d050e6ed89051132242c8228e471e5201040a1850304f1391e29781429beb01c49c64ddb8286140c16f890b208a39d4838846b131e01042978f289a6f017c437414385be39d4838890b208a11ac3698df5106e20bc2f685ef0bae17640de8d371dd607940f48f29103201046ed8d63131e389c846890509c622640a14d3785e20b7a485c2df0da6242c69b8e471ca20bc47754e51906e20bc2f685ef0bae17640f488189c9f1f249f64e479a6e2e94846890b21520b7c3698e7520e220dc41785ef2132205c28385770fea394269bcba5211a242c8548e7520e20b7c3698837105e17bc2959099102e11bc2bb87f51c6d2e9628d85ef0be213ec9e989af8c460daa485c663135e14c4213853d27bd18462f885f3191d0b7e5d2890b05be14c482242df92162e942818e7520e2147429a852d211a3ca484c8121008211a42bb8d37083e184416f84e89a6f2e94485851d211a14d479480410242140c1624be38aee37da485cba512164264297890b21322e9428c90a91e52242c84c8be3208a193c5d2850328264232060c61f01812f8e2958ba49217242c77590a517c64114612c65f28452f8e2cb8ba51cea41c44d7841108d2057c82290a90a0617c42f78f290a7e010499f840f271624147f18899023e051a5d2c90b1dd642942f885ef174a4234207938b189e13ec9e98d631fc63ca400b81190e6e188c8548be32132145498d90450c9e32c25f1c5ed0bde52dc73d85d70bb241143f681bd0c9e1daca038946974b242c77590a50bda17bc69b90a90e762e9484c94b70bae176482287ed037a0794327850b1e5201045f1814a974b34dc85490a51cea41c42f785770a0e309432f8ba49a6f42946b38d372131359e2f685ef1acd34de852865d1cea41c42bb8c250a1214147278f28984b242c7758e7520e217bca118ba59c4e11a4822490ba14a39d483885ef12162e9484c8471184a411469b8d63211a15dc2828e269a6f34dc28e908c9a6f2e9429a90991cea41c42bb89af017e084ca1d85ef1e52071c6394c258a622e9432e8e7520e2426423880bf0be2082c10985ef263614f400b8f2903da13ec0e395a121192e96407852d1849260640785ed0bde14ec2eb490ba14a42a4485909913022e94627908d1d1a41142858e7520e2391c7af8651007634dc7434e8d8cbe509a743c46d083d34de3288c4f211a1cec2f685ef120225cc3b582f30fda34dc8134e47989e423439d8e7520e226bc2f685ef00a610a4822846d007a193c285841f120225cc3b587ed02b2176a5d2c52f13033a0c7948e4713022e92741c0bf1cff17b410582130bde176465381ea9cf717c42f785030a2e) (ReplayFast.packedGroup 6 0x19c402ecf35087a3d32018c00f1e3200c402e80f71e2200f40a1864508da106c47f8975120a223405280bf0bda17bc2f981250bb2175c73f81bd0fda3cb406686b51bb61b8a092c0f71e2200f40a1864508da106c47e8873120225cc482888d014a048c2f685ef0be6140c29685191e623c8439d81250d261d9438687ed09a6177407781bd019904963d88f0681ef398402e40f38bda17bc29b8eab1b11017678e8467091e17cc6f940319e2a00c4788805d1e5a197c2f885f3084a10da02ec2f7174e3bda018c00f1e3200c42f985f11e2a10f477d824b080a050c0918645007a11b4079841b12063a0c79686b511621cdc9e98f2109be0172079c1431e2a3c64236803d0c8a17cc2f8843d1df6048c281841f11fa21cc14886111cfa017c3af8e1b01ee3c72078c7150dc5017678c81430be617c478a843d1df6048c236803d0c8a107c47e88730e2a1a5c14a8f0680633c540528597017e050c2f6820b042617bc2f98031037a07ac1d8805d1e22191401e846d01e2140c2ea841f1c62387471b88fb120a241c4468451019a1ad435d84b704624eaa078cf150416084c05f803103d60174788814301e2184473e40f188da00f432285f30be23c5421e8efb0496029420281231cc6178c14b805f01e2106c79888fb11fa358c98c890710de21cc790827108a205b409486990d2e09ec35d8851126501762f985f1087a3bec12580a5080a050c09185ed0bde1484790852b0bae329c4098f2d1e62190435a84730e765212018c1430be617c478a843d1df602940918e630bda178c2f786111cfa00c40798f1108da03c4322841b1e6223ec29689070bb61144407805c81e717b42f7852b0bb103c6321805f052e00c4052841b11f6241447e9319120e2224439827104de114422680870d321a5c3c980e70df21aec07b87af28ee126a007c0bf028617c410582130bc617cc16e800f1e4a3c6473181ed1e62101405284710c8603c4788803d0a22307447d890511fa4c644838889111a21cc091812708a2186c35c86bb024a3c5421e86111df639f402f80f3052e21bc9d9808904e205b43d687b10f5e209c0c741259e623c9478885110c8600f460e88fb120e11c405280bf0416084c0f6812708a21aec35c861b0c32113420285f10bde12540b78e090a22190c01e8c1d11f610b4092886e82df3cc47928f110a2211c42f784d90a7e389a092c16f0a22190c01e8c1d1202252c4b98e630be2178c2f78f21081e4e2c7818125037e1e443b441bf8a9224f449c88ad12c6070c2fc85c0824f048c2888643007a3074480897311f621c42028e630be2178c2f785770af63c84207938b1e06093c39e95590f5a1ebc45a86b90892259449d81270a8e15240338430824f17b42f885f31c8a167c64441238be217cc33986711df610f478a410f990a167c71d40f188e217bc5d28be31e41017635a8f2c801f0b7400785331da9003e21482dd028609e427284010c8a00f4241800f00ba41ac83c85050e76107c47d80e5116a09241278f5106963f52072c5f10be619cc3388f7f087a414202ec483007a050c322840104f217c42f185f3014a043c739909500ba14444ce80e511f6241447e88712632241c444888d10e6114422780f30af60aa40789057087a3e14339805f071609bcaa086990d2e1e4c37c81690f5e15f2078c67100c2124c0788432821f120c01e85051262244420f405d84f2043a007c42905ba13940a182790c2a003c8359095014a1ae435d805d021f39b4752405d84f203d402e40f18d3202243d687af2b4654ba02ec4830a22039401e8645083e241444680f311fa21cc73985e3019a072c0df901f06a23d5c15189150ebe1eb43d7805d26c90396322805b01e21d7c1559000801f186421482dd09ca120c01e81430c8a178c282841f11f62414495888d0fe639c483c887b1d3e0394274800f001a048c0938eb10df6043c079820101e21d7c1558ffa8403249424c40f3890600f40e180f30199043e05f821d041612b407b810f16e103967388483007a1914282841f11fa21cc47d931910e218542f885e30be61f542bc80e5071e414421e8f7f00be0a5c1c5826f2a821a643af86970f261be40b487af01e203cc9b240e59ce2120c2f188a10df615e43ea8483007a1914282841f120225cc482888d11f624ac43886190b3a1d943d687af12c225944a7892301ca1274100854511bd03960fd80e5125e180a100c923040217dc24c487b85ba1fcc83c842909ca050c30c887a914317b46fc48279142209a46fc6190c2a237a497c483007a167c4974e6d832e242a43dc483007a1914282841f120225cc43d492f896e033248ac64505461a6243dc769032e30a23f9c2dd085213942418e9489cb050c81a904d09ca1ec47f947ef8be217cc33986710cdf3dec21e903289cb413413c903d0a0e1cec0a186431cda178c7448f490492139430a876912fe21cc14e869889cb141c2bb873b0c861014498891510f625cc49788b10eca1394274866d0cde19c43f787f302de51d2744c6431d120d2c7e74e898a0e1cec1cd892b12fa1da22bec57d0af64d92712c06f013536b62f885f31f2610f48324abd8be217bc6d644298852138e13c9088885341b416e8429028642842718533208211b43218503083e24044b9873b1d120b74214906d0286428427185332082)) (q (ReplayFast.packedGroup 6 0x17bc0078eb704d63cb4ac28f19080a050c0188ef70c8e09240918f1d09ca3c4432f852312ba21cc29bc647053a1d02293c64702461b1c14e95b68a4709ac7968841105e1acc39986ec89cb17bcac28f190c8e010c230841b09bf241445f849d853a096a1cbc5ef0be602d422f426b806203c61758ef6806303dc0a180f1006209ac1cb8f2d1e663c44322849b1e42048c2f785f327023c6435a846b080e19941a68f031e0e093c3a28129116622c446989030662261c9c183671cfa0ab477d43979e663c44322849b1e42101c332812327c6203c1a682830dde1bc4781870d0d66093c3a294c10d2d0e3e2f885ef0e761cf4162cf211ad23c0a135c14301ee00c4078882f107a1f247988f070f6217b42f785f327023c641358f2d058a07a42ec852b1e2211ac6fe42c59e5a3cc441b882f0bde17cc78688190fee392c72b84411c8509ae7988f070f62190c091804f0bda17bc9f1828304d607a41ae8c1f1e421cec16285d70dde140c386838b8ed236ac34a42c58c86048c3f685d50ece52dc4bf8f911e2109ae41b882f0bda082c10985ef0bba036c40a80b31e1a0fec1d68c5a838707942f685ef0a5e176207bc0f1006207942f685ef0bb214bc07840538e5a1332018c0f1001e3adc0a1810f1dde19040928ee3080e0864417883d1d9600c41ba8ebf049619cc14a83570f923bcc3d88dcd00a614e47698c5d12d222d407b86b51d86306476d405386ae3bcc0928ee300a6070c6c3836706963b1a0e1c50b2af63b4a0b6c197058900c6765810f1dde050c420882f041620f49bc82a70e5a1c5401882ad06ae1f2477987b119d500c638a81251dc608742f8820b0bde04342978dd9063a00c2087c4fd1d1a3b4a07bc24d0c8235f2078c837105e03dc0788c2b01e203dc087835702da42b485087fb071505b60b687f50ff20d44815416da13a1fdc1a89022821f03c407b8841105e1cb40a1883d06ae1f24105882f26f2043c38a90ad201a1ec418f8df0821f05b42f685ef1caa043c72d416da13a428480287150f62397a087c59b1c8103c607b800f028620dc41785f10bde17cc75b81231e5a3c94320810f1e62205c3fa93811e32101435a846f15922b2c71b85771e424e2c781873d12be25d4078410f81ee003c75b8f251e5a17cc2f793811e3211bc41b882f0416084c1a981ef1e1a20741fd87fb1ba20efc64340f7801e082c109810f1d6e013c07b835303de3c3406d80b305aa3bfa07bc00f021e17bc75b95851e3210149f18283009e3c940a181230cc220bc41e8f310c8605b41a28f031e0e1f24127873d0f6203dc1ec86ef09ca1bc207bc7b10c86101409185ed01b64f9c64a80b325f23bfc07b897c82db003c0878f311d6e013c79288370416084c0f78f0d01b602cc77f83ad072e09ac781410f906e20bc1a8849d09be0d5c40d810f06a2050c417883d196e406c83c87f90f923fec3d88e42821f12741a88143106e20bc1058213107a0d2c1d583fb0f92043c76781f11de63b2c3d893c8821f20bc41e87c906a220dc40d84df093a198412c814303861bc431886c7157a043c1c782d51f85043e2f78511021e1ec40b68fef0aee1fe471b410f8bda17bc71a810f02c238b226fc49d06a2050c41b882f042620f481183570696206c85083ab0f9240143d88da70776390a24ec3510cc2050c41b882f093a101426f8ee719163b149f1835706960a0c40d90a11fbe401437786f10c861cf43d884e58e1a1acca60869489bf0d5c1a88837105e206c24e8469028620f42f787c903863b4c7678ef31d96149c3fc87b11dc615dc72b41c38cc21bc436381c3296e399c0b080d8893b32dc1a88143106e20bc2f6883d0bde41b480d8357103641e43e48ffb0ff21ec472e859b1cad0e5e7988143106e20bc1058213107a0d140f78f0d075a3c1c1fd864884d720dc41785ed0416084c2f783b10ff20e5c0f7881b04d5124e28e8d6283870d441098837075a050c417883d1f46410480a8357069641343e4881b1f9e3fcc3fc83970f6236ba007c00f196e070c249800f18320b9477f449b8a46358a249c1c305d2003c2498c1905ca3ce2249c1430386003c24d8493024a306424e84df05ca3eca26fcc190e760d5c1728fc2893b306424e8c1905ca137c7cd87b109c9137e320852f09be1392290d4bd2765137e0928fb3080217b42f7850b134a24044b987650fda1fdc2ed81e71f3d124e24d81430c82306424982e51f6e3e8c20082791f6614144d2890112e6148439d84de8a433064272c3571f85137e3fa87648927050c1ab8492893b0b947d1449398320b947e187b11f35070e00781431e5a070c322849b2091070e0a1800f1e5a0ba47b18e03212230647df81c30bde17cc22b86b30936412401e849311f6107428582dc89270934249449b8a66304a24ac73b0ed1070e2f885f30ce619c40e14493880e22d43a2873b1fce0d3c8564451899a3c72007c2e9001d10962669038839714bc77240318be217bc0e5400f801e00c4212875b0a5e3b52224c8150bb910b626690668853123c7514425801e00c4176838f037e0d5c7a2438f9ece0e2e1a8902e85bb0d5c85642018ce6017c14b826e83972e245c784db1719070e830843d1f1d06fe0f385ed0bde14ec60a416f8f2625820b6d0950f624002093c6c705a104962928c4e81ef1af445a40cd8ce6) (q (ReplayFast.packedGroup 6 0x4f4c4d785288e9b00ec2bc82a32b2222ec4b980350e7a191c2f685f10ed23924337c7ab030e15c2324c68b04f209aa29ec6b30d6a0e5c7bf45298be217cc337443d8d16003c294826b0bda17c42f785f30a06313c2c08649087a14f481985050af6416a29ec68b001e14a41358503189e16042f985f10c9210f429e8dad0a0e142c82d8e912065192634585031daa1a2c1358503189e160400785290bda17bc3248f7b0a0a15ec7c346498a06198c85d40478242047c02385810eae151a2e0c5f10be6170201dc6110c923d3401d90530bda17cc1748e9d0a5119263088648807718447be8841105e082c34584ad0e661c6401d901907f61d347a682ad0a8a0a9c7e2474d8c221fbc01dc61100760d4c7a680cd0d160d54135803f0f5d011e2f885ef023204842808580807700ec3168dad08ba1844023445d8be217bc39d873d0b024e2c2a340478c923d341248f7d00de36b4321803b0c5e18b43158629019a1a2c3a687fb001e09ac2948047157a0e5c2c09051080e22d435e8fa7016600b408c812f08ba151a3fdc6491e9a36b4321813d007e15143d882a104b60d7c45d8c1f12e6209c2c047f387b203623a6c643116e1d3401f825b054215123a6c97d116e190c01d861f0d1609ac14e804704b6010c81985450f62560c3b446499efa00ec30f8495855a012406e403b8d1637d47be806f0ff6151c60f85810a8a00ec7a68031055a01241a68dad0f6212549069032892b1cec0908645008214343b489830136225c9a4403b8ff6151c6fa868b10f63e9c3f99033007614a475a90510e9a09ac1a382db203100ee6fa87f320661fec2a385450542191c60f85810d1600ec12d88bb12e619242fb8dad0a061ec424a47f38a8a0a84323804304b622f448187f3008637d42f685ef0be6531c9c0905108c23a74829487b8ff6151c2a282a10c8e37d47be806f04a61a2c446800f04d614a4023812f016600b420490330086096c45e8903298e3064828846108d2414c82d81e510f522366fa8c1920a21fec2a385450542191c60f8581007e096c45e89030e9a3e94819487b808a02cc9ad474d8ff6151c60f85810a8a37d4345874d0c921cec6d6474d88120a84323803f04b622ec4b988b70492307c2c084071efa094c06688b50d661ad4830865f0c7a1d346d687b1104f143c3b447fb9bea3df40378219107a0c9c3fcc37305011fce174852888bb306482884050166232c12788b506661acc22e47ef85ce40623d7c647053a14dca43825a8a8f17c42f985468ecb048428784e7028e13a43b4876b02d61ebc3e894748d770a8c12d46b98a2e14346d68d630b011a560248e248c3717c42f98e6f087a39a22fcc8831125170680c843d1eed15ee0f285d88a8f3f4c21e8f6e819b19cc33885450bda17c42bd8c1f019a15e42a3813d00664f7c2c081210bf116062f885f31f0a10f482b45478a8e15ec345834f04d5151e345858104d6151c0af8ed48b0320bc41e868b0f9203342bec5ed0be204f49ef8570819b20bc2f685f1107a1a2c0668581019a048e2f685f10ae21dfc2b540cd8af6307c338861120ae1704091857d019a048433985450c1e1a2c0c38147112a225c48089830c3636b4324841d0fdd192629885f68c37183c30b89088bef20bc41e95691c9d15f633886730a06143428787ef2ad236b2066c57d007e03322e0c1970a8d15f633986710d1600c401c80410a521fbc33394228af719cc338866b043220f41b9857d024615ec7be85c1007e00cc06686151d35170633986710af63df410c883d06e619ac2fb80cd0b82185615693d48b8315f42e081230ce219cc2a2857b1fa6047c2f685f10af217e62b5818b0ce219cc30786170a0611140a387ef112e14c44c189091b5915ee335857a8bef19ac2bd86730ce21514150857d0b82048c10c883d06e617b42f88fd3023e17dc2bc8e472b1517de33986711efa19ac82a45c18246086441e83730ce219cc335882f0d16061c9ef86111efa3f4c9ea8283055a0334724850327da1f246b1956920ae14343f7457d843220f41b986730ce21514307866b0d1604f407b80cd0542151c0c381970af200d412d88bd110e15ec7be808900b20afc13f457b8be217cc21a45798be217cc74d843d1d09151e2f685f10a8e14d42b545478d16242a2a2c5f10be63fdc21e8f728a5317c42f98d608a4f4c6444044df85160a8c74240cd8be217cc06640e584d600c400781430bde137c0728f571d76561429e89811ea23d247ad864508d2141420b88fb12560e6c291c34f1e7913f605982ce821f09ac007810f1dcd1396444890e81cb09ac072865d0a7a0b9c169901512263e8a072c4e50f5609ac00781430bde13f4ac2829d0086191c12d88bd1172240c439841b0d3203944c084691915139613585ed0be214d42b444df8a52313a1c7c53d04d700c400781431d6e3bdc1358f2d071e191c26f8f110086139447e88730cba149c1698efe89cb17bcac28f190836107423485031ace3c9226fc531296d0e3e798800f1d6e09ac796814300623bdc32384e51e22010c1c786230a46137c20e45238a06142c9e98f20871f3bdc0218f31071e17bcac28f190c8e17c4291841b083a11a4281850b1e4a3c84653840f27160d82291c5ef2b0a3c6420286470492048c47d88fd116a21cc35e85271dfd13967308f31071e) (ReplayFast.packedGroup 6 0x96c1cbcf511eb60e5c1cd83491e79127614e82a71e81117624e8f62887b0aec322868b0062199402b8041024210744828899028e05240c39383007609fc34580310082191402b841d120a22241a988fd10e603342f685f105060ab434c86970f561c342b6852d0f0a10f437781c92055109e429951e872f3d6c0e48f4485770aec15382df85060a747a0866527050aee32280cd0d160aec018805729390aee01d8645019a1a2c15d82df293a09aa16fc6450db214d416f80371dca3a0216fc645019a107448288fd111221cc34c87ab27ae3b940c38e171d010aee01d868b0a06015c282826b057617b42f7803700863a047ad816d03ca185215dc5050a06191420180cd05760b7c4388397116a09241278522872f141432280cd09ba1d142198061069e3a2c79e8fdf02da1eac7f242df8bda17bc45b825b0af63d6a15dc6450d661ad41cb95af1ea109fe01d8403019a1a2c16f800f006209ac75f8f3504f209243238f85084e11747b982a1069e3dbc3a282bb1ef609fc072825b1f1e22dc29e88b485771a2c16f80311e6a09ac0078ebf04f23e14213845d1ee60a842818841105e17bc75a8e611e6652dcab08f7f1f061cac7c38f8f057615dc3898ce688bb3e4c28585071ef63a447c34427884e1a2c16f80311e6a191c7b982a108ba3dec13f955e88bb1a2c16f80311e6a09ac7b982a10a6a003c75f8841105e3984a5b95611f061cac7c782bb0e26338a213c68b05be09ac0188f350c8e00ec417883d1f261f247b982a10f623f947bd85330bee0aec67242df80ae109c2a28f7b0c8a32c422e8f850af21d147b785471f260b7c02b803b0a8a3dec345827f0c8a107447e8873030e4f5c3d595651ee60a841a68f348af3151c7c982df00ae15147bd868b04fe191420e8905113223ec495845d1f0a109c2f685ef09d232c40a48187037a15e49eb8f870c2b1dec2ed457985be015c2f6859f0b5238a22a3c2df00ae15147bd868b04fe191420e890112e611747c284270e7632c43b481870a8d0b7e02b85451ef61a2c13f8645083a24044b98905113211747c285791f0e14b47c9873b0bda0b7a2e0c6b5154a22d22bcc5451ef611747c285ef0be615e47bf8c19196e4e047b58f8f05ca3afa2bcc5ef0aee11a46fb45458d16398422e8f850a8a14ac7c3803b1f0615e47bf8c191d6a3dac75f8cb705ca3e3a2bcc5ef0be6123c2bb84631c39151602b803b0be615147c18c131efe123c70045458d16398222ec0570d162e947bd864504fe2e947bd85f10bde103c9c58f6f084e17b422e851d1f261cf4658866f281d11765d28f7b0be217b42b48d6327a61eac7c98737281d109e2f885ef0242047c7c28d691edd09fe020804300623cd212cc4330002107202bc50304b2358c2138647007617b42f880570a1a4004150854480af140c213803f0c8e015c2f685f11fe60a8412d85c1117221cc32380cd0d310966213825900ae04f42f885ef04fe4134287903d081e4e2c1af427f884e191c12c824900ae140c09e803b080603342f685f10bde17cc28b8513253e42847c9840f271613ec9e98feb0232008c00f862b0e6e18c422f907908ba0cc41b2827f050615162e08fe488bb233c30e86b5215a329c1b0442780ae1a2c22e84270a8a3d2428b8f668a8b140c09e82190be220f42f785791ef6151481e45798a0604f410c85f1107a17bc28b929f1f261516207938b27a6011c1b9862b0c29109e22e80570a0600ec6b1903d1eae3e1432280410cca1254800813d1d4a4f7c213445d80ae140c01d850d0a12143c7a48f7b209a41041b5845d0c82359c824445d9d2e00cc09e93df1fe6109e9eb82ab03161eac9e2436b8cca125202bc03b00ae199c281862327a6198c2a2865f1ca252c42bc40578a06109c281803b0be217bc02b845d21760dac2bcc5791d4a143c0798eb28af304f485785030af23d5c2878edd1ecd15e632382a30af2385c44188b90d7515e615186470a0603340c3825b117221cc2a3869888bb1174281813d1dba15162a290a10a1e42222a2c5150a12425222ec5030be217bc1b5c36b09f5110e2f6820b042617bc79981eb0bb510f68028ea900bb00ccad340578a064f72023c82f0bda17c441e93df0f9215b201dc43d00ba00ec322852900ae18fc98d803b0c8636b43228648807700ec2bc868b087a017401886b90886186c204874d1b5a1174281868b087a01740188047007615e40198147112e260c3b487b10a891d3630d85310885186e29484430a0600ec2bc868b087a0174018861b0d73062c2a2461b808e32c2221c68b087a017401884432afa1ae42944443887a0174abe8529080200ec2bc899d11fa21cc06685ed0be2110c2b687ab05524eca221c68b087a017401880470885178e2f885ef1ce917063d5856880bb17c42f9805c8a8f1eac9eb443d8a8e10f43458ed48a8f00ec2bc80350c8e1aec28185470b0210f46d6873b080e00ec2bc80350546191c30d80cd0bc61a2c45b88bd117622e44958897120625cc439899d0d2e1a6429487110f5a14cc3b2826a887b00ec2bc82a30d161d34135843d04b220bc10585350a8a4de415f8cc106aa0fbc2e0474d8a8e160409e874d0a06143476e85288e9b00ec2bc82a3008e562c2a246498a6214a22a3c547092636b22a3c5f10bde103c9c585470c921d34281851709f6)))) (q (q (ReplayFast.packedGroup 6 0x1a2c41d882d0f920b64177871507ee2e341538cc919d60df41c487b1195e2ee491b817704fa0dd25c6c2d905de1c5490c827d23f20a445c64b478c422d1c33291dd189f2b2416a84fd23912d1e41683f70d1620ec3e48b4723ba47448fa83ef0f6230ae6288dee968f097c62782d5106a20b440c83f718ba2d1c1538c2b04fa489262ec82d07ee316e18f830b0636326a627c68b107620b43e483f7254e496c3d882a704be313a628c31f06163472627cceb063e332a615c291054e47f260ed13508d644c260ac46d2275304e05980d693f71e4c46a89fa9823007404c4c0f8406083c0864be3a57e4b54236916897bb00dc5ecc05f0402149c0434ba5820e2e3e02280d683d708dc0f54b8d99ba1b846764b8980e210e25a3cced07823322564cac905de0bb48804ac9a1e60bc48ee427d8c42187c13e4abd846e0432552c11f05bd27ee4c487b693f344dc4d7c2f1253109f613e801d059d26964d282ef05aa490a4d2d29905b248ba4cec6450889266e11794e69213190c484498190922d1a4afc59d2a21257625b94de9097212ca8a494b845254c249ec84d29b514ce11485328887167c221493b807e096a499c645283124c61f4899a91bb00e446e492f87ca5652492c23f0335248e0739492922b069ca3448858b4a4eda2ffc5e50bfd1926329888482ff05fc324453d8f4e14f2487c5bb1da1242ea108e6091f30ef4a9c48df847653ca469c2292901233e200899c83eb0f9c0fa48b390b623e22bcc0490af103de09e80f6916303b49b043f990c60fe2446c5ef261d09fe13f8f8a910b010c20d487ba4820bec90748278406083c08947fb85ce0b4c91747ef8032006c9f447af8c8a261a14dc29b05320a9c86246778cee19e442243698f260da23d6c2b50cb60af23b2c1af0b211d3641d88350eb24fa235dc62d0c4a1aa227ac01f02fa13d235cc67f0871199e03a821e8c9309cc1ba461b854a0a6a30ac23701d6087a2fbc67304dd15e615993868a8f17cc076821e8a8b08b40c7453d8a3a544a299c59f284914c64fc89fb0c79148e291848108d64a3a291d28108de49fa283c22b045e2e52282c73305721c0c14044dd8e0e18f224ec2450996044a24ac23528da025406880cf2a41110e0d1844288bb08a40e844438452074a21ec22729050e6e429950c872f11941b5c48f1c410d3e83c8c191f850b7e39e83308577167460842798242047c7ed42498d1609e41a7836b209203941a7827906d6412416f8f490c8e124c81e82bb00ae04841248ed305e640544088397007e4cdc12d43978bda17bc0de81c7208214b42ed424984f20b7c1a78f49007e124c81e836b20920aec06682490f5e40e2124c03f0242191c124803b019a0dfc74b8061072e22044b495b4872f00ec03085ef2b0a40d4201886f01560e3ea768fa286ff17b42f98e9c86d709e416f834f05d63d221a7c531069e04f476e434f8d160e3a16fc68b006204f41a7868b0062015c15d8279092609fc01d903d02420dac74b80331fe6062cad38885112a051a15dc27904fe1a2c15d803100ae0b7c1b582a91d2d0b7e1ab868b006220dc10c882f0bda17c41058213107a5584298834d06a60fec9ef8373075615b43bd844303de0b7c1558e931d522f740e4837f18a10b7e2f685ef1fde40140e48bd919190aee13c82bb05be04f41a7829d1e910b7e345800f05be3b2a1a7c5311db90aee15082ab1e92558474042798d16191413c82bb072e11741cd82a1069e3d1475d800f0072071402b8121282d0d3e322868b0062015c0208121083a23ec48288cb113212741a68fcb069e3b1a1cdc45d072e0aec13c864504fe1a2c1cd80310cca015c02081210a0a10744828899092a3a4c1a78e788737117415d827900761914345843d001e039426e8ebb1dde566c1cd443d8c8a015c0208121083a241444c88bf04b610f226ec68b0a4511761cb82790d1613741a985070736148c1a984dd057609e432280570082048420e8905113222fc12d845c8a4717b42f8826b0a6a3b82283c03b0c8a1a2c01b8505001e039475d95af1ddd141601b803b0c8a015c6c095a6873719143458e791d02003c01c839a89bb0d4c1cb82a1057609e4322868b1d76003c01c805702421074482889908bb05242f685ef037a303c22e449d82421d14658837f0661117675d81c71eb510f675d834f1e890e5e13c839705d23b2a1cdc0572abd0e5e13c8ecb05761914345800f0072015c090841d120a22647a083531fde0d3e0e28148857709e42498ee320021a2c00780390c8a015c20e8905117e22641a782a105750d3e01c825b05773d5c1a9834d203e3f6c0e2936284f300ec24982bb04f2015c020834f0c8a107447e8873019a17b42f982a70d2e24343868391899a41f21a7c2bb0926400213cc6450d1600c413580e504f242447ab900100860a84ad742bb887a0aec01d86450bde0d3c141839100ae0104090841d11f624144958899117e052412d81bd1ec656147568396872319142f685f10d1609ac07285351ec6010c12d8fe5117a1eac443856d030e065c70b8eae869f10f415d803b0c8a20bc2f8820b0bde1a2c1cd826b01ca14d41aa834f1ec640341fd8fe700860a8466187450252096c7f2837d07210e6e21e82bb0c8a17bc02b80410242107447d89051256226445f8149037a1174ac28ead093a) (ReplayFast.packedGroup 6 0x19a429e8f6d89422e2415c4f6b9cc62c6279dc5b3045e3cea7b2c1a11b4d3d760d08169264d2c667ae8b19060e2cc258ccb191eba2d7a7afc2d321a13a7642487631d39268e06583c50282268a7aecb19063a3d4e1848d0c9e3f0b34697d3051be926063c08ca6904b08bc4c08763104a24f25c0cb63095e2d825bdcb69060e2cea5a9cb01060e2c1a58dc5cd28892c6613e8b290d4634bc78f84ad0e5e1b4c3738f5303ea1c144168b8516323d7442483f726f20f1c1108b531e8e2c6c065952c96a72d5c2578b5496332dec5848b33170208bc4298f4716320fdc2db83c7284a2d4c4a788e52a652e165c28b7e9ebb2e1c2578b9696372c742578b1a9e3f34bc594827d105a3d4c78f8b0f16fe3d1c59083f707fa088c1d883c707aa3d7c5ca4f1f84fa07d413e8f471652036413e86a30c42187c416883b04be0adc15f83f726f201bc1e3820505020b341b98f1b06923d7478f4f5f96b6542c5ce40ad815a1eda7acc39f05993d4e35187051eb134be13e8b290e0a1884416830904be3d1c1fb83fd078e0b3469780d91ea6516c7aec705099d34be6978d3509663502697c4b7097a34ba7accef50cba0ff4267872e9eab5234985939907622efca858bd09ea7031c0618c3e93471b842df880383aa268c4014f4b90a6180a3fcc7f919370ec41fb4b2799362c9c18b8305165d2c9e64d8b25060e2c9a64dc319063a0c2464d4b299e962ca27a7c33526852ca6598830516513d2e184831919393d1e1e9948c9e8b491417d92109e7f088c42485b71e7752d46254f33a6ee3b92797c1710a913cae0b4889d131a06441548c5c81030204a7f4bd997b2338a794d1cb05ae440a793d37728491396030956b09ca021a13ec27d1c5a20b41fb8f2387aa1bba78fcf1f05d20b5c8e14f1fa2ba1ec48b04f1b9e3643c4169910a9e370ba416b91b89e2f2e4c1848d529e272c7c1848c469e1f0b5c87a4f0d86160c8459f4f0b86160c845954f0586160c845984d8f86420c2c59d49ab82d22144a7f950f0e32227c4c88c5c89ff0e241bd8d8e8267189c31286231086210441d855902664c1c4d584fe9e074d4c0c84f018b6e0f0c6614eff896a08bc4bc4efd86fa317277ac83b105a1f22778c33516053bae2da8ee49dd305a41b44ee584520ee4a184c21984e2eb4a8f8c209dbb08bc46d4ed590ae17ea768c5d31ced3b16762830b063e2f02762cbf7060e2f3220fc043083d3b0e0308ebd995e0c9213eceab04f93ac63c983830f753aae4168ea3aa0238b24bcc85712f2180a74ec5b910053a563c386689d2353240c74e8da68e23c2744d26f225a4484235912489d713ac2b94e7583224cc43db4dab81f6064213ec27d1cea36aa737c18306e936ae6d593050e1e18847374e838086096a73ac70f105a39ce9c280d89ce308c4301888f911e03f24c2c675130939be1e382cc9cdb068ca6694e29cd350a42214e63905a54020ebd2a30c0a4a620eac1d503ee075a133c835105a099a730c1fd03a136ae17382eb05d244ea425c5b711a64ea44254ccb91ae0da23fcc5b711a64ddc0eb427d8c4220b413e87f91b5638b4a80936904be332c6fa8c11078e0b42665c82d1995397e5fe8db1071237f272ec5410ae1396e2b985710a32156272ac2d9237139460d893069b571fe44168dab18b5393e0b48dda9c8b0a9c14691b49ab321546ed47f984fa188430f882d107639147169379040a393c3d68e1b0cb637d416682cf073e00743fc4b999ab20c245cc4e4f9c5a20b4a808dcc9c97391c89682d72449392689782f124f5391e17882d9221539164168e2d19974de4a808cca9c37097c15f4e09a60249cc38a92709b8b0c7c6e24df59bea386a6edc22d27e5108e29584228e1f376c3874d8181623602036c06d0ab137367048dcc9c7747b417890fa9c5b38b471ac31f0616343268dc6dd0dbe37fa66acd1b19aa0c146944d1b86160c6c64e4c5b98b6346a716cd291b7b0c1c6de4e2583720eba710ce190dc237ea68dcd1b19a9022e9c4808a9c37472416b91009c130c6c1908b2891830f4c06c42018ce6080446086969c030b6485e4df585e20b648774defa3da0b648e14ddb86420c7c5af4ca7906a20b46534dd9961a0c245e6443b80f2155421d4b7796ee0c246944dcd99aa0c645bb4b6b830215c2387c70f16d60c1c59e4d1b862e0c1468d4bd980662f626d7c4cd022936ae9bc9501047e02726d3c79302d24d926c4c853045e180a6c3c4af19c936060ed80d29ac3360438b8d609b0347cc38c91ec8943128403d84389afb02c40ed80da9ac31c548f54c11802a3042675c5710ae6146c0544ce7905a20ec3be86a50f9133961168cc091a342044684ce3a83a180a66ec2331981332e11c80d8999308540864cc3a2e64dbc4594cc190b650dc4594cafa786021a653c5cf102d32560308bb89917088ca2b4c89826614025c6c5a70ccb1104968427d8c4209f433282ef05b22e3416c82ef05e2188432d913909fa48ca385c5470e153216296857298bb1e4c3dd4bb9806e2ee2628c1b90b29313e03893c09773021c9c48986968f06b41d5466584fa19945a38621189d2d1e32d862105da0b548b384fd249525e64aa871b92f21c6a332d2a50cb6477213ec621168e0bbc16c827d0cca2e3213ecb4705b20bbc3108835105a206413e8b8d959213f48dd427d84be)) (q (ReplayFast.packedGroup 6 0x212411188d510fa2584a8e8369033e06227d2c1690f2602b22c2c441034e1f649b6858509b20c9c3a64fa18b924dca7ccc4af12453e560d683cd1f11332e7c483a9036a0b3a445cccb11153e4610a81149e5716dc79589532849379610a8112966308bc7a58de516611ef62ea87bc9f1f05a43c983929663214c5984f8d8f2a4fa27c5c82d078e3e2410183fa9f131c0441a83ab075a095c19e82cf004e4fa27c1c28105693e060bc8568918f210c420810d01a2076c06788c68ee720d441685d50ee6205a7bfc6c10dd53df60d683cd066a0eaa653c785194d3dee129825706e13de636484fc9cc339840c74c17906a20b460b4f77aaa61f4c1de8f7393321ffa7b5c94112cd3d4e0ce8594935754ec10f4709845e21443018953131a1c346e683830f2626ac03f88db04c652e43dd44dd8e1213722bfc57f093139a619e83aa9c3721243b187b6982b4a4c60a92849bdf006c01380da848f091c95a476589e21d920b8c98d02e21d6ca864bd9906a20ec27687770eb11526416883b0a912ef65ec8c5c8eaf095c20787570c792cc676e94ff2976317248fc3d507ed208e0ee80da8f2b0ce41b945498ee21f220b8c79502e220d441d893911ae15223dec77310350d061a083aa8f7308bc0a0941d1bc11e0627685728a931524a6884d9064e1d6230dc7bd10461ee214dc58d036e116a13ec61b053504ce13e81330f022cc42568bbd0d461cbc48f8dc699d733ac68f4dc799ce0c1c3c34ce79a1a0c245af4b318f0204cc13e862116621c74351865b0e422c9c11e8dee96632cc467383070f021e1a673c13304fa1884673823d1b8e1c7432d87211bdf5264282c5051bdd371e6738b31977a2cc40994ce799ce1e045af4ce78f023d4a672cb7b061234623bcc84d0ef13016065843c977b1e043e74b31812a386a4c0c3b70fa61d8c3ff491f8d46025433082be8f0f343418e8b308f0304cc41693688ef316cc2fd413384fa1c1441a882d0ef204cc6e38ce713021e0440c88170762165c2e485d51ed61e1c5de8c05060e2fc45f78ba317e6248c114891e980b2f045e28b9f1792216c11980cb1cd1110e114844296330b0ca6541338ef204cc13e86e718091de658c827d0e0a20d44168f6b1b8e1b9c7b986a30e5e12b42658779060e339c3c08819102e0ec42cb85c90baa33946e58dd31bc631a44918223123f032c0d194af123d33962cb822f0bfa17244a7891d1b6236cc4918db88ef309f458c8dc70dce3dcc351872f099612b47b58705106a20b467387811032205c1d885970b9217547bb822d0ef2350469a8d4f188a032c0d181d3114624fc48a83cf1a0d1de642d8ce50ef234e46248d510196547a7bbcd0f1a32345c61d822f0887110c2fe4ce784fa2c646e386e71ee61a8c39784cb19cd110e4a880cb114a110a3bcc82d10761de2673cce70ae51de63bc87c89eeb02dc1674f739ed61f3a703cf4b29ba248a6e3c1331ed636de69683071b812ff66ff84af1c0d146e48a949b124514161758bfc84d32294772413384d20c1c0998f6b17d909a65e1813384fa3dac09986a30f9d04ce7b5851b02660c1c13e8b1904d23dacaa587050dea14142ad85c30ba236dc6df450584fa1c1458c826909961cbc3308f6b0f9e09142824dc390920f946e18c611b923dcc6e34db790920f9462f8db91b6e36cc7b9c2230bce1f440d1816b0f220e4a746c7631b6904ce7b5851b04fa2c6413484cb0e5e19843698f6b2a960914382861f105a1f3c0998d258b2e170c6868d2b045a0f044278b8d11e225dca718d248a0b187c41681338ade04cc282808d1a070a0415b4ceb9a3a1d8c6894cc190920f041168e8d171932d63708d2097fb490c16991ec977b2ef41838bf1095e2fba5decbc7095e2f12134c2691ed619a41348bc291932ff42578bfe84d33dac134851b99ce1f3a282c1110a0a146c009801d046e036a134cf6b04d20c5e69383071b750c0e181830519690c0e68c8317194109a67b5827d0e0a2ef41838cc1058e09a46df42c7895e36ca134c27d0e0a3dac13487cf177a0c1c6608db30e0a1a8c39786610da6213411785b3284a253c48e892301ce25444bb88c9060e20d437a82b704c60c0c16a82c31d3a0b1a660cd03177b348469585b3045e2134a12895b11ee34345c6c3c10712265229ed4b51001146e08a80eb0a0909a61348f6b0a361e1c673853c8f0f2f2c1838bf48a7b146c7b5853d0cd30c1c5f6453d8a363dac134827d0e421c7c25687050c3e2f045e783c10466330412f837d1eda2ef42b8857319d614f228dc26919ce146a163cdb31b7236446da9491037210fc16385948a373dcc7b5826904fa1c8438f87050c42187c41a883b1eea0c1c6e58dd30dc2097c7b685710ae61e1c334851b0a561564106859108ae2e346f14f759a4e3dce13e84ad109a08bc7b985b30c02254448c86e104d21c8438f825f0ae61e1c33484110a56122c17491f099cb0e246724f739ed63dc66908d03860e36c2663c441247d09a61348cc7060a2f0a663c269176d32d61838cc6993b14642ca426984d21f3e3e78317060a34323e7cc9d060e32ea134cb1904fa12b49c983b104d20c146938d21045e512c3e983c71a0509a61d88cd3199a08bca2587d3078e32d20c4c7cf04d20622099c6270c4a20ec0bf8183057e4d0c35c813301220cdca9d453d8c3e) (q (ReplayFast.packedGroup 6 0x4d62279c309060e2d7a250cd1f19d6344c0a085bd1005073609988350dea1c2438787050fde27244df831d1a2228ec51e93e9039a339442984a112ba25444528fa91a02343c21f80c70882345c58d8eeb1875073651d8a3d27d21c1468880e3045620d441687751a1e12cc06381cd1da230ea0e6ca3b147a4fa47d48d0107c21dd468787051a2217ac41a86f5037a0ee40d080d9139e344c0a081cd1146239448e893f10fa161424c816b1a2e10fc68a85c509e616324e7cd0f105a173c653871f0c1a456c10185a926e6345a4dfc9c90e121fbc387870502662cd44e08b2f137e4fa41c489cf16f63ea459683b31b0e2cca4e7c38910aa08b44df89c127d21c1459a8835105a1dd47d48b2d16660ecc1f988f511de23b447285851672171440d881707b21c7c589860d04064dcc7ed8b3693931c243f7870f026620d44168309060e27344e793e913922da43ba8fa916a21c6c16189dd1da22c524eec133139a273c9f48b61105a06f41dc80d9019644344ee8b650b9e329c88b871f0b5218345b3820326e5277606581410b76439c88b8351102a34ba4e4c133060e0c244e6870f139e4fa43828b631076210c42087dd105a1dd47d48b510e360b0c4e48b1507b2305c905871f16c22e045b38457088248f24e4c22f0e0a2d845c085b501963ccc7a548e78e3e54da3f7c7ef167e0c7468e47ef86120c1c5b6474387fa1c24134c269105a1d0c3f7950111cd27163708cc691cf1c1418483e5026620b437a883b172e277c4ee8b8310924fa42f593851f162c749bc8b57040a54cc3e9879511ce2d243c989668fdf1d0c26e882d2a023c5a3a1c269061220b43a19501105a4e1458b474384d21374416950110a608bc1848133105a35347c5874307064de410287ef169e2d0c2db934d2a651fbe41d879506e63dec9f4832713ca272c47c85b726991d0e0998f8b0e0a214c18483e5105a1bd462587ef0e862e2c4f189e5170e2d745a793e901ce06840b4937919de4c9c1018fc517211d0e429822f0bca0f942db942512a6253c46b898d11ca54cc4e289c916862d543c98ee901ce25843db87430ec206226a6c309105a2e6c2db942507ee253c1e388e52a662d62677c59f03464c9a64dc5b710a6109c17894e2992f103ca9e8af284d320b448f8268948716d4a15429b9a620a6c64b8a4296632cc48b54c97881e10342c68a5085371c1438088351a664dcc278829a986f116c2c64b3185b245ba521ca4327d109a6416950104d12c969f4874d17b21364278952f2a2e3532134c4dd026620b441d826907064de41028239164a30dc7898a07140a3e32592c82d07ee0ec49bc8205040608840998b25166233e45958cff10a6030c7c5894b034233ba598c7010762210c41a8841105a20ec7bd837306ea1a043ab879527d210344e08595018629442138a54964b0ec46a98d5b167a214c06183c712960684684426989ba20b41348b2519362cc47a38c4496631c147a38b13186e363c5988c40964b09a4099882d0dea088c6d587051f162c9459d8d571a8233e468388490fa617ac07183e31ec92c9611185e510a62c941fb83b1192e2d045958b2d0b6e1f4c1f18793273e509264bc8530446030c64b81a1129633fc5988d44929716dc793894a992f33bc6828b31896e2cc2592c8530446325c5928b411e562caa64bc319194a327c64b8c990b6e038c1f18f5c9b57088c6a98d5b1b9a2cf467d88530b6e05a4a128953166222746d54269905a09a464d87ef9e8e1fba134c1bd04d21fbe099882d10763e2c38d937907ee3dec10283730f2a0d143f793e9004e034c78d4269844620b46a98d5b167a214c2db80c3284a0fdc1e3895104d234226c7cb13063230ca64dd385188d312e429860a8f730b6488c44dd9c6a20b4a8084dc8e371b2416644dd8e1a1c3c78684dd07fa363a26ec70d0e1e1374384c82d123d182e11785b11f7605046f087b905da25440fe88a5039d13761178321061626fc4e0870d0e1e04cc41a882d16821b746258b370c1613743848b131666502c3b284bb0762257c59c47098dba2144386870f06420c2c41683c50b6e50944a883f712ee0f1c4008b2c8c170c2c1908b410e1a1c3c41686f5166a182c25a871b26f208e4589460b86160c845a086dd02661c347bf870f1b9a20b437a883b166a12d477f87090d163c2c9bc83f71c1208143058fbf06e5312e42885af0ec650944a889771936312a7edc3bf028216ec0cf4fd99b6a050462f4b0b87fa2c2a7e6c2eb05d243b27e4c76313452ffe25a8bfe8f031e042ac4bbd977a0bbc16a9224977b486416c925a91b708bc7a58953131a214c0b488db177a53fa7e2c59726e53f0e981911a9f83546ca8c4b4785d60b4c8c1484b879a2d1a38dc6dd10ae0f14469884b12aa1ec438d4fbf868a0afa7ddc7b903fa3eea5a3c33d168d1d962e587649ae320d441d8d711ae6357c278833d0eb13eee0a093f49f730e0c59849ed93da0e0c52f4fb5907605fc9a181830d721d5c2ac4fb182ee51740cd834b057d3eb60a7819a932b094c12882b4894308c425b86028583089c1e189950582386a1bbc83b030602a425083769f530f3c6654f6b8bd624543ec8f6a833f088c0cf83f29f4f1e540c1856e99971c0441a833d199539860a0822d078616f44ca819f91e623d444e88a91cc106263c9816907ca) (ReplayFast.packedGroup 6 0x4fa40a08fa71af60e0c0b48c8b0196374214dc13301fa0c1c2c280c302e2552c2cb82450e02132ca4c8223037a20d442482690bbe15d40c4861b27d20bfc6c9829b1b290bfe19e8e2484d354cc0d0850711d20bc49fb4171844606f4380870501fa0c1c099883504d21bc42b981711bda2a6454d8dcb109216fc9f480cb0dc251446cc82ff09e206e42ca8735258e0eb41d783451a5d0bfe6e58dd30bba378c22b866482e315cc09980fd060e09a42c282230e0a05c45518aa11bae37449f484af019616d42218f4b1bd2254427888a50eee1d34772833d1b3905c64298573026603f418382690b0a088c37985b7284a254c4a8893912ee326c30188350312186c9f4822310a616dca1289531272253c2f285030eee05c417f4603906a180c30dc40f081a2a5c6288a748c070e0c41a81890a064fa43bb82ff8c0635c40c183390e9a1364278952f1bbd062612a8257152a389453941718e6e263446b86f50f263174774951d02e21edc321824f064e0bfc0c48bd91525180e281883b0eee1e546b845858e021c0c1d883b9078a2a8c5508d9d199618f2250c3890b6a330a07ec4dd01fa34a214dc8491f91073e2e8954a81fb030c7318705018604cc07e81cf14b629646a18d1d27d234e42508d552a961d0c30585970b8a352c6248d5102820efc06581d5114624fc48a829a894334e430d8c490b0a0ecc2504585845a1c146a184af10b6180c4a7893f11ca296c52c93e9105a3e541ec87751a16482c2c28d508c371c146a184af10b608b452d8a5927d216d4065860112a2229421e829b9f52342a0e7c0fd018604cc0e7829b0e121ef41d9861b0c163e54683461b8ee6186a3dec7bd071208b442a813307e623d447788ed11ca1fe43058a5314aa4fa431c86370e0a35044168fa91a0e0f643ba920b0b0a353a3fcc7bd0e0a04cc6208c450c36552c2cb85c5188624543b947bd987e182c69a47098536073c38081330e1234843fc83b107661ef430d8803046e175472c84fd27751ef641a882d0f7a1dca3fcc3890e0a20d46618d870b36291c6208a491a7e1d949f447098536073c38281331a421c2416a83b30ff2186c7ca8803947228dc9f447f987121dcc3828f950eea1c6c6828c17095e1c7c90f47739f5230e2384c3891986361c2d68d3c8537073c61d829b1a32182e2e9954a853704cc51e8a3b27d2343c3828d110e0220d414d8d130baa1d943b9845711ce345a14dc22f0e0a34442578f4b129e24fc09985ad147a28ec9f487051a2220b47ca83d90eea340490589151a2d073e0998223039e21541c483bf07e623d4454829b0c161d0c5298a550e124fa23a1c5cf2a951c263808705106a34d40658709087a3ea468347099a6a165c2d48d4f09e24cb461b460b90aa0e2411183bf07e623d4454860b2a96165c2e2819f028234c46a380cb2865182e1c488551a6a3f6c6a4429b90aa0e2411183bf07e623d44ab8133106a182c66185330b2e16d414d41cf84461c140998a3b147a344468793e901961c2468c954b0b2e173c2e28d131a2e05040d181cf114624fc48a8fa91a011c260658a3d14764fa43828d11044612bc2da8f4b12a222947d48ee51a01186e5028a0727d103f607e8d2a89433e54685448b840a379207ecd2d0e0204cc37880fd0e0a030c416884909161284116838907822e3447988f1131a25dc30d87092a96174469286e1187d1c2641a8d35188a294c52a86e127d21d946a785a729c5186e1e08849018604cc41d870909961cbc345861b1dfa1d8c67a8a4d14963e9c9f447099a6a35243708e9c8943344468c8d0f18760914265954b0dc2237ca4c84571a2e110491f82d505ae4a4c0f49154891703f4099848b09420e241e08cc30b663482250c22f0e0a04cc41a8a3b147a34446878c3b27d212bc2d986e10eca3d2c68b89510882257c48c82ed0911122e24583890782209466185b31a61122e41a8a3b147a33ac6898c3b27d2122c4258d0089171f4c1dd893c81fb030c07e84a11a5a552c2458cb51a49122e69188490ec6122c4d18d0e8943088c0998d1914a6355c52a8855171a4fa447988f5127223b42458d491a6a1b8406585bf28a23304683875b067a2c92245c3891cc103f638280fd1a76351468f8389077e361a07ec85304461c140998835078a16dca12895112b624644bb88f719362e3468b8a3b147a344468793e9095e1b8406584890942252c21f84f11ea5030e41680fd039a247c06180fd06120c2c58681cd16223d1c57f8b0b01fa030c1848b0f06162c3409981cd09162c22379c5b72a66141c47482f111523b92245c5b710921b842838f8b1609030e07e81cd01860ff45e540c3960207340998321179a1c241188705178e12dc4168bd101862e7c7aa8bc481871c145e384b7018616dc4698951114a3b947c58bbe839b2d4c184831d178103f66e383fd026607346e3874301fa0c2426e8b9909162e72283c3c52a664c24400448b972a21342838705105a2dfc5c285b30dc218044a8897709162c84985948d16b60ec4400448b96fe1b845ca85b3109a141c06594511f162d6a07ec4dd039a371c3a18b99167e0ff46aa8d5d109a1c146a184b70266296452d93e90e6e08aca6a882d1a7216cc063860112aa1bcc07e848b1e8e3122245c5b30dc2031c426822b0c02254448c848b006e0f143fc8f3b0282)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56406d4171818605c40bac82d26d21e1c416936909e505c6061813302e1024e11a815927b607bc049808f035206ac016825104ae0d620b8c7010e061c1441d823d012a05c4a2e8fb102fe05dc3ab93c1033615640af856882e3025411e87030e0a20ec0b88721057e0af412e8281003a05d40cd830501d65182182c8431082040410f82ff83b2036a0b8c095047a504410a80eb03360a040ae815f029e0af415a93c104a215a42ac840f2a75030e19e80c301fb19a45e140c382e203f426e882d018654046de42b9840652ca134c20d06e5063638086f082e305c407e8307018620b4a808dbe82e320d44168171031a09a42ea87851ced09a60618171031a182c2b9418d81fa0c1c13480c302e206343a182b9095a20b438f88350f0a205c2cb85c910320ec462f8dbb1b62110c6dc42b984d21f3c0618171031a1d0c13480fd057215c438280c30e860c1c0998785058e0bfc12e82510e06210c41a8841105a20ec1828def01b64fa400e8bd906720d141408819267a0d82163cdbb058e36c2182c13301860974128830715160d8a15cc133018605c40c6874304d21c1407e8307108620d4420882d107615c43c282ff060a02fc6f783770d164cf440b88190a0a165c2e4851907620f3c15c8a890e9a088c9f48327067213d41c1816906d2236446a88a91312074c62e81a310a6378a27acd5f1aea2c646b94377857e1c0c4218841020a03fc046804501b602c410f81831a050c163828307018604cc413811101220ddc18284f106c6103454d8a8d151e163ca9b8a9689e30c1c54443778e0a2a2427883638e061c140888b8910764fa427a87812a760814089418d84d21f3c061818d099615ca17fc701059a0b3c1e780b91f1106360c685728537013406d802302c506360b88269031a0974061957d04a21c04122949901fa0c1c0998843108220ec2b7829b1bde036c9f48023016202bc3ba8fa7043e04549ff85510af2058c17f436190f63d143d8925705aa487a17fcdb51fb245c417d9181230a1ec48bb429b848a1c0c382883b093a209c088821501d22e2414d418d818603f41838133031a1c1441d856f15120bfc6f7804d27d213d40b142ff848a1274413811101d202441bb802b02c50636061954b0e020914a4c85970e061c1407e8307026620d4416883b0ade0bfc05f8def1512317c7ec93e904461dd47d3836110320ec40ea88a7113a063408a80eb1f050636421884100fe03fc022818d1afa51321b0d54b102a0d8a182c303102a1412181c7fb23b20b548e142ffaa9612740888d2f042a2e2440a880f0ab21d5c1b042b998c2318c2578c6885371564207837684d3030ca7c81718e0a03f418380c3026620d40b88269067a0a6c5518aa11bae31b49f481cf0eca37b46f48dd1045e2ff4703429b867a09a40b880fd060e0c14061813318be073c7ca829b05fe12b42e182b9060632cc2838cbc8573030c0b081cf046e04cc2c281f303de041ca11820d057209449f487770a7e180e276857085731c843818705026620ec7b682b90ae2094c3c093e88b0b1c8438f80c302663e5438d81cf0b0a09441a293e917b215c22c2c0c3046e34bc08381010ae20ae412988c685ff0a6c09980c301fa0c14183817104d20cf462f8f950e3605840e787010e0a0bfc378858527060c0c65f8cbd095e14122c2c7010266030c07e830702e209a419e8c5f02c20a6c17f86f10e5e033c7ca8237107616140f78a89041a083c0d481150af20ac4983835906ea18dc1a145858186058417f8133019e03447ca871b039e08dc0ed860304a20d4c2c2840f06ee15c2301c705018604cc2828a890ae20ddc278ca9b058e2a321bbc7051086210441d93e9030213d44d542ff846e209c0f6429b826603f4182830702e209a419e8c5f1f2a1c6c38087050b961bc422b829b19660b0c17f429b81fa0c1c19e80c304d204cc0b88c5f039e3e5414d84ad0b861c04378871b046e210c42083772606446c08380d102020774067821f09e209445b545c3953629d45468507845e0eeca8544f18e420afa1bbc0c305361c04134813301fa0c1c0b8833d18be1bc47ca871b039e07a46978251068a392c1c187030a3215c4283837714bd0a6e380813304d2030c07e8305060e05c419e8c5f0de23e5438d81cf0e0a1cbc14d89a509e204cc06180fd060e05c4134833d18be3e5438d87010de21cbc14d8161039e08dc382883b0c060acc2e146038a5a0d8a2e1c115042a03ac35c8e5a8b0b078ca11853e8a0f14b428c874c89e30c0c65f84af19790cf673180c284d3030c416950101fa0c1c6e0817101fa0c1c18280c3026609a42b9429b83d24c1408885791be909a6aa58597048a1c0426594990e0a0f9441682691f2a237c37884571b220b0c17f83bb05350bfe65f8cc5138a32f214dc7010de21cbc345856f1d1a1f4c42487010e061c143ff899f1332263447287b5073a069c7da8d7284d3212438288350dea20ec6328c63141a283c3b185eb27d23e9c62683830f261edc4c489612aa61f4462a82ff18cd06262478db282e303f4061882d02e2552c2cb829b0b8614b42ad85192a020c1c09985851b8204cc11181bd0e0a0c1c37a88491b8609a406586e11cda20d40c4861b1b2e1d3419e93e88537030c4169501018605c4aa5859701fa0c1c099883b0b0a0a6c5518aa11bba) (ReplayFast.packedGroup 6 0x192201fc03f05d23b9a01fd0a1170a2dc45bf8b7b016623445c58fdf007e232c1998395170d00fe01f8651116e096c14e82eb02862fac84e4b8b81662e2a468c0b316fe41044688fdf17170e7c5c3c127170123465c290a116e22dec5c08517007e1944093839511a20cca5c2cb7f1e4a0ba477380b3170701347504b8185d642725bfc2e720452dc6090811f16e12dee39e873b16e33f7c60f908896db1cec2744b6b90d61cb25b4c5b7045253625b3c5a313512d962d294c4928308149bc4937928224da5b1c5bf0dc251425afd3e90e6510d61149434836f19ec21a41b3836e06ca5a2c04516892d761a683aa96b72d6c1c4837d17b52d6e5f983831ae52d5e1be899f131a386a160c37d05812d5632e86f096a719ec9f246398c4e18e43c441b3836600b25a7c4a3094a20ec5a6c2150ab12d263ef85948fcf128c2528835298506e60dc94648fc71f8c3f3863c895303b42544029803200a40b146798cf21e7c31e45cd8b9a1bc25a2c0b5005924ee05780b5094d24a6043888912510a86150893a9117218c1fb427b8ce6017c47d827b2632539208dc11d0236047c4454b4390f62dd46fc84b71be52cfe1f5879d10892c9603d8b2496731e6c3e44b3782664c3259acf2905d20b4c88e4b2fa5ce0a02592c68708712c7631486210d592c6e48a94552a991d4e8d691a108d2469a3a7c7530e9e211258cc79f108a1d4c2ac4b178a22145c8b6465f8cbe4c5a588c86b1ce51d26984839c8e8f1d243a38844961f195435447978f321e5c31e4b0d90ce4e123b7c86528061e5c3b787c896170f5c9c944f789ee2232584c1ed017e0212583c683108919de33b86a8850b0a1414c91fa960b168c26d92dc95ff0c2c5204aa38c3e566254fc5a30ec646ba54ec6c30dd52a6e414872c8e2b20d4414873084931a843518260829709240a141458d4e21943994005829600140a2464180c21c5432082a91d7907e62cc81f88a4b079429247b58fc21ed248fc863123d292e1c18ee890971bfca3345438fca212a1c3c7a71cdd0e062f5854280db01c4036437994960de41c08dce86f30de41c38d8487030e046b6470b9086209c3854a5b94b62a6c1c083871ad52a6e6bf83791b7d2a668a78a93952611dc23f846522812a5e122860c952b041c3974a939526119c23c92b0952745242309154951f012406e4a8d8cbe556a53ac5a90b6a3932025c6530086012a3b6c64f0082145ca06876c81bb198406e4a6f8e3e044252fcc7118ee12c46374a5b9976335c1be8ca88c37044460785c30c35296619a93ee94a701844c3419f8282067a525ccdf197a0df465547778eee300a1f8c0ab07e1291e8e9846d23ad290e2889358947b0f549cb4a3ba6224fc251bc64f282528ce090864f0a1632c2518d189231e142c8c54a2b824214346584a298a164d62513ca3314520df45154a0f806e4d62502c29717b91d363a685170a1a49da3a6d2690a1e498239cc069049602ac9bd4525809a14943a64017802e1ce24d1c73b0ed52446488844e8eeb0c1c64f4323a9f2268c3e7430f999e12bc669430d8eea0c3454e830f14790c36191830d14ad1dd65188a27062628aa03ac585057204542a3807482f315cc2b481790ab1099e41a882d1032099c3ba93e8934f269c6fc4a018c9632524c3c03526be096a045c987006e022a4f6c73b13d3010428b935893473aac06186a71345277671d82eb22be0ba471d49c58e260e5a4aac9c518be0ee46c8450792aa141a4e7c22928e127262cf8e26938b0efc1d98c56937f094412e802c92733e040cd47b5879e0eb2332c7b51271141e33285068f6b0e243da49ab8032009406d49a7a5da384a3c0c7870f0111760d1859f08b91e1e3c3838913d926960d181a11ac9268e416883b12bb1dec3e447959ef6060c737879518352556332822d044e2eaa277c57309de15c249ec5a711e524e6629837b175d1e063c08a0091df08c447749198ec616bca6c4917a76204dc4d3848709064ac2479c84f076e2454a1e880091df031452148e980d209c2473c52f0ae5237e2d08f6a91b34adc30292bc91a74b6430292e08e6b20d441685cf0e6923261188f4a918f167463348a792ee1ff2047c2bf056e023c140488f911e180243dcb7516e120960ac93d084d30cd413483aa9047011404c48039006564c1c483831689200e5b68b0f06f62d32188ca4106222a2a3fdc8a903a90b863fd82e1160e0c4c58047fb97ee2c341888bcc8ff30f0c25044f5956213d455447bd919230023dacba306fa2e823c3c9ed06fa27a23c0ca9f06f629ba3bbcbff180114f62db853c8ee719743744765836a394209ac257026a4c1a3abc85507e51d3609881628e6b1e1440d472181da1292384c46117711b26075807c8d732f7c1be8bf689ff13fc48b46698e2e0e5a332c233045208bc5d1417f82fe549230dc5470999170e1028cc88b0b08147c8450797ea088c63444f5895e2a9a279c5bf0b5638c226ec64b17710c164218835108220b418243618bba14fa0b8c0b1015e087a03ac0750871030e0b880c306c220b49b48b2686ef02c441143699ebe431a1b1c6c9059d0d860b8882d2a021f3a19ec0b9043d0c16340828082eb4c447d6802c82e3030c0b8882d26d238b20b8c0c302e205d20d5c7911eed05c60b884cb0186090404a811501d20854088819b02ba)) (q (ReplayFast.packedGroup 6 0xc1c52645ffa91a2b7c2ff860b93ae0c5452645ff8bfe2b740f881af15b606b431280270c664e4c56f8abf0dda0b4436f859b25460b5492345ff988a552c56f831f0c1507c62ff8add03e2182e9cd8a9083e32afc2c78adb03e22b8c2d38c4283e3312c4fb85ff15ba08ec0f7813d03e22164459860b103d22ce116840b081e30da305c6250c661bb4013801b0c1521662ff8add03e2009c00d885915be182e30580d68bff312c4fb85ff116629f47788b0314ce4e645488c4115c2216c4fd4ae18fc218943198c2d103d27ee3ad877b15c227ec62948b38bfe22cc9cc8a909167163c56d88b318af166c55f48b390b6163c56d87d9034e0f8462589f70bfe08bc62885e7284a253c49f887d289e22cc19189d718ab03845264c518816103c0b4816b15b122ce205840d01be12ac5668441157d17fe2c78adb15c616742ff8ae1161a310c54845ff98a229f42c78adb15c6167462589f7045e17fc4ad88f718aa2a441db8389116531564a8897718a229f42c78adb15c60eeca778f4715bd31462c78adb15c6167462589f7045e31445488b0d15c217fc4a988d718a64bc4a054c53864e0cd45258a6698a3163c56d8ae30b3a310a625c23502b207ba622c0270036035a621cae30c4a18cc55f86f107821b849514c4183e218cc1bd8a67066a13f41d341f183e208e4548823718730c744eb4c378eb61dec57083891f4a0e6456cca6701522b62616c81b10be1bb234fc61f0c561a7c27148858fa222144248763127e3dca0d4c1a902a207ba60dc23907a607ba405c3b71231201e40588071089305e9cd84d6981b02746e69551164d301e264872e98071bb448b4c019012030221ac1a10b6a0ee40658434850b2a3c1424bff876e20025dcc0ed0992044a3cdc5b704524eaa341c6830f364f92142c2851c8a2ee25fbc6c10d8621125f9c1690706543a591c3bf16452fae415937897bf528c11b821f0226033c9894bdd90520eb25edc479007a106a5ecd4970e652f1e4328b5e97831cf41994bb9850a46c414891ce853b1cbc06186f110be1cca142c29d05090c6e18d804a97570a6436cc6530db12e860b58f030a952e5e04c8049056d2e4607687050992129a050c73d01412e2ea0a8004970f0ec41738ac88a4314843d74b85847e54aa32cc10b03323042210c6590841074e0d083bd03a5248643394088b0717c4a4a44998ea20d0a0fdc4410fb2069c48a8583128a07ec490849897030f645bfc23703dd149e27f8c2c851f01841478675010e149ca7248ad87c605a44564b7d981a301a300c20d0755160e30094ab0b052dee14982970f752dce43583f694631f9473448ef897a23ba4f9c86304860f2c1fd433d859602dc19e474d8e9a28c24f8c9f313e200b25b8c4090cd209c2489d1670f6245a2313c6350c4e1bc2317c62f0c4e1aa2488c3c1076636a2461c64b0c8a193c97146698c66189437445f98c52188435445c1866e0dba271d3e90e5911fe262947c84e32a643028916814319cc1b382950d3225a498c88cb04e20034198403f807e02842568841105e082c39993791c5900fe01f80a1095a08742f6820b0be6044c5a1403f88fe410427180a1007e3d6c2bc8ea9118600dc07d85c1213a4f8c14185f92a7e021a2e0c0a1007e3d6c23f904109c615e475480fb1186196c26e82832705138e050847912223b9a23fc0a1095a210410e882f0416138c75a8cb71dce427423f81130e6203e438b8b7c89c741b4271909d036e416c05084ad108220bc2f987310cd1138e61281b720b60284247820b043a028425681131dce17cc07c8b72888b1cc497740a1a0fe138c4899041007e3d6c22280310082050c322841d0b8223ec48089730142052c5c240a1922641042f785f316e2028422c906d08da11ac0558ee7213a53b47db44e3807e3d6c22280311226410428184e30a1a2dfc85045c1a0fe244c82084450286191401f8f5b0062010420d890112e623ec5c38ea9170241b42e08ee7020e2dec7db80ab17152dee01f8f5b009203dc0a1820b0426027c0f78353170917064899041088a050c322803f1eb600c4020841b11f62e048368049019a10040528b711f0e052c15690a116f603742e0909c96e3244c820803f1eb61114018804116e21004125886f1d7201a482d4b8b9226410401f8f5b088a00c40208b71028603343228401049a1af443788b51d722dec82d90a100d2052a5c3c8c320fe244c82084450286191401f8f5b0062010420d88fd10e623ec98c80cd170e052c14b826f1d4e2ee25c3d0a116f624044b9803f1eb611140188b710286244c82086450bda17c4658866f0ed12e16850900516f624225c0cc191d6a3edc7738cb705ca42722fcc03f1eb6140c27190a106ae358c792850d21111116489904117023c9422285f90a0614345bfcd63211117e68028b811e4a2dc45bf8b851d52230c152818b028e17e40444b85807e15e47ad444597023c945b88913208200fc7ad90a10c9e138c2bc9005088a3aa25c0c03f1eb620dc417835706a2206c8118b8105de42725c0c7250ddd2dfe01f8f5b1226410401b85791d51244e01f8ba71eb5190607a8640836f17c42f981b6922317bc2f98461270241b2271c5170a16138c79248c38be217cc02f8061118500fe5c08911007e19741738913204500fe01f891185a63eda468c4611222) (q (ReplayFast.packedGroup 6 0x7fc0b581670b9629a45318a6b0ab21f44a1f93ad0f162584223811d0f6e1eec33684e70ec2551a0c7c13d02c2063c0b48a0880b708bc42685e507fe102420788d700b6047453081690f26292c758951d031e1edc127811f0c860a5c339805f027a00cc99d853f1122165c98c88cb116a50942fb82e3129e1bf4aa9411d8e7e1d743db405b91ae08bc02d818f02d2298202dc22f109a17942818409081e04f4019853f0b2e50944a7895b00b604740a48891119609bc55781a714c20b8e3c98a4b17821eda137c3ff081a103c0dc85cb141626c450481a51a6e547202dc93f0b2e00cc281840d081e4eb455781b90b96282c09f8a092aa61eec52588ad2a3a0c04336811f00b60a5c1378149112e2312056c5f50ae1000e3ad800314062bf41178853015a14b440f8af305c650942cd8aca85c7254c4c682e307123172056c00315fa280c3ad8a250a5a214c11785e50816103c0568a8b14ba0f941c0899105c60e0c53880a915d605ac1c9894f073233bc06f80e101ce279456b92fd2a010e661f28af31936163ca80819d13ca038443e439390a608bca1285b515950e06429822f0816103420789570a66362457984ad0b1e16343f3819d041a20cc56b892f0ab205ac57542e390a6102c20782e2815b214c117840b081e0e2405682e38f6e0e6c3c98c94815b26444c9895711ee14cc1f98c97076a2a1a001c503015a0b8c296800285b7102c2078a350152293a09fc40b081e1e443c98c3880071d6c013863305b60e0409f8a8b06a60d3416780031a0e0e9c1d4820310520fea16dc84d0bea1794205840d081e16dc60189e7144606e42c7858d045e282c0ce820d041e20cc3e5883507c212ac2ac8a15143205ac3c88a070dfe0e4a09fc84d004e18cc206840f07022a2c1678003078a0b6c68389e70da606e41178a1b284a1f444534003881210342078b690f961f4c3e887cd0b1a29fc5788a1b13fa0f1c79f813f25024a3c94d800309d10e06206840f04660f048b994d912a2256c3e587d112ee23dc2c6839913f90b8e056875b0a5a207c1c0813d109a102c20682e322e617eca128a8b095a08c411783d313724e4c3908b7c85c7207c426895112b625dc47b82e3045e0e6454583d3183606b467286dd19be1ffc1dd948d15050e661e08b8d109e2bc2171c81f13fa1f443ff83bb078227ac54581ad183502b629680ad02c20b8c40f884d0eb6009c31988e30b3a2bc44fe822f07320e245458a5107a6306c0d68a7f05860b3c8bc43998816103c1cc8fa517772b940548a6a91c7009c3199199079a0d4c168916d05a645fa171c81f109a1d6c013863307760f0454582cf183606b453f89eb0fa21674117917f284a0b8c453c8a712a10e062ce85b3158502b63ad85f50a06103c29a838107620d240568c372356461c0948b690fa2238c5dd4b6996d2536411789e6815b2134205840d081e163c2c6820d10661f2c2ac837316d2286450489e7144605ac3c88383045e02b21c0c84d0bea102c206840f1a2246548c98f09232e46642db8c0313ce163c2c6822f033a083410788330f9620d42ac84ab14320e0450a4d11909a1d6c2fa8d11186e0f144f38a1b045e1f44a12895112ee0bbc3fe4d11881a103c0dc858f0b1a080c4148d11076e342a688ca0b0786342e1fd8a8a9a0f0f141dd8a0a9a0b4e645454d038816103425684b50e422aa267ac40b081a133426b8ceb81da12aa672c7fd19bf1f4c3e88a7e99af0f9452a4cd381c22912665cacd0ba22852374cc6d0dd1332655585d11421331e0158021004e006c4f84cc5a7362a2a427c7d1109e1ffa660c213108932f63298e8299774c644744cb5835a0e9a659c5c50ac64bca655c84d19dd32a6426894a994f219c1fb4601866a0dc41b788330c01327e37c8a4499371034207882910c6163457948e98cea23a264aca7101522baa645c3e307ca28d2638c59b0a352d365a684aa969310342078b4893f7102c20689fa98db102c2068705098a128a633cbeb073e0fd261bcc03186e28922e2c5c5119931960698d2e98c7549c5044c5daa4e2a2a5f5c23f02ee2fac1b94c53881a103c53b81b9155d311648f8a8a844b08945698a8113fe2b742f580e307c20684622945329593116205840f02d205ac573ca6d01522b9a621cac1115a31060548a6295f71024206827093b3270c05489d890af310457b885715f53106428885315e930de61b8af8987328240548a18986f167c57948cd881a103c4664c2d8c4a18cc3784c03980616ac2db8aec980728742ce8a1a95c32b842de85b715b92b8650b85af14392a468b280f521c529f60b0853e8b8f171c40f4a67877a2002410c40b081a1c1425542db85b620848f842db85b60bd492341378812103409b8ac493f71c142514859906605e223fc1f1142208ee553881f0476522c23f8561881610342078aa9155e168422092cb09b62ab42b1856101521e04936481f835e163a2ffc5b90b422bca0f9c31d060e27020f8ca1703e2080c0f98add0bfe552c4eb948b063a2a422ffc5ff10b107ce2ff81f303e206bc56d85e7035a29f41f08203033a207c4eb823118aa27ec548939915c616740ac948b13ee2b7c6289395097d27ee40f8c3892bf10242068917157d22ce11983b712bd207e2ff881f15224e4c42cc6250c6610242068c03157d17fe2ff8a91103f) (ReplayFast.packedGroup 6 0x69642683c122e64ea4a71411b8a2e45440f291a281bf158c0b140c78a164582040c40d081e553a003d2db2576142c9704003956e000c2af80071559000e1948ab1000e000c205840d081e0e04054822d010212b44f780c701be03bc5c8839281bf12b46c48953131a235c4ad822f10be102c20780a910a617943f6850314c205a41c18edd0732092c02f8033099e292c75883830816103c05485f107fe208438283a91916037c10d88450f1622b43db811b0e7a190c3b5897d119621bc0d282e2818f000c00383291562102c2078381015208b404089ef095a214ca7f839b1386133c4108a6301be031c738439b878612b4a7f8a6b1b12253c48e840d17222994531892305b50206194840b070210342078b4f000608b427a870d01522ac4429800707860f941cd8953129e27bc4e88aaf14c22aa4553898d123a0e0c3c980811dba3ac4a7f89230f6e190c10043e581de0e4e4f783fb1b1108b6205840f070202a41948ab1000e000c1e1840d07262d3c1f2822d01de214c1e1802b0042009c00d83fb1b1217ec4fe859b13e10fee4a7891d12a6263442989ef14c22aa40b483830f263b7475894ff07322dec01988db09ca212a1f2c8530bca4bbc1cd89d1129e08c44f78ab5155e07f45308aa9123a05a43c986f701c621f42bf896087bf0f5440d43a9881610342078833106a2d321cdcd89119226e21ccc22f19c50e4e194800309ae0c8c67a43818ae20ca6003855b15590c06204840d122e2b12003c00702bf27441848a40800f001c2b2840b081a057c2568380845b340c55a415f800e15940af8ab083a70fe4545415f800e000c1e18409081e1e141cd83f902be2a2c29f8597154e2abc5088191877e110a056c40b081a33aa003c9ef0006001c1e18aae800f000c3c2816b07521e442f4840b081a02b4003822d072631141ef8855071235640c88ba10762226c44e88d503a621842e7873510361f2c3f08963060221f406f8497095629ec1da8a148603068c1f241d3943a335c4ef81a303a621f2116c007000611741fd816b0f2217a43f6850310aa08b40c88e7517424ccc44d889d113e190c33889352a5e13844d1897d12fe25cc43983290ce20f7c1f683ff064a0a0c18089b5116a1f544b186fb15510ca642a83df0f2217a41ff871112ca1f544da861c800f02b43c885e900061fb428183ff0732226c44f8935132254bc2a584e100c21244077845d07f60f7c42a87b70f760aa4321867106521dac4be898312fe221c4398087064a001c37b88b50faa2592248c9352a5e13842a587910fda140c250885507121edc3dd82a90c861dac4bf887325d60c921ccc0ad000605ac1d485e907321244250ca8b07aa4e6c1ea89df14aa2dcc18a8af489230e4c3c28409081e0f7c1c48545027a14fc2cb85cf143a277c56281a303a622bc45283bf2a990e66001878502d61504204840f08ba0fec2a2813d073214fa1fdc3fb000511761c483fba9f22a2a070c0e1140d0f960ce81a714162c0c778832714962822194c643065225ea1e1c5c911990ea6001839b8baa1024207878514f90e662e785708727088c11589bc87031c8427a400380060d861838a408007000c545955115fe2ad2186c09527e10c0620588b1061904767a38a8a8007000c08e8ab0839f102c20787910f262b9a08ec11d1572073c2ad8a110d76140c31983ff0812103420785c702c2174429f8773156a2adc4da8aad155e2a9c2d386db0ea64b7c95d92db25a21a34347893309c2111c9d2426f879a534a0ffc5e90bce2b920fec3e51481073e0fe89d1039e28420fec9ef01de31b4010801b01322aa4281840d142233242e38161155e2a9c22085a7234a43840c5926c823b000c0de811d15f2032456541d5881a2dc20e9c0e114a904765538003023904de43484cb0e6104760de80c915ee21244ff8223037a0324207840d0b7e04742ee81b91502032c5b1411d8192189431986f11bde04da064c6250c66102420686f100b737bc13840038812103420785f500062ae402d81bd13de07f406481b90bba14fc09e811d15e21fe41378a8a819307f44f78ab900b616dc4268229284a25444bb88a5129e23940de80030a06075454583c31e02128454287d303a623e49fd8b6926720324abb41d58b6e2134114942512a22294180813d03fe28e41b083b101960752180c1bd0bea18943198409081a103c29f85dd06020ec43788def152608a4426840d081e512c06587cb1ea6252a180c5b7109a08a4a12895112ee22941808a3906c32dcc1858a8286030ef40e98a670da64bea0fecab900b616dc4268229284a253c4728003081a103c0fe8a45158606e4a998a7884df16dc4268229284a254445281ff14fe0f1c013863307ea0fdc167820317b907fe1de93f883fb06f42fa8409081e15d408e813d06c1063e205840f14ca02a456741678816103c4ec411d909a16dc114942512a222941e2845c80b727bc02d8ab6815b17d472e405b845e2ae442680030bea1794204840b081a103c02d889b113a24d44a98d89284a12b42cb853f02c204fc60181b90b1e16343f38a0b041a20cc50a95530ab212442a58a1880b72ae4001840b081e016c05480ac80b7016c1c18c630f01016e117884d0bca140c1ff84090816103c0c7853f0b2e50944a9894f131a016c49f8bf3032228244d9816503fa)))) (q (q (ReplayFast.packedGroup 6 0x6c06d81d482cf016c001840b081e0ca20a0c52325264a1423492a2827f0ec41da8d0a81c32adc0018ac515962afc11489188103000c02d81bd0bc22adc204840d0602257c48b822915960ef448c405b80b6103c44680e11bde0a0c0408b49041e080c2e280030c4a18b42058113021a05e42b486ad105620ec0548cf50c760a1439640e180b6103c44680270036036c040805b1692083c10188cd0b8a000c31b8625081218b4205840f022604342b981790ad202540cb882b107602a451786ad26f233d4513872d0fae1d32040c05b119a165c5a4819d081e22342e283e1156e020450e8a13137a214c1189425097a256c070813f02de279a09fc5e50816103c4cd88ad18710206013805b00362d24107819d0b8a0f8455b802b0042020409f8ac513a6214c1148de119a6256c0a0816713e205be1fc831082cf1794205840f1336310a0a0c40b081a12b425b84a5157504fe02d88cd0b2e2d2410785c5072a2adc0018141027e214c42b882102cd04fe02d8b49040604fc51e8a8a82cf277c062822482832adc0a0885503a505061fc8a8b027f016c2e2831d086a277a040c05b119a165c5a4820d033a17141f08ab700062b7455f89d718aa214c11488ef097a0314993888f076a4b94628807f151604f449289f680b72a9c04081670282016c09f8ab514820c544e8413f898e2aa202dc141155e04fc2d481bd010212b40b38409081a110448a8945123605bc24486d300b505be31286330812103405f86ed04e1050609f8aaf0102059c1fe84cb18da000c54583b502822aa42d48441122a252445593fb027a181407341418b52069c5668b1b13ad04fe0b38141027e2a2c9cc8a108283000c50b85d307b207c209fc08102ce28442e983ed0ac2131c0f940e78812103420792af259614348d24081955e059c4308003004e006c205840d288e039ca67860d152e2a2c103824101aa12940b78081142e28544de85a1088212cc9624081a99e000c2d4808113ae2b3406284b322b5020654583b50b522adc31b86250c6618b40a0813f0a6202044fa413f90aa04fa0b7cab710aa000c0158021004e006c55f8a1313e216941da813f8712067a073c167288e2abc4308ab70b2e07e40b7813f158e284c6368abb148a1bfc07381d115160e6c061873083a3069c3ec85e707c200ac01080270036102c2078855044e0ed40e88ac10152158c5318da713e104fe0fc859702ce511c557813f14ae281c6368a49122a252445583c3180a2a2a09fc1f90b2e059ca238aaf07c22adc204840d05fa288409f8c6d142a1bfc7b58855065e2a2a17ec16f03f2165c0b38aaf156e0f0c54583b5156a31b40a08aad03a321540d387d90bce0f843c889a9129223b4475896505fa0e720a0ca8b076a089c55b8855034e102c20780a90ac61e041f988f5115223b40e88915028227d21e1d44708121034197cdef078505be0fc859702ce511c55787d90bce0f8455b80030812103456f8abf02de31b4566891511da293437f851b12ca12cc42a89d7151637bc9c98815153107e62cb8aaf156e000c205840d10a207e40b7832f0dea1bdc2518acc82df2adc001840b081e05ba197cabf07c2102c2068f6b159a1c8430541f9956e21442cb8167288e2abc3ec85e707c2102c206840f03f2284c09f832f12ca3dac4768a1513522d3c50c432f8816103437a86f7094628520fcc167288e2abc55b8409081a07e45458def065e0f0e54c839b902a4e6a063d143018e4562197c8510b2e069c3ec85e707c200ac01080270036102c206840f193e291418988ed13522d945608cb301522d3c4f88a631576088c7c7431390a2102c2078c9f12ca1e443c98c41158107e638683ed13c207e41f6870d25d107e6205840d0e420ed41138597155e2adc0fc80bf087a228c452893f11e224544d4875706fa063a0fcc167048a2adc4288aaf0bda10342048a9908161c84386859707c218cc31683130916044c385821b100e29243c586f71ed5059e55b816703f22bb45618853086a286c197838193b60c24528432f96162a2c1838a5083f32ac40b38c4500060e4c2069173129e24fc0fc891507022e440f941f980060e4c55b840b081e2afc0fc8ac101520cbc53143938b32315a1c0cab700062b340fc818f065f0df41d98cc285b7136c797416f8f221e4c56c416790ae0f8455b80030816103c1978167157e2b145638c9f1586274c0fc85e50b321f6425f816f158107ee3c98a6282cf2adc001840b081a103c0fd838102ce2b7c57a8aef03f22ba426b8b4e82cf07ec1c0839315621f642f3885707c22adc205840d0b3612ec2fd895702ce259437a84d70945059e3c8879305b60c540b341fb90ae0f0c37b81fb0727294418a89da865f0cbc1c083930736215c1e186f703f62bb421a8a1a87872bd45778a57075312bc638439b865e0e041c9839b0dee1bfc52b439b90ae07ec5778a5127320c4c54543998816103c3c8879317750e4e2f5885707c22adc001840b081e2afc5628ac7193e2b0c0fc8599096a1f645608ed502df02a44a7816f14c507ee1c9859b095e07ea1c9c3e1156e000c0e788df15b90e0642b83e1156e000c5668ad315aa2b4455d85e503f212ec2cc87d9031e17ec3c9895712ca1be4524432f8006102c20780ad107605e2194c85905c7103420785950c261632116d32b065d) (ReplayFast.packedGroup 6 0x38418f830b06422a2c4e089f3147104fe2d685a115d90386070805b000618dc312840d081e1e24334813f037217fc2eb86df000f10242078006827f18dc31280030f122adc428805b004210242068a81150e16cc3b186db25aa4afc97080c90bae1f2c17140e187fa0c7c545408190be009c204801b081a1764138860501aa0c8c398405b80062aaa010c13f01c21b84070813f0042000c0408167156e212402d8a170b8e2b6c2d3816f033a063c312863308121bc41dd9284831f18943198409081a063a0cec6250c66102437892ba82df285c2e38adb0b4e189401386330812006c206816f03e20f4c3788a8b25a2245c479846101ae2b3426392d682df285c3128633081210340b7818f83d21bc4138416f942e171c56d85a70fa605bca27893f13322ffc662416f942e171c56d8441199631b4526830b15bd059e02d8003010204fc55b884901c2008456e85b30dc22b7450b816715160f4c0f885d705c620a4a05416797fe4ea48b94129881a30b496a40c98b66118423588a70ef10086070813f0c6e1894001805b0f120e5455b802b0042009c31983ff081218b4205840d081e1d8c2dc816f06860b441408129156e04fc07085b902de03240b38a8b0006016c2eb85e105c620a49c2416782ce073c424816713022d5c536411d97c6484c95984732295032655b805b027e03840b780c90b8e0e540158637068616e43b1862500061e2401080270c660ffc204862d08161034207818f023a2a2c1688281033a04a696992dd257a4b049289249242a1d140948413082a19d435e8738833b21b4312863308121034302819d0de22a620cec1e92815063e2dc876310921f4c204840b081a103c3c8878d0f1e1e4c1cc8a691366069c0ce819f0c0a4aa45a7818e823b16e43b1884907da26044cf898d1c360df43c38a6b0ac60474534416f82de02040d585c7142106ae205840f0152000c2b4416f8816103c054836501c204fc2dc8ab70ec621243e986370c4a000c02d8789081210340b787910f1a1e3c1cc89b7034e06742eb819f25661104302818f256e31b42328669257d067e206819f287e24fc3028999259211dc3fe419f8c4a18cc220846b08c2063c37488d2833b0ffc204840b081a4b4c95e92c10882111c209832b085d05be070813f0b722adc3b186370c4a000c02d87890c661024206816f25a64af423586f125c105be205840f015204fc55b876301c218dc312800300b61e2420485df0bae05bc0ea81e903ca467430383b728162a2a0b7c1ff0b7221243e983e118da05bc568819d12c21bfc528419d8ec621243e9899913021ffc54583b1273505be2dc876310920f8408e8acf1ed61bfc527411d8b721f4c204840d081e136c5b392b9259e24fc23589990ff9038655b813f10921f4c31b86250006016c3c483e10816103c0b7819d0b8e2afc56187630bce168c07080a915821e445828b67128624fc47686050c0e26344cc831312ca1ecc3fe8ac70dea1a2c369872a81c3000c55f813f02de067455b85c71586298c3c980e11582158c2d185e710921f4c1f08cc70706386c4c4898b12c225dc64f8981023a2b1a0cec081142505be0b78081156e04fc50e8003142e1d8c57088490fa606741dd89190ffe07dc3a4419d81020b0c503416f958a05bc40f813f0c6e1894001805b0f120e5455b80270c662afc56183930ec60b4452282c3249105be206840f0006016c2eb84d110522adc09f8abf158a059c9c28a8a82cf1f4c119880a81c30b6c49b8b66815b165c40f85fe810306f431b86250006016c3c48ab70056102400d840f018a02b42ef813f0fa60ef40408ac3157e038454f888502c6158c5604081827e0ef43e9805b037a000c05685df018a18dc3128789156e059c0cf813f077a2adc42487d30342000c56e82290a7a252c36980bf0101059e4248409081a103c3b192d325ba4af43ff846d0a1a1fec4d0413f80b62ae2056c05b015a1f4c565819f02cd031606285bf0b762b8a062cacb0b7a2afa056c167037a009c00d840d081e04fc05688330b2a1634062860501b6209a09fc40d081e20a4303858c815b059c02d83e1156e000c205840d081e05bc2c785950b2e20d40628245015a04fc0ce8acb157e2aec42487630bd61ffc4bb8a450dfe06ac4b380a903f506760628605037a016c013801b01b606720cfc1bd00b603220cec0030c4a18b4205840f03aa044424587330ab2067c2b740c5837a18dc312800300b61e2455b80270812006c205840d01aa2a9c0ea8c6d018a275c4f289d50ec618148a692a908da11e496440c580b607546368605018a165c0d086370c4a000c02d8789156e10242068a990da6182409f954d115226840ce8ae31092299a0cec40d08122a64369840b081e3a7456b84b3229a4564285914282df06f431b86250006016c3c48ab70042009c204801b081e05bc06a819d03a22b2c55f89d30b7a1d8c548844b235d0746013801b037a03543128633081210343788916833b06f4205840f041a156410881670bde016c2cb8589108a1bd406481aa82df016c31286330de2102c207820d0ab208440b385ef033a165c2c488450dea05bc0d5c05b156e000c5658abf158221243b185e9035505be001856f0c4a016c316816f09960ae4397819f812a1ab20b7c1bd02dd06760b381bd154e552c02d816f804e)) (q (ReplayFast.packedGroup 6 0x6ae426853c834f166c22141a387da19920cfc84d0de505a62dd8a74805305840f64019947e0064014830727322a22012c0ed094d006600c82d505a6067a00cc25704aa00a49f780190356095c12a802927de28fc0128309138d006612a825100320ee48dd89ab02cd0096a4f80288033006451f80250616287a012ca3f27260c1c5064019947e009400c80d302d20c244dd4169877205a20c7ca3f060e0c244e64029947e00a4161818f04aa189c0d392348053068c01481ab947e0c1c53941a784aa09440c78a3f05860bac8dd41a38346095c12a83a7035a26aa0d1c169031f068c014825704aa0f041e2818f196a28320d1ca3f00520c1c550419f947e0944129825523760bec8d9402984a2095c1ad8359005214d431c4029961a095c128892106b20d6c3bf8028833b09440128255003231920c8c3d91895063e55083bb14e505be1ec862682d3094412a816721e60b5c8dd416785a60ba4886416386e20dbc415894082bf000c07683eb03061e9c1b98547026a02c4089413f8006025451d412987ae4e7208ec67d05624f5208dc54d1761039e39e8bd50ed1038e020864f2ae903861d583a70d9a13f206fc0ed05f103563df87c31089032638f87270e8d031e9a8841a818b38542798c74815b19cc323828b0d310206327841c80b71a9c15b402b8e7628a2001c15f000654d41b08a8a804f219435387c880432ce42b5401b90ba2572003c90707e1000e55380210192016c06380070c6e1894001802b0f1202b4062801b156e103420785df004e020423c80d5259e038c8ab40d5881a103c285811a81031024206818f2565009e015800300b6031c00386370c4a1e2425689fb156e18cc204846108ca059c3b186f1257d006e25680270812006c20693af01ce552ca3e846101aa451a015c0c7000e12b44fd84f50102001c02d80030c6e1024206840f01be00ac23c80e1152645443eb850b22ad03860c880808057001c0408409081a00ac0c88a928057103420480df081e4ab400384ad288e020402d80030c6e00ac00d87d7102a4acc93f850f233e058c1fc8a8b07de497a06fc007095a511c2e28081018e27ec02d80030c6e00ac204801b08161034207846108ce0644549913f228a1f5c247914b15a2143c26d90eb01be2b3a040c081000e12b406380270812006c20693af018a511caa580d522a611848a340c5800e031c25689fb09e9020602d85970b5a168409f88cd15d9001e02d800301020384040800700b6008455b80030c6e1894204840d081e03143c480e70bae17840dc8a870ec604a496792b32426038e28681e523510316003805b0042038c0738409081a103c08e92ad2566143c8cf80c52282032c176927f079e0f64505411d881a103c08e92cf0a2e468c0629151090a4b3440a82ed25190476204840d0a1614348d480c522ae047440a82ed2529039e204840d081e4abc965850b25a5038e003805b081a038c073835706aa4794173928e81c7001c204840d101e204c07192b105de49fa071c813101e001c206840f01c64a3417792cc81c7016c409880f000e103428680e3232a0bbc8d340e39026203c003840d06ae038c94991e705e603148aa40e3800e103424280c521f20bd489a40c583ca37ba040c007018e016c001840d027e06742e2816f018a038ca2392c5101e0202071c13f081210340b480e30c0a4aba071c02101c60f3c53b4169881a103c30292ca81c7031c636805b1552132c4e880e30042314c2f381fd156e000c205840f09b6143455680a90ac629844f7822b02d20e0c3028e91034611fa0b7c409081a103c0b78605255e142c965416f88121034207816e833b04fc003805b156e000c31b86250f1203140c7c763157105be955850b2585031620692c90c0a4b4a003c0210192001c09f80c718da016c55b80030c6e189420480c50f12059c3b18c2d11a611ac46c416795e6110456b40c58042031c0038c6d02de016c001863702ce174c0c88afb031e1f5c22080c5143506462e98dee831f031c63685d3142a016c001863715f61f5c062c0cb0c0a03120b7ca7f088229ea0b3c3cf004e006c063954b00b605bc06a8c6d02ce11045544167804e18cc167816682df0f4411d413f818e016c01080030b2e16842dd80ad08fe233453f83d11435001e02d8003000e03862cb813f119a02b2003c021000e03262ba8c52800f031c003840b1162000c06485d70c4a009c31984090036103437880d7122d03260638821041e009c31980c9059e1ed2064c0c7081622c401089cb061228e2003c0e10042000c0b7800714f62b4406485d90bae39640138633059d032655b885300b6000c31b86250812063c3c48ad70ec61f4406492bc831f008453d83f9079e2a2c0c88a15035a312a003cab710a617ec4a9898d01c2031c0108441073229fc0d58a6b031e001c50d819d0fc2217c1e7881b0eb61edc1fc837d1515067655b8399018e016c57982c1151653f41c04007804229fc02d80030c6e1894319819d0f122bcc37886e1000d06760d683d11895063e5358ab70732214c02d80030812103c2ec85d71a0a0df40ac87b70eb61d320b7caed08822b4a070c0030ae5031e0708ab4818b102420780c6815b03142dc80ad1449059e02d8e59119a286c2dd93bd04064e5c5458ab70812103452c8a6b06fa498c89440e18042) (q (ReplayFast.packedGroup 6 0x2ac0e3831f18c103c62cb820b042603c40f68117039302ac63741c7905e082c9bc41178b2e084c10580f103da07242f780ab07a20e3c08b85ed0be6071c2668ede8393165c109820b01e207b40e08117015617b471c8c810392071c76783d507ad070605585ed0bde04a471e8e310b563202094c399190e167463f411781e23adc13581170caa1bb43638ec8822f0bc479640f18b2e20dc41781c102523cb408b8817103a0d4c0784117838204a479680ab0bda17bc2f98e41022e1b7471184b508a104a60e085ef0156165c2f6821302520b0c72083c31c7a38c42d58c8118360f5e18f8dca878717b42f780ab0b2e070409482c31c8217bc05583990b2e084c1e1859d18fe306c18f8dc88787084c6438c1b063e37421ccc59f0b6e38da161c837105e124c40b4129838217bc2f993810b2e20dc4178129058641d41cc85ef0be64e0405585ed022e390436e8e23096a10b2161c1c102520b0c05585ed0bde17cc2bb8e331c62387425a83c31c6e1b7426690828787165c41b882f07310b0e2cb8837105e424416183998f0a205a1c8c8370b2e0e62161c0ab0bda17bc2f981171c821b7471184b5072104a60e080ab0b2e082c10985ef02d207bc09483c321220b0c84880ab0b2e20dc4178817212a1fd428a8e2e858717bc05583c306a60bac7ab412982d217bc2f993810156165c41b85ed20d614247138e291c56167471781291b8907062cb8837105e1bbc0e0881b07b20b0a1e1c5770a12389a161c1690382165c00b85ef0be20b0c2808c250a7d0e3e25a8c830b3e38ca0b4c0ab0bde05a41c785b113910e3e63f859918f90b0e31886230dd9070637786d30bde17cc9c080ab0b2e20dc2f8820b0426197440886ed03de18a431886c7002e53dc1d68501271a0704135838f20363eac0e482c2871f0e3c41b8213075a02ac1e185770b3e3ecc161cc59058630fa1c7c83704260eb405585ef18fe369469981c905863e7a0e0c5970416084c0f785ef0be64e04055838f03823c5480c9057039256820e0c5970416084c0f783d1091e07021e8c0ab0bda17bc2f98e1d1c3e167c63d41c18bda17cc22885970416084c0f781c1078702ac2f685ef1c6232042bb81c9203d070634585ed0be60e4405585ef0be615dc7198c7f1c3a1bdc0e08978871f406c16a8faa81570f0c05585ed0be60e3c2318469084a0f441e1838f015617b42f984cd08e2118c6128ede87a30f0c1c7846908de0f441ef890b20910f0e2f785f3196e0f0c22b438f815617b42f9838f206a11d4216438f815617b42f984cd07be419c612847d1db502ae420882f071e1cb41c78841105e1ccc05585f30bde0f5c22b85ed07c20fb481a43e1815617cc2f783d708ae0e3c0a180cd0e1a17b424186451db6133c07781071d3e00dc154869712de221c043839580be018401d438f815617cc2f783d708ae0e3ca1083e1206a41d423a872520cd0e3e1e88edb0e4a11f483340ab8be617bc1eb845708c611c4237846901560e3c39283d1284241221c7c841105e0fca055c46908e2118c1eb8597108220bc39681430bda17cc1fd8ed32072133c0838e97071e3d2401880f70cc2013c15480ef080a084c378891f072a3e8c3da824d01562e0401985f10be653dc21b903300c2021c4aa8881202a21bc1a2811f1f9d0e567b480b3072a036a1c7c2d3071d0fee2f685f3184a0fb476f43f987b207ba1f9d0391dbe508439943d787ae18a4318863504760fcc2f785b30b3638421f9c3d70c5218d4318823b0bda17bc70585a71c290fb673384ce87cb1cec39e903d183e3f3a1ebc82f07860f441eb83e120ea11a482443e1890211bc81a43df87be11ec237906687bf41d4231908287af188431a863128420c021e8c3d11dde11c483a43d1890e11bc76d43c38c4217bc2f9938108b24d041e19049090e3b4a1e1c48109063bba0b4c5ed0bde05a46468c810b4232420b4c5ed0bde243c0b48e28877b0d4c5ae43b98efa1dc40fe43b7828a1a9c2a48232876b0f9c435874e874f2e5c04e422daad60aac116439d808a208c016810502e10676090850d09cd018e32980430a16018a0c7c019033a0e744f183d5031d0e761848a3e833b00640ce83d3031d06763f6862703390e6e1088209161101e603c86668733218c3c283de817702ec36782ce872b06b41e88b7e8727018407d8caf12190e06000800d028d0d866268ba318d23ee463542ff81620bfa1acc01907d20a4c0ff810501fe0cec1ac83ab106e04aa1aac69d0c1e1a6a197c67f160d000e0018bc68657000c5ef432980061a7a18ac00316890c4e00187e28623000c33c43018006138a0d9c00303650bf60018b5e85f3000ca5242e38006528a124c00304910b6e001876e85a3000c3cb42678006099a160c0030f290a8600189be8527000c3b242858006529a0bfc00302fd05d60018174826b000c09a40938006024a13dc00309290986001953a8483000ca92414d8006053211dc003280508ce00193e88463000c4cb422b80064df2113c00304c108960019312841f000c9884181800606020ffc003260d00b6001802c83fb000c31e41fb9e1a2e620fcc1f905a644520fcd1c305ae43ea0fbc973112a4e9a0f9c8350e6507c61088cc0835708a40d541d5845232a20e9c23f18cd0746149827a839f191c150417b82f61702008c5e70021) (ReplayFast.packedGroup 6 0x25cc3b387ab0f6215b40a18187036e385c819411781ca00ac02e829f000a00fc281852f0a561b64788904d0316045a0bcc1bd0bb5045e015805d053e140c36c8005007e1944aa181c7001a0e540309567028614a40db85391e29018e39d806281cb0174015840901e6001401f853b027a03940e181790286003c08b8ed31dde0a8c23b8ede82f3001401f83d708110396002803f043217b42f885ef01ca203c3e285db104a15b208bc117001e3b4a02ec05d1d0200ac002803f0432082c0bc8379027a062c0cd8e7b0f563d2420581430f8a3d9c0c889e886f305e43d5805d1d023bdc1bc841502861f146bb8f671e9206442858a0e82f30174002803f0bda20f420d8143036e15f477b81250a5e05e2212ca331ead106e02e8e810056001401f82190bda17c4105841503363bdc2b6818b0a56102a20ac05d0d1604f400781c31d75104e1748ed2881f001401f805d1d0217b42f785d903d20b9c74941c3800a070c01f440b800a00fc7a4864514563d5c24d8c1f1ece0fec79e44038a061b621eec005007e28ac83e849b183e42141fd8fd68547194c1ca82a3130e03bc1ee43f983d20f4218dc8fd124e0c6c18cc31909850f7632985ed0be6033415183dd117221cc9ec84d287db21cc192438f80ba3a0474b838b80860fe20b0c05d028605840a543858ca628aa162c5f10bde0b121bcc005007e3d5c0928ef68513407c60f8fca828f36b48268653038d00ae1058219005604f40cd8005007e17b42f8856b0a5a051a015c05d1e823a3c002803f0bda17c4783852f005615a20e3c035051100ae002803f1e0e049480080350f56071c3e28d77202200ac7f941c7806a050c06682a329110176205805d02b2104c0a3d011000a00fc2f685f10a3214bc2b890011e0e14ac3d5873b13d23fca02ec147054a071c02e8413176d0b8678e908520fa28dc81c41c782b2001401f852f0a560de428c81470826140c20585ed0be2062c0e38384828f104c2f685f10ae2102c7598005007e056428c8ea50e7614ac29783790a061eac1fc405d80ba0abc0a38e8508163acc14181590a06001401f852b0a3214bc0db83791d2e3a9473e8e9b02421cec327808119620e3c4f4414788260564281840b000a00fc2f685f1028e14ac28c852f06f23cc40e3cf211e221cec6119358828f062c0e384130bda17c42b88413081620f4013840f05c101760ac85030816001401f8143006201743d8852b0a32105202ec031081620f441787c90286071c141841302b2140c002803f04320e2c0c5803317f20fb4201902f068a0dcc7f58be1023e0d9c0a3803b1126220c02e4403877e0f045d785d518610fb6018838b031600cc0a182830c864f14a50803a8717050c066840b04be0a0c0ac85031d66190c20d803b08060fb4745824f0e7a0e2a1f6c14308163acc32180cd05060564281832707da1cec484896b12fd106e0a1840b1d66190c066803104be0a0c0ac85030496106c1f684070e760e2e484838b12fa22d435986d7265e3aba20dc73d06ce2a948e28908882b3acc826909502422672209c159000a00fc29793de881f08742f6820b0be636ba0acc005007e17b42f885ef1db205642b5440d9d663a942858e9682b305642ec440b88160f0c0a1440b8d1603dc204c20b0432066c0914405946207f21ffcba913450fee327907287f33a5c9ac8eb287e7307c7cb43ed8be217bc7458d691d490f860028c09007d0f7e002852d007d0f5e29d80f081e70014079803e87a3001401f85ed0bde11221e1c005007e14b40784399983e3f1a1c2d011070a3cc21c8c06f05624fac2b3809a871f23ec1c18cba870b062c759437986f2010401b8e7c86f33c440198e96858702cc36842bb9ad2415a14bc04102924e8c20c4213a06a30647d141918e761cf40c88f5683df1ad435b8f5118323ce20e8c5f10bde3f546b4906a839317c42f78fe71ad242420e0c41f28de32f20c8cc1f1e7905a608992ee82c3098c26f82971d010156ab08663043217b42f8820b263615ac02a819a82b73f547eb848f1fa5045e0a1814b03a21eba078c7c527d902ae429885b1cae2c346f44005800a02ac450400582d2001407880ab105e20f42f7811702b60f0c15d938506f20e241c2839103821dfc013415b800a165c105821302c1045e00285970416084c08b815b02c30e3c1fc415b8156165c10582130bde17cc1e1839102c22c340f78379076233745fe859d1bed045e61480058156165c10985ef02d2045c0b485970416084c0ad81ef000a07240c883b1015617bc1bc82c319b90e4686a8e4286f337242ce8dd0858702ac2f98bfd0b3a3a1a0e4c82f27090706670859d19b5001607895510156165c10985ef000a045e0c882c2800b045c0c380f10156165c10c85ed0416084c2f785f30a06056ca1d819b03de4e041bf80450ace07046098b431e3a419c7d783d9000a2244483931d0b3a37fa0e0c841043220bc41e809506f21ccc98693eb06e905a60e481178156167c74340f1815617b408b8e3907ae03c40de81c1072205a208bc0f1015620bc10585ef0b3e38cc18f93791b9103c60788117073205841e1c0ab0bda17bc1618e311c7a168c7144399822e03c40ac80f1022e0e3e2cb8837105e0f640b0881b0ef64f5a161c2c30b5e166471b42c39c5e167471342bb8576302a08bc0ab1906))))) (q (q (q (ReplayFast.packedGroup 6 0x14e01a81430c8a03340248283008200f423b847908c2014c20e88fd10e6017483a8edb27c614dc079405d806a00f423c8477196e3ad477740558bde17cc8568cad20f1014e01e803508c211e40248057052a0172024c035008200f4002803f0bda17bc02a93910092050c32294c717b610742308d9b0a06145c2eb8eb520ea203c83c404980aa012401a804100d2106499f850300a603c47b3406980d200aa02ac049005623f4439805501ca1eac052814300d303cc159806881e700f401a846108ee17bc2f98f63195a3d42052c0a500690396034803d005617b42f885f30ae202545ba4069807a17b42f9830e80ab0154072805300d1039647e8873007a00d40a180cd0c8a1d02052c0cd276501a602483c31ecd0156052805300a9018e2bc802a80ab0294024806900c600d432788fb080200ac0c880e51ec607bc07982b11e6a092c02a40f38092064401a864f11f610042f885f3199e3344516842b116903960248871007a00ac2f785f3195a3d4424784291e6a0ac466c40a591fa21cc0348063006a193c01e890d028501a6308802a80c700d432788fd10e6012401e8f4d00a6050c066874080a700ac1598ccc809300d465e88bd1206194c020803d27222f6c02580491dde118475a9074809317cc2f78005007e32b401a803d0db2012c281851708c2359c83c404785664f8a01ec035082200ac002803f0bda17c4029803d0ad215c40cb85030a5a14640c382e0807b00d4002803f0bda17c402385690ae214b428c8187014a0124031803d1dc628cc7794063805617b42f98095099d012601a90011466404201ec035007a0294023802b0bda17c42b881970ad2140c002803f0a5a14640c380690092050c3228a2b19622e2c13c81c5068a407a024c02b008e17b42f88571032e15a42818005007e14b428c818700d2012410c820b107a196c03140a58056011c2f685f10ae2065c2b48503000a00fc2968519030e01a40248219041620f41358f070cb60acc031c6af0722018a034c069006a3b8c75d83851d6d01a601a80691e0e2eac77b4069806a01a42128f6680d300d401e865305e628ac5c582f7203e06f41e8909080c70dd4a7d8a5a80a7018c0c387ab006a10440158005007e014c2b3819700d213640528a2b0a1a192c32782e1215a011c73f40a5806a3cc478e850b01e501a60158063107a20bc02981970ace1f240c387ab0be617c46478035080208642f780e5183e13ec27c83730232008c39b8631023a117c08b8f311e0e3c5478e82c51df63c64023824f06ce01a475b82df007a029208bc5f30be200ac6478035080201044f49065210a40447f58f9320f2011c127836700d23bcc19880a5814a21d2072c035000a00fc2f685ef212a3c84327876d0082145c3f681791715014e03181870f5600d40158005007e126c3e2814302960334322819704d601041ee8a2b008e014c8008ee320d60a5423694be80c7048c3d58035000a00fc41785ed0be220f43e4856b0a0614bc28c806301ca3c747908f3101e7011c39d8eb7007a4d62072c03500560864417820b107a03944f4873b20024de45eb8bab06ea1a540c840e5806a00ac10c882f041620f4808937917ae2eac1ba86951ecd018e01a802b05060acc36c8f571dee27b47b3405d9ff63ad4765403980de0ac4a244035807200d40158005007e20bc2f685f1107a14ac2b495570f9100e60158841105e17b42f9805d00c63d2426680390af21cb201cc05d008e3b4c0518f11007200d48268005007e39fc28c903d01ca260c44b88dd267640540de83d081cb01740518005007e011c73f85030bda17cc2668725028600d482683e512123fca051c02b000a072c01f406380ba011c209405d80ba40d481c80631da6119c01586112066123c10e820b0be6044c07c8b7880c7018c81c8005007e20bc2f6820b0be63fcc9bc82c707de0fe480a4063908220bc398903920921c5c81c85f300561844819805d206a0e5c824405d9d6a32dc81c8841043a20bc2f6820b0be6044c2224053908220bc2f685f3196e014a02ac675116900d61e180f3006a3b4c75a90350056001401f8841105e17cc0a183df1ace18448249033008e40e439589c4808f0dfc0154035800a00fc29680f3008e03c400780390069011e05280a3042500d6002803f093603cc81e81210056184481980f1029601a47f98143052a092c203886f10f222dc46281cf11d23d241b3834d1f9d00ae01a805d008e3a5c02a8e7900561b64281840e8057017414c802a80ab01740158299006a011c74b805500ba012c36c846d081a380c74f4047808e001401f85ed0be251e202ac005007e14b40ac40478f5601542f685f1008e15aa02ac035000a00fc281852d0a5614641c78eb30e763a92023c7ab006a0174002803f27be159c0928ea5008e1f146bb8eb31d2e103439d838a808f1eac01a805d105e20f40a187c902c2033402a948900863a5a01ac0e5000a00fc2f685ef022e175c2ec8035084239ac0234035822e0394015805d053e00d40cd8cbd117a221c031892d030e385c0a340638056017414f86d90bde17b4002803f022e175c3f685f100c6145c1968cbd117a221c3298035000a00fc0e38e170b0204942f18f14833717bc2f68005007e045c2eb87ed01ca00ac02e829f006a17c482683e50ca2096c45e88bb110e) (ReplayFast.packedGroup 6 0x48e04488831172073c5d391dc82432e9c942408980c20aac0c58033011102060c3818b0f62466c090808111fa21cc9d9861726b104862858511253a1494951411f90121bc208ecd1b1c41001600283b4822f00141ce410f800a0cba064c0050191035600280d481ef00145fb40f3800a201a078c0050655039e00287c081cb001419e40e3800a1262066c005163102b60028676814b00140b840a3800a1d3a04bc0050e8d01e60028b2e80d7001459f4069800a1852033c0051261019600286d480c700143a8405d800a53d202bc005291d0156002806a80a700140ef404b800a1f72024c0050d01011e002933c807f00149b5403d800a1f1a01dc005025500d600288448063001410f402b800a1d3c644401b90be1a9c3bd801b10661e6416d88188023123c03089290985003e002807908710036649812880170cd414040058016003400280a31ded0016015800b000a15e4007400d85d20016005802b0bda17c40068503000a3b8475b4005801600f401a802b0be63ad40088c4f000a3c6478a8461091e00c4025831b0c9100c6005802b0af23bda002c005007e17bc2f685030af50046281800b000a00fc2f685ef0af609aa006c00d1d6a004405180350ca6002c01e802b0be609ac78c8c4f08c2012478a4011801600d401580110c8a192c327814300623bdc0238f2c806300ac002803f03ca00c415993e305b900c6002803f1ec63ab47b340119d6a002c01e80350056001401f8055028609ac01880f31ea2105c47d890110e2241c4b980570076052c2478f670022014c3b44057806a00f402a800b006203cc20b88fb10e23ad47a8802b0852019a02ac02b007217cc0158c4f00ae01540318f4c80af018c79a40559d6a00ac2bc803d006a03cc7a8841726a210a2006c00b006a00ac002803f043220f475b800d1d7603dc765835706963bcc1b98ec70c9e047475f836701ce014e3d5816c801b002c01e8035005600142f785f30ca600347778cad021e3b6c62784611dae01260e0841f091e0c6a006c0350086194c002803f00163adc0928ee3007a17b42f78477131e240417a89731d9e06fc0f383ff1de5002e02980571d6a10fc006800b0056015477982f70091015e01a800d0be600ac0058c4f007a014c83c906508c2123c6f940538786002a024c5791ecd004630c861700d1003601e80350092003423b846100ba00440e84049806a193c2f685f10e7628ac33789e8801b014c01a864f0082145c20e88fd124e23ec48388710be600ac0058c4f00920a0c01e84ad0bde015c00881c91fa632b432a81d1014a056c214800d1ede0954363867d03fa1cdc4f487ab0d561c3418c4011806a193c0208517083a24044b98905113223ec465800b0d160124015807f0bda17c42f7873d07f6047c07182df128e0ccc4f4876b07c60a1c111884900224ccc0d58e5280af241c43885f30056002c627803d0be217bc12b83271ad2072482b8cad0caa07440528429001a3e14363811d0cfa0ce40fe4053806a193c0208517083a23ec48385f30056002c62785f10bde014c02b8065049a1adc04b80a51d6a35e2052c03d095a17c42f781d107e2056c24782ba812f00d432780410a2e1074480897311f6232c005868b0092100439e83fb023e0b7c4f4876b116a212413289ac80cb014c01a864f0082145c20e890112e6241444c88fb11960014032873d07f6047c4a383330ed6088c358406580ae00d432780410a2e107447f897500160124141800d1832074435a80650dc61db438687ab0d5d01a6326844e80cb015c02980350a2e001401f87f705120f840de81e91b060a5a02bc0350c9e010428b841d120225cc482889911f624ac005868b009200ac03f81210e764cec4d18a2b03ee06744f482230fe24cca029c0530da600f42568841105e1cc46fd4053817e00f4256821d0bda082c2f9870d02d100361f98fb2801701240a1800b183232dc75a800d052a3e6c76582e5201900360058eb5196e10fc0a5800d215a3bcc172834e801b050c02b800d006a01040a18053298e24044b987b112121cec034400d80163ad465b8c19006a00340348065030e0fec1cc900080d3002c65b803d006a01040a18053298e23f44398645019a1a4c4f487130e7a0722032c005007e1eac9eb85191dc63ecc1729090801b002c21f80350082050c02994c7120225cc482889911f624ac322802b00fe01a2005c03d006a01040a18053298e23f44398645019a003400590750e261a4c032814b20f21ec47fd406982421cec99d8b6d134628ac0ce8223288205ac7e8406582860a44024400b828601240158065001600ec14580678c223d32005c00d00ca002c420882f007a12b439580530be60daa005c03d006a01040a18053298e23f443988fb10e2033402487130d223d8c056803b0296123c856843113d2002c30c88d080cb00f401a80410286014ca6388fd124e241444c88fb10e20334024802b0e320a4401d827f00ae123c21884c3070203bc0c38096801b0124141802b014a2a3c034814300920a44732803d006a01040a18053298e23f4493890112e623ec48388710c8a0334024803b0296015c2478f6708620644005800d00ce01944f4876b089a0a5c3488cab098102960248283014a01a47a840a5951e00aa034c143007a00d40208053298e23f443980cd0a6d)) (q (ReplayFast.packedGroup 6 0x32fa021c7b1227900e627e80b30c520384165401180a2068c00c81c300863d0c8dd82d905ae47748798c2523a6014c077950700720afc15a90c1006e38b4386872523b2031c8ea88b12ade475c2308010818f19f432a8b251762154c5c880470626561201cc0532a0e010c02891bb0386067404a80c7007246cc17d81670d4e07066868bc3071234aa0b3c05302bf541c71640c7808601448dd82d721e6014c08391d9020a541c16c91dd184a474c0e181a323b60adc71680c700ae2ec2063d1d51162001cab791d680af2c940af958c80a7010c02891bb05b247740e18053039e0afa029c04300a246ec16b81c121e5001e2308645121a123c00389688087070c02881a300320b4c17581671f3a48d40298655184a48a432981c72a0e010c15a90c90cfa38b438e87250e460c0c02b8b25176256345c893430d8a018c0fe4043838e541c02882d302ce0bac91a80530072041c1818e2d23ee309491480430ca63e740e888b1245655bc9168461018e10a20e8c723020a01146278b530aaa154c5c8854701ee4bfca1641c780a20b4c175923500a6070c0e381cf856a19f46e38b7307ee072e4338b0e838f01440b381c1808a371caa293b92afd0626094807880af03bc254922b2ade0184384922c80a70bac02882d3246a059c0e181a300320afc15b806f00ae541c08380951c5a06244328145166e014a0c4ce2d05a6059c1759235184a48a4061873310d2100c2b9405785a6059c0228f9d00ad014e381870105b61bc2028c01905ce0b54176805121de014ca838189038238b443286a7057e041c59b83b683830624029950705aa0b9c0288f3705da43bc17791c9033a0fbc00c80c30382071c3918c25237a072c031809706b5072e39291c30d4219540fe8db10d8a11848e041c78caa1afc35441c181860624029950705aa0b9c0288f3705da43bc0ce83ef00320afc08380ff008a02540468e2d17da1ccc74c882b105203c41348954831306dc029408380920a02029c05316e606741f78ce680af02640cc8195014a035a029c2ed05aa0b9c02890ef0e1e4ee406c405180320144a7595790d8e007405c82cd0106541c0e0805300ae1f3c35382bf056e07140a2810b0de2030403c865d0f3a009a02bc8650fc21b9c1688035008e1c0c16d40538176020c0e08b912a0e014436382cd29d602e417382ed29da43e4abc819d07de006406187cf02360adc59290f700a6062487d87270de2015c3f080490475014e0298dbe8383020ca8380510d8e0b34a75801d18b6070437787e110ba1bb430f86a502660adc03582808383020ca83805129da1b1c176819d07de0b9c61580530dd9020e02886c7059a53ac05c80b72af200640df8083038e030c0e0811b10be1f8437382b700ae072602481fc838f007435382bf056e07140c88144838b006441a813304660d0418241c1837e020c5b980510d8e0b34a7580b929da0bb40ce83ef05ce030cac0811b21fe1ec45aa910283231964608814d832a00c208dc0190d421954391805703f9020e02886c729da0bb4173819d0e1e0fdc44588670dd607ec029c6550cba43fc3d8910280a3070c5c380b3059613f436686291ef2067417382ef038202ec1f781c500a603bca8380d3056a431c0a68013005e0134028828122de47841b2818b071a238444b8887010601841c091e30a1a046c8f7414d85de0b9c8f38b8707de0384075827300f601dc25591e3029a017406d414d821208f48f6848f1baa35bc1c18bf081c30064016828103620cfc07040d381660b2c00c8045011a0a4c06980e080a72e1c0598b8f00a5034e19d802c80a7071c5c380b3059613f431482ef05ce3d840ce8019056a431c02980d3039a062c8b79459009a07640708073032201e2069c09f01a6083c0d693d100e6053204fc013009a54ac1404053970e02cc16584fd0c520bbc1738f610406081410380e100a645bc0c581cd046a027c009800a838f2e1c05982cb09fa18a49dc83f5013e53a41018013056a002c07041c58eaa0714653870e838b0bbc1738f61170e039c1ac82be838706dc0df41c1851a0a9485f91b70072431a0dfcb2716e637320cec19d05ce0b5417782ed23724744a7690f0836f541c3e741a3833a0a6414682a5054e46cc860803923b506768e682d305d60ba490c925b29da447a0cdcb5b1c1d064619f82c90059061ea8490fc82f3082410d811282ef54d4a7e86ae82e305f41a1416d83460d820b5c4ff0d72149a0b4c57929d63c6a0b0c55d0ab220ac419883b107e1cc4056402980520f6a0adc58b03e105660898827027609820a5c5b70b3a31ca045c18b054a022a0a3c7b112120a9c4bf887306a9050ea7c87b512a904f603494f68263097c378412b840e51aa094c3eb02ee00c2092c67b0875048e1858bc281431c9c2454081a4b60d5c95387b10c860d2c927873d174e4a1401b8a0f14860284281850b2546482494e81310102046c9454081806e1ec432182ab0ce24f1411685210102150489d84fb08da161c949407380ee01cc01841218e760672044d19b21be0aac945806101122204444888310e224144b888b912f655ac0e7854123ba048c090848d0ce2437c09e87af0c8a24cc9d983250a06145c28687ab0e1a12c4953929d2532075c3a5856d09a64f1c0b993f08247437c0448889120a048c94285131265) (q (ReplayFast.packedGroup 6 0x97c14180191c5a0edc71680c30e6621a441880ff020a006400380cf043d001e71680c30e6621a4a768c25003250b45c880031712001c0e38d2103820a8a0e3c30705f60b1c917407baa0e004412e825f00320ae471683b701861ccc4158831057a0aaca838c2500ee38b400882bd00f622c4ab7801904be0edc061873310be21a441482b90506071c00181ee838f164c02890dd25424a5c94081c725110a5e14b829f060e0ecc59640e7833a396406040778432541c03b80e71c5a2a5415e40e780ee039c08382bc81cf53b4008825d04be00640738095011a041407f95071c5a0b141db80c30e6620c4434885f018a087e115857081cf01dc15e407b84be56345d88b2500f64d0c3d382c10e0e24ec19b82a080ef086403b82630012004415682ef05aa097c14180ef2a0e0acc716942302121324386824f164a0314067821f09fa0b2c31480e70d9a3df210fd0d12472492c91d821d806e1914761407780ee08666e381ddaa4e247c5b98218839f098c004825f039e03dc01a86f10fb607f20ecc3b70185073e131800905420a041b680a480ef0044a8394ed184a098c00482ad05aa097400c8e2d05661c7c3938101021213240f8801f058a0a8406d807704e609dc039882500ba0bfc0ee80e306ba032411d82c903b208740e7821e859324446d842c58162033c15dc1430189007e13180090032008c00f801705c606a40eb868501e60302159c0112a0e38b41318009055a097412f8019076e0ae406187331056217c06282ab819e08dc0bf800300f1077e00881df22750aa674c8bec854f21941dc82d10f910a9665c8ca3186a33a40cf8cec82a3054413042a3a4a649542309256851b13f4366828c853f2d441dd8b6e853b487490d8461243d0a6607b80f30de10a5e18e83091a020eec68f42959ab6311c68481ab1aa50a46144830b16020e0c595428d8542548c165428b83420752144cb1f16b22e4c5cd819f1679086610c82890612356c1e28c4685132c7c1e28b9a850f437c16c90c884ff48a416c9284833b0eb43f481d0804b067418580248417082c04d4279a3ee0b649044007a3ee47fc90292072406001c900426ba3ee0b5c883425ba1920b5c85b41df84b6077a134cef50ea9099e6bd838317f50996330954884b70bc407a90de84af03ec89b424f8032217c133872c838b53ac36382cd003a02e437881c50dca53ac166801d0172019c77886850501051e39e8146837f1ec488e41b7836e0c741848d1f078a30ea0dbc1bf036d093617782ed1225092e1a683bd06e62f4a109c21305de0bb48964043808644e20fbc1f705aa0bb4885423585b248a4235922c84672ef4008835701020b6491987b1246d020686f8081254908b63938263001200641408629018201240a5940106b9088e401838907060c24678421fa19a433c23490ca843b45ec8bf846922f9026e04d831d0612343a10cc32106162c4c1e28b408427447c178925a84173f0c05d8201982a0bc460e41f7a23e0b5c90c41f1816a116c06d862926fe075a0f7c5dd0bc20c4c64e408981124a920f3c7a70306029412041e597de0c1c5e241dfa1be4a9492d928522764a4c040846d0c8a022c8cd41d9a442486c234921c83af098c0048031044a01e20b5c72f1d8a05ac18f830b1c1234741c18cf083a3006412f8404839f0fbc0c58bec839320cc41487c8838f00dc3228392818b071c0628c5e838f0f041df8c78837f0f0459141b7962a0f145b741a3982e1c3a0cec025064228120a5c65d02961bc20b3c5830475052e373885f019220140e4411b952a38b2073c28100f206b4a7b40038c3e18a43158003053903161e28dc080a30144062402580be19cc15480370c8a009204dcb61060e2cca029c555191d01460a58db6804b080434b8309195d00561218112802301440d180110176059c077809b23ae0094860801529da477402980e7056a50848e9846b02362e445928a0123a9046e04d805100a6005400884fd0d9a18843148f791e8600f2029c11b004b004405d80510136475c0b39507034600547bc84fd020e009431491d91712014c8ea40158022026c56494eb002a014487981672a0e02ec32f8a471ee1039e0db81668137059c0778011017601440d182eb013606745da94ed1ef213f486f86290c421b340df80e7056a50849428653007a2e445928a532515039e27e86cd1ef22ed40738b1c833b026c17482eb02ce541c0088051227604440df819d0e4a0ad462d41bf8136046e0b3950701a70afc3e7409b85d6059ca838011017601440d1809b29da3de427e810725260094314929917124a2c029c48f01a6014a04dc2e905d6059ca83801100a244eca7586c7002a007405b80b9059a06fc04d81c70e3a046a0e3c2eb00a20ba489d8011037e195443b409b98b6026c392823d022506fe00882eb00a20ba489d94eb002a02ec0b39507034644e432387cf056e38b43868b91164a44cc1928971117e197c65e913082cf004402881bf02ce0afc15a867d033a073c0e38ac8839f067433e82eb05d244ec0e3c4fd0c42371c5b983f710ce1aa20cec67d003253ac3638655003a02e416681fd25ea1f941d541678022071c028819d1e8600440b38ac8833b00440ce81c7808a304a0cec05100220bac1748ecd2276059ea7580b70172038660880c7832a066401840538eea) (ReplayFast.packedGroup 6 0x1a9c06186a10af2097400c8bb5016613f416586310d9a180408d8585057204f403b40f587062fd202ec0030022000407a8bbd07de0b541778fbd01ce2dcc353825d00320b1468681410202042426484cb1b6636ec06d8f7100ba089410780f280bb01740188d91035e0ea46dc414185aa000c17780f51f7a00440008bbd01ce2dcc35385790b0a0ae415d8069011103d6073801100020abc35380c30d422dcc001857904ba00645da80b309fa0b2c31886cd0c0203d408dc7290202042401a80db0f52060402e40f5976a161415c873100ee217c03480c481cf000c008800104be057c0738fc30e1e02ec9cd83f707ea07744168867040e1aa433d84ab25de13544fc40e782be008a039cf9d05b240a2021c0a50062036c1bb80730281006e00d922a8007000c021800300021c3c48f83f71546072a001c003002200042bc81112a0e1c9471640038006008c021cb731b8d000e0018c25002200042bc801929da057c35387250d42161415c8025027a010c5c88011000215e401282b90b0a04f4a8382af04ba3dc4151808901b602bc0529411048a070418381c7058e4812044d507002200041578579019e2094150817b01e5010e12e825f016a1b14ac2942d054207f427b86f0804b082410d81148007000c10c4023800e1c3a001c011000215e40af87250d4e0abca83825d05721614a7682d5184a006415d8f71046e209408a80df04c255bc0bd80f305390006008825d000200940018fc3042602ec011808901ce4e6caa283f707ea2dcc6088099105220b44338203040e0b2c03881fb077a12ac02184d525de26ba073c011174e082a044c003002200040118fc30176541c0444093870e15c2011c0110002000c109825f0032008c0ee870f049e06dc14b81ad0a860c044148865077a09343f740238022008c0af84cb0006006401280011f860bb41778eed0216035404a9507012607aca81835704d215ca06ac20d05260392011c0030002008c10940cb81ee1bc2064c1ff04c202f205bc6590299019e183895919fa0dec5e7400380220094000825d04be006400181f700ce371c9cd95272a8a247c1fb83f516e6304454e882b10ce080c0bf83ad03f60a4418483211a51019e00080e7000603240088025055a09ac33981f704ba097c1419507012a38b438680230cbe132406a86450d2e25a498c8067060e0bec6d8910d08da032c241922d18be48c436285cd1959019e6868bc306f609b2011d5071c5a009404a8011055a000412f801909160edc0618bd901e5000e0088025055a53ac00e8003074e55146e340038022009415686c7059a1804a7580b903a202dc011801d2af2097ca8380951c5a1c0c033801129d602e436382cd03a2541c7168019000503ce0e083070551039e0088025055a000412e828300320b5417682192a0e03cc7169119220a07dc386867307de197c88786450d2e25b44b980e7050a0a4c4aa40e7aa0e0aec0f580e706ae0d2c6c8911d22120eec3d8873d0ecd03ce0088025055a1b1c166860129d602e451881d1016e008c00e95790002097c00c9507012a38b438180f300cf042c01886f1030a1e8c03340f382260bf411b885f018900960128dc7000203cc7e180bb004a00441fb83f516e6077415e8213105620a44338203040a092c0fd804305e22e9c0ef40f3804a0004008825d04be00646e3939b2a4e551448f83f707ea2dcc0ee8a9d0dd620ac4338203040e09941d686c503f6096c0fb80bd02fe0a440d180f504ad0096000801104ba541c045802501273f0c05d80111c5a093c0628089974e02061008f70804b0004088801104ba197c045950701de0a0c71680890e1a1324040825b01920354012821d04d62c9404940d5a2620b5c91440c9a2720b5c9194093a2660b5c915408184be0202045cc0f00322af40a881ea81130004a838e2d181e004412f80c5028602060e282bc80f70654052407781660a3201cc83110861cb200dc2d92515000600d80012a0e046c01c4073893e4dfa01cd50701de000403b801104ba097c14180191c5a1cbc1278c07095a508c0808109099600e405882ff06ee036c137937f05c606bc165814100b237dc143827f1b62367c6fc8dff09ba22ca01cc01104be0004a11807704ba006415e8263164a07c4004807300720a1c13f8bbd00f6022416c864b046a022c8bc407b8022097c000942300ee0d5c119808104d208d46fe40018002006e6e38007aa4e0362000c0070212041ca8380ef184a01dc008825d04be0a0c00c8e2d0e1a037c38f87272ade006c10880b105fe0ddc06d81a9012609bc1718059057a2c94139827701c60d740a580c90d861b9407b80d50001007e6da83071a4500063c487a90a06150400090d9250649f48c8803309c90006000929124b24a842348e5e8003000432286710ebe436a00dc0072a0e38b4393871f02120404083801104ba006403d801b057a030400f81d7003a073a03dc007020e0424a838e2d01be1c9c38f84cb0e1a04042568c2500ee004412e8019057a098c00f8b25001200c403981cf054218a4335868504ea012406080cf029603cc11687df2802064c141818505361504281807b0002494c9268147250d01ee92c92a11cbe066c2d4816c8003191434b896912de21c448188cf083a436c0008432800f01ec046809500220ab4a83807704ba)))) (q (q (ReplayFast.packedGroup 6 0x14746428559041a16440a741558026041c28280c3095215c40ce8001076215cc0b5942302a905ae4738e5b02e20d7a0aac15506be04e429f4155817e055428f83150b1a053e52f89a72a3e3832078c11500262ecc15b814b021a098c00480ff020e04140468045000205ac13a80f107b6079c19a8293075e15c441487e90fca2a5c0fe84231d2a15ba0a5c263001203fc082804501aa13f4059817282930f9c06781e9299e15c455982f882670a4c0c0803080a70fa41498031075e20cc3f487e503fa014c3444131879a005a08ac001022a3c8c387411580021bbc4068ea281c7038c16982e922210436086922505a64742086c2eb1ca903ee0e682230fdd03761a283af036a06c4150406b814a036a009c11500d6004c0c780dd10ca0ca439681330e020a9a077c9170135037608a806b0026034e0618b6b1b8d01ae009806b1651031659a80430f623c6a035c11500d621ac00980011f7e0af415f81f507aa04c49bc80810d821b1410384cf095656349a18bb0811303ec16982e9221d021e1d282cc8087010c16982e9223101ae0098dc680d3372c1838d34806737b41838d5680270454009823701be00047a383cd00d200e403585c301ca34bc1a88ba727a21f3c0008d2f06a60d141a8811505060af41348b25006501ae08a80690e5e132c01c801300023d1c06780d103b60424069825106a6083c0c087cf04d215c2034c01300020f6408a8f47046e021c08885c3181e29bc00f8abd09961c9c03480e90182034c1a883450cc24f4437886c30f9e0af41508079027601ac27740878002004c1ec8237022a033c06881db0182189c043834501ba0af413181d7001208540758101276a20ac0304087802604547a380d280c30184399408190d6055c030cb3703190166a7e87ce809302246008438803f082410d810c80270454a7e80130f9d00760d680c1028e0eba009c001022a031415e826304a6007400481ad07aa217c19187330e5a132c40a881110121b9c3728049006a07f404380a30502004c07594f70cbe517c29f8061003d007600082bd018a3efc08a828301de0f1c0d781110b86303c26484cb164a007415f8353174e09a4a368033818600cc39680f310560dca00ec001079e0af47df80c1003a0a0415f814f02621b1c1d7401d80020f3c06082bd078e0fa412980c51f7e0a0c08a801300b2007432f94eb0f060ebc7b887e90fd6051c098814b0bba014431f8b35029202048ef8b170ebd06be0008fbf022a53dc00b81af057e013c1a982a11afa09a405983af01862a6a0d7c3cf1f7e53b415f804f026235f436183ae835b53f41ed41ab905207ca08ac0011c5a0f4c08a41a39e16068a0d3cd551892069c6a841159c5a00041ea83c7022a0ff408ec11d03350456716811507ce090c08885c3181e151c1fe84cc83533764190830b1601068e5a5830919f5066e00083b103360a241848294833700041d8832106162c4c5a08b2d03562cea0bfc17f0f72459a0bfc2d705e2492a08ace2d00022304716817f2a6a030c12183e700020f4c1fe950110563deca7b80170336013c1a2824103ce09841b880b5022a2ec4a82419b817e066a0cec5051ac21c5c38c82d32495066e71683fd00020f4c1e383d507620afc13e82a5061632646198ca1051632920bfc00102fe2304716417f800205fc0278e2d048609441f383d3256a005c06d80c307fa098405a80a5022a1334255958d057a4e0c30f843a830b349c1858e1282ff0afc66a417b987a0c2c63b41738c52075a0b6c36905d638020a8cbe5040e0542084c109020200c20afcbe5181e2af411b81519eea18a403c414f90660e841b9414d87b617842ee85190371052616982e92226445c234910e81f73c3c8de40e3a1ee0b5c8df40c586a20afa045c0c50116039c1aa804112de225c0a4851701c503e607c80fb21620b4c85941478d86050e3f281fc804300842b9414184ce37c208dc4b90a7e153c2b840618a0612e2019c10f00c2392428b803280cb180c0324061821e046c724803305e2193c03040f59aea03d46f54127806e00d2006c00d19850186935926721ae018493c411b821e39248908517023500ce869925d24ce499489080330c81046e890912b216a448c4618060821f43a4178918c81cf448416b921a81c744bc16b9226818b488c16b912a8173488416b9128811743a416b91768113043c21c40878f4a1e840fe4081a1860b4c86740778366164a030c061119e1d7c47e832107d901ce5a38b3080bf13bc09d405d9f9a4394178916e8087471c16b90fe806f155c2b8401b973a2e543cd8b20802300d41d780630f51000e1d180b9024d00060e180e716e6371c073801116e6000c00d8fc301762e9c000808080330794ace8d6c8003004407380010af2006c088872904ba022c607800316e60064062895504920ef440c401b80220004157800300ba01dc13c8579050e017c0398bbd01ce03bc35380c30d422dcc141811b28421ca408484c904fe00dc04388812632010c106819d001e006c147898506ca0d9c17d80f3242e05cc071404381ce004400082af16e6000c03b8bbd02363dc408481012842017403986a70af20974052804301b61b24044411b81ce004400082af0d4e030c5b980030af2097400c85850e6220ac1ba80f328220c340a7826080ef039c0088001055e) (q (ReplayFast.packedGroup 6 0x554415b81f500de15cc04c8503005e1072010c01300461c7c0058dc710d60f9c02d92b5048e00cc0378123040e19740104029aaa2063c156866129f607d41d3820700e200a40ec815680531c7c0104003a9d6000c3638f7501c1006e00080130046002c546802b006601c4014871f0e4e12b436980c100924f94262855301ee00d437887cb0cba002c011800107620314a7d82210472006c1848d391aaa512c6ae40338e4e063c02d86830f921a1c07b83b8805353ac00186c71eea0642010c6f1099e1b14255400d8de221fc36280bc8017008406180130122023404a80230002003454a8105020e03fca7681ab0e6620c4434885f0ae200640d680dd1afa03041d7800b056d0066067862705f1003601080c30026024404a80230002003442f872d0e662024265865f0ae20064014802baaf200aa014c0950e66132c2b8808d006a1e9c04182b6803315cc40a881104a20ab41a8853f0236153427686890475003601080c300260254011800100320034697872f00722dac12a80bb00aa042c08184cb0ae2035401885510b2a00a40a68051030e0bac174916280530064006801300461cbc0108095099615c400980230e5e042c01c8001079a021a006c0190042030c0098091012a008c00086d3005202ec02a94eb000655e43638b9101d23d6424e8571006601dc423882b10d61c9c0508373002601fc00083b1029a518c029805123d21ef41638307001a022a03bc733006a042c01b80308067127411b803300d3049c0184029803200840618013012a008c0008029035a01a4414886b0e4e209c1d7833501e63c6a034c3e901220254399810b0206132426585710c4e04cc14980bd006232b401b93668053006402180210186004c048808d012a008c3868283000208dc5dc80330e6600a4265865f0ae20f9c2b980890a820124281864501c619c4192896912de21c44818258806708dc5dc882b10d21c9c05081130ae608dc31380c104c22e2472d81528053008c11b8bb90032008406180130122023404a80010e66040c265865f0ae2189c2b9802b050a08ac01880bd006e32b49b385cb0051006601080c300260254011800104a20ab41a994fd00661cbc01c8c070e5a12b40858103099615c44238829174e15cc1c380a70176035401881650aa2165403483510032053429f4019802602540108001079a04542cb801880d3004c03f8e8900d2506c0f2401980020ec4033814101ea17ec4a78951123a25dc00c86e100ed029e01080c3004600cc39688290026023400080a701ba06b2053c0330042004c04a80230e5e132c1568571070e030c39688470206042c256803929fa0004128807f07620a14018816501e603f4a0d8ddb1b7500ce011801300020084061866110fe00ca029c50700ce014c0a080f50b6e231a045ce4f19f1014e00083b100ce050407a942512a225dca718b5b1bcd00ce1a2835104a202440468095006606ac399848b01ba21a40d68573046e045428c815880670d143308351055a094404880950216040c26484cb0ae21bc402985730d8a06b41428115019214640be813a805700ac16982d7014d00ae79b82e91d81009e2788a3e8043008c5d98013011a219401082b70246098c00487bf10ca1df43b8877b01960c02010d535004621943d580130122023404a870d05060004128835304d2009c77a81c90da60d4433087990f3a1a0c0a282a705b622c425681070216040c265865f0d8e1b14010802b01ba05342cb85cb037a0a1406481191ee2022c07e80ab1b4236ec7028033127a382a055c001076208bc2fe894f12a224744bb814f00ee21340558d1f1f32375a0a7c30706f633fc0d28cf680ef053ca7180771a3d053e6f488011b2d01de7cc94e31bad008e011815480573bd401087c9167214fc419883f05a200ac3628076822b0a140f64023822a008a091d4050f921e741404115aa6a38b205cc0cf05f1008e0098115004602e404a870f03f64da4a39886302461c3c00083d3078e0d4c387823f07ce004c0ca819b01ca0bc416c817f037e442a091c23f07ce004c0008d2f056e065407281d30746054401840b981721c3c1fe80b903f606a40098c110e1e008c08a800102460ab40a7838303460d140b141559e0a2dda0a7c70f00020f541e983c70596391c0cd41238e1e000469780f1878e0b2a05cc013004602445d98e2d07fa000408a83e704860f1c2b88087068a0d4405c84ad055a0e1c1e983d501e2048a0a5cbad17d22f34613819f185d048e0aa8d2881e30c2c0a781228173090c245801502b213bc13040879a5e0adc5e9818301c9015e07380b90902120c89640558d9a021a011c01300aa0254011405580aa015c00083d51c590156009804500021c3c6c08c1110460f9c4a6805480af0454009808d00ae0944156800106a603c471683e707fa54044158829068a097c1e9814a82ab06140bd8e19033e368a0a5c5710026041409887590295053e009807f030a33cca7f8d2a8297004c02280c3285e1b440fe86890aaa01aa0a4c38319f104c62778551022d03c60098057011a000405982cb02620a8202bc013020e0414046811517660adc0a580f107fa15c402b80010762004c0228107033a14141fe810501fe0524a808847105620a42b880c3095215cc0a7826300120f1c0f382810c3e18ac0aa414f817e) (ReplayFast.packedGroup 6 0x4c400c80b1016a24ec2ca89a71c7e005c52f401981fe0244046813103021564018867b026a1aa432b835e801f00241fe94f9048653ec0018001132a007415a867d0032033c0ed83c901a21bbcab681d7001e040407687770a09006600e80092a02211c1fe94f9048653ec05f801f2ada0064377800e803f00041e380088033052c00c830b17962f445df82290b6e1b74a28401d8012540441483fd048653eca9a80c307ce000c000865b009e0f4c00f8101004200f200dc01d00360c2c61383831b19007600083b1084e008c1c1801c804726940ea8d8a804319ec06d84cd016a12aa00fc00100120f4c027824307ce1614035401d98420c2c5e4401b82922f2a00cc14b06162e7a00bc4271c2207540d089a507062f9a005c67d00f10026716800b0012025411e946101d203ac4ca946d02ba05d2004c003001600040048725047a02542c28025014a50445c1812a8013000c0058095047a1a8400080170032040415a8263013e00246be81888033005c00186a70186002c04a823d0d421cc401294110572161441580a501d6265415a8079013e090200bc0030d4e030c09b80bf0016025411e86a30d4200041288353055e013c1a28351274204fc09593e1127209ec18680b52822157c10b9421095a1ca400b80a30a7e165c0f783cf1f423dc418b8001076200641838cdd034e0df4679401998be273c6c8401783fa1ea402580290359004632a8b0f1546203440480ac8017002c716400f82da04340c580728017000c00086a70016007ca108011046e07a40f181db2a960e6c2b8800f0e4a005c04680ff0062006401b8809008d005e0f4954b03b6078c06780d10b0a04f40b78573005a13bc09d83490a7d003e00186a70002002c00881e92a9615c400f942103c60e6c06780d1046e003c04680ff004e08aa007c0030d4e0004005801103d2552c2b8801f2842078c1cd81db019e034411b86a30d42037c0078017021226540c040178ae615c40018585027a058427780270059004600f800b00061a9c06186a30d4200044d5801d0e4a1c8c00b85710ade552c3a18453035a004414982b8802f1c8c39294f7002e26ac35186a10d4e008c15881ff070e24ec5c4801b2a96114c14c8557022d006ea7b8017135615cc00d8723022e00dc01040238e4a53dc4d5802500460ad200ec0030d4e030c09b857100061a9c06181370016005c4d5801f003a0ac408381ff070e02cc49d810d0a0a019c163401d80061a9c061800b003e0074000402987d200d401f8142803b0ad4131800929ee005c4d586a30d420074101820d057202c406f8729164a03340fe82810f4e02a40ad803f03750076131800929ee0a040c181090e62217c7a781ac8023051c1e7887f003a0cd400840238e461a8c3508023035a08c40b34023828e011c3d38280803f002c00180010af2013c00f84cb2a960914012858503d201aa00fc0010006002c1a8804f06a61a9c061801f0e4a15c42b9802b0045007e000800300161a9c06185790d4200942c282b9003e00a42bc80250572161409e804f00ea08dc9e0893b01b500ae2a694210a7e07a4a1694f717224f02014c8b10d4e15cc2b8804f0d460abc2bc82510d4235f401180250b0a1c540b086c909d601940099381058607f2011c04f1afa50843518351055e15e41a982510d421a9c394802302121b2441f83e91072004c72d80cf26aa06b2011c5730ae2085c01b81810aa200d405a80cf0a7e089c0f7401f8e461a8c3538571003e154c010c04701ee047a00fc6a70ae20abca7687230d460d142bc82510d421b2406680130476033c00e400b8006002c08887250996007c0018f710d4e0abc5d385710ae615041c3850301e63a2405d805701ce321447385191c92043c3278041083a23ec495812124ea0bc4893401f8006002c08887290d4e030c00f80010e4a34bc02a80350176132c60785710a9e1e9c2ca8d2f0176000415a8fc117a6057c03380f5079e05040a68051109a061c175805280270d141a8805f0541002e00186a70186002c09b8003001615e4353857301860ac469780bb172202349e0800100aa3f042b8838700ce006c16389dd0e52042c0818012803720fc1f482170ab2147c09c851d06bd004e12a80d500d1002e00186a705620244392848b00161274074816901e6009c1b7833704c1002e001872502f21a9c15885790d46004c013800300160002009cf1b012603ca005c0550d8e011c18885708007004c0018c0d0006016466a400380260004011800b0006006c01c802a8037002c00080030fe6002c0098003008a00046c080230036030c01480210e6620c4015c04501b2035c0f0807b182100a60058013004600a46e3401b808a3604432801b00c200865d280c1182202bc32c8129011d006e43280451b02063c1a986610f920edc41f8ba5182202bc05b40038006000400583d51b8d000e005802300260004001872f0072006c69780210eaa1cb44158869005606540cc82b701ca0e7c1d1945d02a2031a015c00b002600046088571059e0b2c314839f056e4d0c82a40218e021c6c1b18f750746064200dc0030016008c000835304d2034a001c00b0046371c04080010026002c6e383e70006008c01480210036038a010c0010026002c6e383e70006008c014802100862a3404486450e1a0a0c192896f1206))) (q (ReplayFast.packedGroup 5 0x1c9432a818f03fa2d0c36284a6801b0034007d5510015003600a80030d421a9c00d800b07ce005c003871d0e461c9432a8009031e0ff49bc8205040e15c400682af03f203e400e81fd0622018c06683732b19003600186a700160ff42b880070e464de4103820504061a841f380170e3a1954004818f00020ad4006801903f9003635385710e46195437280f7001a154c007401d8d8a129c43d401b800e000400580030caa51ec1e5887e8033047c2c1401780122c440054007800e00560048b28800f001c004870f07fa0052009cb0d0025005600380090e1e00041e9801380121c3c00083c707aa0472003c0030012001c00985791a5e02ec00b80151df209c404d401780120004aa88c1101e100560038003002615e46978fc10d4e000400c8195032e066477c8017002a0f340724015800615e46978fc1003206640cb81950176000400b80e5079e005200cc009182203ec2b88f4f0595005e04282e905e23d82009c009002655446e34015801200040a680ee8027004c0048f471b8d004e0038009002642e400a81f5039a000c0038d2f017600240fa809b04e235dc02e818b1f81005600186a70ae2001c0098d2f0002015406180091b8e0f9c43580350f4e0f1c5e982b480272e9c00186a700021a8c1a8800b07fa15c42b994fb040e081410180c310d61cc41f382af0d4200240c783d506a6133c009811b0a7e00d4002854d03fa1b2c255401383de177424f8455001f01f4009400780160024003400b9b8e0026001800b001205da005c7cf0013002412194fb2a6a002c00783e7000600042fc801100020d441e38f1e8017003c00483e7000600040268351002a02544ca82b50016064c17f81088017090c1f3941105720984005812f17d5005600495011052211c1fe94f9048653ec007800103c60d1c0018351017e54d406183e70bf2004427e810d0ae24d0c00a80b1016a0ebca31800b056a041c282893b1c7e006c52f401580060024a9a824329f618bc00083e72a0220ac1fe800f06a2005c15a8001068e000c0f1804d0ae24d0c00a401781fe00ec0ff40158302002cac6812d2a521562007c00907fa005c00494f90dde000ca9a80c3001e090c1f385f90c5e00642bc8d2f01763dd406a80150062133409284aa8033090c1f3861a802f53f4004400f801254d4061824307ce000c00780952aa251cc5c2899502564f8413d941100161eb415a86a9009e0082007c00907fa090ca7d953507ce000c007808d01fe15c431780b900060024a9a824329f6003c31785f909fa15e400083e70022041c282801f05620ff42b88387021a0234a808829105653e405f80c30762) (q (ReplayFast.packedGroup 1 0x34004809d002e006c00380030e4a00342bc81f900160f9c38e872300121a9c1fe9379040e15c400a8063000a025c3cf806d29c20d7a00ac6a10e3a) (ReplayFast.packedGroup 0 0x1c0008003000a002438783e707fa004c0084005801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37658 : (runProg 6 (evenMask 217) (s37658,get4 s37658 0) p37658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h86 h87 h88 h90 h92 h100 h102 h108
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37658 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3201,(R Z6472 u92 92),(R u1 Z3 1)⟩,⟨(R u15 Z741 15),Z4116,Z7344,(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5017 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2478,(R (R Z5761 u36 36) u100 100),Z2478,Z2478⟩⟩,⟨⟨Z158,Z3351,Z6646,Z158⟩,⟨(R Z969 u87 87),Z4500,Z7693,(R Z969 u87 87)⟩,⟨Z1941,(R Z5161 u102 102),Z1941,Z1941⟩,⟨(R u113 Z2633 113),Z5964,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z383,Z3637,Z6915,Z383⟩,⟨Z1148,(R Z4736 u87 87),Z1148,Z1148⟩,⟨Z2135,(R Z5443 u87 87),Z2135,Z2135⟩,⟨(R u127 Z2834 127),Z6118,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z556 79),Z3847,Z7079,(R u79 Z556 79)⟩,⟨Z1403,(R Z4875 u102 102),Z1403,Z1403⟩,⟨Z2318,(R Z5620 u102 102),Z2318,Z2318⟩,⟨Z3008,Z6266,Z3008,Z3008⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3229,Z6518,(R u65 Z27 65)⟩,⟨Z758,Z4180,(R Z7430 u92 92),Z758⟩,⟨(R (R Z1759 u100 100) u102 102),Z5048,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2526 113),(R Z5793 u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z194,Z3439,Z6700,Z194⟩,⟨Z985,Z4550,Z7727,Z985⟩,⟨Z2009,(R Z5218 u87 87),Z2009,Z2009⟩,⟨Z2680,Z6002,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z415 1),Z3684,(R Z6972 u92 92),(R u1 Z415 1)⟩,⟨(R u24 (R u22 Z1198 22) 24),Z4766,(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨Z2167,(R (R (R (R Z5464 u36 36) u87 87) u100 100) u102 102),Z2167,Z2167⟩,⟨Z2891,Z6148,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z621 15),Z3878,Z7135,(R u15 Z621 15)⟩,⟨Z1480,Z4908,Z1480,Z1480⟩,⟨Z2353,(R (R Z5668 u36 36) u100 100),Z2353,Z2353⟩,⟨(R u127 Z3057 127),Z6310,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3260 127),Z6556,(R u1 Z44 1)⟩,⟨(R u79 Z791 79),(R (R (R Z4332 u36 36) u87 87) u100 100),Z7471,(R u79 Z791 79)⟩,⟨Z1873,(R Z5094 u87 87),Z1873,Z1873⟩,⟨(R u49 Z2542 49),(R Z5815 u102 102),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z251,Z3498,Z6753,Z251⟩,⟨Z1023,(R Z4600 u102 102),Z7793,Z1023⟩,⟨(R Z2051 u36 36),Z5261,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u113 Z2727 113),Z6042,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z472,Z3735,Z6993,Z472⟩,⟨Z1274,(R Z4812 u87 87),Z1274,Z1274⟩,⟨Z2189,(R Z5484 u87 87),Z2189,Z2189⟩,⟨(R u49 Z2927 49),(R Z6188 u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z684,(R Z3992 u87 87),Z7194,Z684⟩,⟨(R u22 Z1515 22),(R Z4955 u87 87),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2370,(R (R Z5716 u36 36) u100 100),Z2370,Z2370⟩,⟨(R u108 Z3105 108),Z6346,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 Z3293 127),Z6596,(R u1 Z92 1)⟩,⟨(R Z913 u86 86),(R (R Z4432 u36 36) u100 100),(R Z7646 u92 92),(R Z913 u86 86)⟩,⟨Z1925,(R Z5139 u102 102),Z1925,Z1925⟩,⟨(R u113 Z2574 113),Z5879,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3586,Z6859,(R u15 Z308 15)⟩,⟨(R u22 Z1084 22),Z4668,Z7851,(R u22 Z1084 22)⟩,⟨Z2095,(R Z5284 u102 102),Z2095,Z2095⟩,⟨(R u22 Z2773 22),Z6078,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u90 Z504 90),Z3769,Z7021,(R u90 Z504 90)⟩,⟨(R u90 Z1339 90),(R Z4850 u102 102),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u108 Z2274 108),(R Z5589 u102 102),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2976,Z6226,Z2976,Z2976⟩⟩,⟨⟨Z711,Z4040,Z7255,Z711⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4989,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2400 u102 102),Z5740,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3154 127),Z6438,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3212,(R Z6484 u92 92),(R u1 Z7 1)⟩,⟨(R u79 Z745 79),Z4140,Z7351,(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5022 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u108 Z2493 108),(R (R Z5774 u36 36) u100 100),(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R Z165 u36 36),Z3359,Z6660,(R Z165 u36 36)⟩,⟨Z973,(R (R Z4514 u36 36) u100 100),Z7701,Z973⟩,⟨Z1948,Z5166,Z1948,Z1948⟩,⟨Z2645,Z5978,Z2645,Z2645⟩⟩,⟨⟨Z394,Z3644,Z6933,Z394⟩,⟨(R u24 (R u22 Z1185 22) 24),(R Z4742 u102 102),(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨Z2143,(R Z5451 u87 87),Z2143,Z2143⟩,⟨(R u127 Z2849 127),Z6125,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z577,Z3858,(R Z7108 u92 92),Z577⟩,⟨Z1413,Z4886,Z1413,Z1413⟩,⟨Z2331,Z5637,Z2331,Z2331⟩,⟨Z3012,Z6282,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3248 127),Z6526,(R u65 Z31 65)⟩,⟨(R u15 Z762 15),Z4204,Z7434,(R u15 Z762 15)⟩,⟨(R Z1763 u102 102),Z5052,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2530 113),(R Z5798 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3456,Z6708,(R u1 Z207 1)⟩,⟨(R u24 Z989 24),(R (R Z4560 u36 36) u100 100),Z7740,(R u24 Z989 24)⟩,⟨Z2028,(R (R Z5237 u36 36) u100 100),Z2028,Z2028⟩,⟨(R Z2694 u100 100),Z6016,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u1 Z426 1),Z3696,(R Z6978 u92 92),(R u1 Z426 1)⟩,⟨Z1251,(R (R Z4774 u36 36) u100 100),Z1251,Z1251⟩,⟨Z2172,(R (R (R Z5470 u36 36) u87 87) u100 100),Z2172,Z2172⟩,⟨Z2902,Z6160,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z645 79),Z3882,Z7151,(R u79 Z645 79)⟩,⟨Z1495,Z4916,Z1495,Z1495⟩,⟨Z2357,(R Z5679 u102 102),Z2357,Z2357⟩,⟨Z3068,Z6318,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u63 Z3265 63),Z6564,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4340 u87 87),Z7485,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1885,(R Z5100 u87 87),Z1885,Z1885⟩,⟨(R u49 Z2546 49),Z5835,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z265,Z3536,Z6782,Z265⟩,⟨Z1069,(R Z4617 u102 102),Z7802,Z1069⟩,⟨Z2066,Z5265,Z2066,Z2066⟩,⟨(R u113 Z2739 113),(R Z6054 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3741,Z6999,(R Z484 u26 26)⟩,⟨(R u90 Z1321 90),Z4834,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2212 u44 44),(R Z5490 u87 87),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2943 113),Z6196,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z690,Z4003,Z7200,Z690⟩,⟨Z1529,(R Z4961 u87 87),Z1529,Z1529⟩,⟨Z2380,(R Z5720 u102 102),Z2380,Z2380⟩,⟨(R Z3119 u92 92),Z6406,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3298 127),Z6606,(R u1 Z104 1)⟩,⟨Z935,Z4448,(R Z7651 u92 92),Z935⟩,⟨Z1929,Z5144,Z1929,Z1929⟩,⟨Z2593,Z5890,Z2593,Z2593⟩⟩,⟨⟨(R u79 Z328 79),Z3595,(R Z6889 u92 92),(R u79 Z328 79)⟩,⟨(R u24 (R u22 Z1088 22) 24),Z4684,(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z2108,Z5307,Z2108,Z2108⟩,⟨(R Z2800 u102 102),Z6090,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u15 Z518 15),Z3793,Z7036,(R u15 Z518 15)⟩,⟨Z1364,Z4855,Z1364,Z1364⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5597,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R Z2989 u26 26),Z6234,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z717,Z4072,Z7274,Z717⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4999,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5746,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3165 127),Z6446,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3221,(R Z6492 u92 92),(R u1 Z18 1)⟩,⟨(R u79 Z749 79),(R (R Z4152 u36 36) u100 100),Z7382,(R u79 Z749 79)⟩,⟨Z1712,(R Z5028 u102 102),Z1712,Z1712⟩,⟨(R u49 Z2511 49),(R (R Z5782 u36 36) u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z179,Z3412,Z6668,Z179⟩,⟨(R u24 Z977 24),Z4528,Z7709,(R u24 Z977 24)⟩,⟨Z1983,Z5183,Z1983,Z1983⟩,⟨Z2665,Z5986,Z2665,Z2665⟩⟩,⟨⟨(R Z402 u88 88),Z3661,Z6937,(R Z402 u88 88)⟩,⟨(R u24 Z1190 24),Z4750,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2153,(R Z5456 u87 87),Z2153,Z2153⟩,⟨(R u24 Z2866 24),Z6132,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R Z590 u44 44),Z3863,Z7118,(R Z590 u44 44)⟩,⟨(R Z1418 u26 26),Z4897,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2344,(R (R Z5653 u36 36) u100 100),Z2344,Z2344⟩,⟨(R u63 Z3024 63),Z6290,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3252 127),Z6534,(R u1 Z36 1)⟩,⟨(R u15 Z767 15),Z4244,Z7440,(R u15 Z767 15)⟩,⟨(R Z1788 u36 36),Z5056,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2534 113),(R Z5807 u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3463,Z6714,(R u65 Z225 65)⟩,⟨Z1006,(R (R Z4576 u36 36) u100 100),Z7746,Z1006⟩,⟨Z2033,Z5245,Z2033,Z2033⟩,⟨(R Z2699 u100 100),Z6026,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z441 65),Z3704,Z6982,(R u65 Z441 65)⟩,⟨(R Z1259 u26 26),(R (R (R Z4803 u36 36) u87 87) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2176 108),(R (R Z5474 u87 87) u102 102),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z2909 u88 88),Z6168,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z656 79),Z3902,(R Z7176 u92 92),(R u79 Z656 79)⟩,⟨Z1500,Z4920,Z1500,Z1500⟩,⟨Z2361,(R (R (R Z5708 u36 36) u100 100) u102 102),Z2361,Z2361⟩,⟨Z3086,Z6326,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u63 Z3269 63),Z6572,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4352 u87 87),Z7629,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1896,Z5120,Z1896,Z1896⟩,⟨(R u49 Z2550 49),Z5846,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z284,Z3560,Z6791,Z284⟩,⟨(R Z1075 u87 87),Z4632,Z7813,(R Z1075 u87 87)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5271 u36 36) u100 100),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2750,Z6062,Z2750,Z2750⟩⟩,⟨⟨(R u90 Z491 90),Z3759,Z7010,(R u90 Z491 90)⟩,⟨(R u90 Z1331 90),Z4838,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u108 Z2219 108),(R Z5501 u87 87),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u113 Z2953 113),Z6204,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z694,(R (R Z4012 u36 36) u100 100),(R Z7236 u92 92),Z694⟩,⟨Z1536,(R Z4965 u87 87),Z1536,Z1536⟩,⟨Z2387,(R Z5724 u102 102),Z2387,Z2387⟩,⟨(R u63 Z3127 63),Z6414,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3318,Z6620,(R u65 Z118 65)⟩,⟨Z941,Z4468,(R Z7670 u92 92),Z941⟩,⟨Z1933,(R (R Z5149 u36 36) u100 100),Z1933,Z1933⟩,⟨(R u49 Z2597 49),Z5922,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z354,Z3615,(R Z6905 u92 92),Z354⟩,⟨(R u24 (R u22 Z1092 22) 24),Z4704,(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨Z2115,(R Z5432 u87 87),Z2115,Z2115⟩,⟨(R (R Z2804 u86 86) u102 102),Z6098,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z531 15),Z3800,Z7058,(R u15 Z531 15)⟩,⟨(R Z1389 u92 92),(R (R (R Z4859 u36 36) u100 100) u102 102),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5601,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u90 Z2995 90),(R Z6246 u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z721,(R Z4086 u102 102),Z7288,Z721⟩,⟨(R u24 Z1624 24),Z5004,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5752,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3188,(R Z6454 u92 92),Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3225,Z6500,(R u65 Z22 65)⟩,⟨(R u79 Z753 79),Z4168,(R Z7423 u92 92),(R u79 Z753 79)⟩,⟨(R Z1734 u36 36),Z5037,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2518 49),(R (R Z5787 u36 36) u100 100),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3420,Z6692,(R Z189 u100 100)⟩,⟨(R u24 Z981 24),Z4538,Z7716,(R u24 Z981 24)⟩,⟨Z2001,(R Z5210 u87 87),Z2001,Z2001⟩,⟨(R Z2671 u36 36),Z5994,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z406,Z3672,Z6943,Z406⟩,⟨(R u24 (R u22 Z1194 22) 24),(R Z4759 u102 102),(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨(R u108 Z2163 108),(R Z5460 u87 87),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u24 Z2878 24),Z6140,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u108 Z609 108),Z3873,Z7124,(R u108 Z609 108)⟩,⟨Z1453,Z4901,Z1453,Z1453⟩,⟨Z2349,Z5659,Z2349,Z2349⟩,⟨(R u127 Z3049 127),(R Z6302 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3256 127),Z6544,(R u1 Z40 1)⟩,⟨(R u79 Z787 79),(R Z4324 u87 87),Z7451,(R u79 Z787 79)⟩,⟨(R Z1814 u100 100),(R Z5090 u87 87),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2538 113),(R Z5811 u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3489,Z6729,(R u65 Z237 65)⟩,⟨(R Z1019 u88 88),(R (R Z4588 u36 36) u100 100),Z7758,(R Z1019 u88 88)⟩,⟨Z2040,Z5255,Z2040,Z2040⟩,⟨(R u49 Z2712 49),Z6034,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3719,Z6989,(R u65 Z452 65)⟩,⟨(R u90 Z1265 90),(R Z4808 u87 87),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2180,(R (R Z5479 u87 87) u102 102),Z2180,Z2180⟩,⟨(R u49 Z2917 49),Z6176,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z660 79),Z3976,(R Z7190 u92 92),(R u79 Z660 79)⟩,⟨(R u22 Z1508 22),Z4934,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2365,(R (R Z5712 u36 36) u100 100),Z2365,Z2365⟩,⟨(R Z3095 u44 44),Z6338,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z3273 63),Z6586,Z88⟩,⟨Z864,(R Z4362 u87 87),(R Z7640 u92 92),Z864⟩,⟨(R Z1919 u102 102),(R Z5129 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2570 113),Z5869,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3578,Z6829,(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1080 22) 24),Z4652,Z7832,(R u24 (R u22 Z1080 22) 24)⟩,⟨Z2083,(R Z5277 u102 102),Z2083,Z2083⟩,⟨Z2761,Z6070,Z2761,Z2761⟩⟩,⟨⟨(R u90 Z497 90),Z3763,Z7016,(R u90 Z497 90)⟩,⟨(R (R u90 Z1335 90) u92 92),Z4846,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2241,(R Z5506 u87 87),Z2241,Z2241⟩,⟨Z2961,Z6218,Z2961,Z2961⟩⟩,⟨⟨Z702,Z4028,Z7241,Z702⟩,⟨(R u90 Z1545 90),Z4984,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2396 u102 102),Z5735,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3140 63),Z6426,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3325,Z6628,(R u65 Z129 65)⟩,⟨(R Z964 u87 87),(R Z4480 u102 102),(R Z7685 u92 92),(R Z964 u87 87)⟩,⟨Z1937,(R (R Z5156 u36 36) u100 100),Z1937,Z1937⟩,⟨(R u113 Z2622 113),Z5956,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3620,Z6909,(R u24 Z369 24)⟩,⟨(R u22 Z1096 22),Z4720,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2130,(R Z5439 u87 87),Z2130,Z2130⟩,⟨(R u63 Z2815 63),Z6106,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z545 79),Z3829,Z7071,(R u79 Z545 79)⟩,⟨Z1399,(R Z4868 u102 102),Z1399,Z1399⟩,⟨Z2302,Z5606,Z2302,Z2302⟩,⟨Z3002,Z6254,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z727 15),Z4098,(R Z7332 u92 92),(R u15 Z727 15)⟩,⟨(R Z1655 u92 92),Z5010,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2470,(R (R (R Z5757 u36 36) u100 100) u102 102),Z2470,Z2470⟩,⟨Z3196,(R Z6462 u92 92),Z3196,Z3196⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3203,(R Z6478 u92 92),(R u1 Z4 1)⟩,⟨(R u79 Z742 79),Z4120,Z7345,(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5018 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2479 u44 44),(R (R Z5762 u36 36) u100 100),(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨Z162,Z3352,Z6648,Z162⟩,⟨Z970,Z4504,Z7694,Z970⟩,⟨Z1942,(R Z5162 u102 102),Z1942,Z1942⟩,⟨(R u113 Z2634 113),Z5966,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z386,Z3639,Z6916,Z386⟩,⟨Z1155,Z4738,Z1155,Z1155⟩,⟨Z2136,(R (R (R Z5444 u36 36) u87 87) u100 100),Z2136,Z2136⟩,⟨(R u127 Z2837 127),Z6120,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z557 79),Z3848,Z7080,(R u79 Z557 79)⟩,⟨Z1404,Z4879,Z1404,Z1404⟩,⟨Z2319,(R Z5622 u102 102),Z2319,Z2319⟩,⟨(R u90 Z3009 90),Z6268,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3233 63),Z6520,(R u65 Z28 65)⟩,⟨(R u15 Z759 15),Z4184,(R Z7431 u92 92),(R u15 Z759 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5049,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2527 113),(R Z5795 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3451,Z6702,(R u1 Z200 1)⟩,⟨Z986,Z4552,Z7728,Z986⟩,⟨Z2024,(R Z5219 u87 87),Z2024,Z2024⟩,⟨Z2686,Z6006,Z2686,Z2686⟩⟩,⟨⟨(R u1 Z421 1),Z3686,(R Z6973 u92 92),(R u1 Z421 1)⟩,⟨(R u24 Z1200 24),Z4767,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2168,(R (R (R Z5466 u36 36) u87 87) u100 100),Z2168,Z2168⟩,⟨Z2896,Z6154,Z2896,Z2896⟩⟩,⟨⟨(R u15 Z622 15),Z3879,Z7146,(R u15 Z622 15)⟩,⟨Z1481,Z4910,Z1481,Z1481⟩,⟨Z2354,(R (R Z5669 u36 36) u100 100),Z2354,Z2354⟩,⟨(R u127 Z3061 127),Z6312,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3261 127),Z6558,(R u1 Z45 1)⟩,⟨(R u79 Z792 79),(R (R Z4334 u87 87) u102 102),Z7472,(R u79 Z792 79)⟩,⟨Z1874,(R Z5097 u87 87),Z1874,Z1874⟩,⟨(R u49 Z2543 49),(R Z5816 u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3500,Z6760,(R u22 Z261 22)⟩,⟨(R u22 Z1025 22),(R Z4604 u102 102),Z7797,(R u22 Z1025 22)⟩,⟨(R Z2053 u36 36),Z5262,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u113 Z2731 113),Z6044,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z481,Z3737,Z6994,Z481⟩,⟨Z1287,Z4826,Z1287,Z1287⟩,⟨Z2203,(R Z5486 u87 87),Z2203,Z2203⟩,⟨(R u49 Z2930 49),Z6190,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z686,Z4000,Z7195,Z686⟩,⟨Z1516,(R (R (R Z4956 u36 36) u87 87) u100 100),Z1516,Z1516⟩,⟨Z2375,(R Z5717 u102 102),Z2375,Z2375⟩,⟨(R u108 Z3109 108),Z6348,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u127 Z3294 127),Z6598,(R u1 Z100 1)⟩,⟨Z917,(R Z4436 u102 102),(R Z7648 u92 92),Z917⟩,⟨Z1926,Z5140,Z1926,Z1926⟩,⟨(R u113 Z2575 113),Z5882,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3587,Z6880,(R u15 Z309 15)⟩,⟨(R u22 Z1085 22),Z4672,Z7852,(R u22 Z1085 22)⟩,⟨Z2096,Z5295,Z2096,Z2096⟩,⟨Z2774,Z6080,Z2774,Z2774⟩⟩,⟨⟨Z507,Z3771,Z7032,Z507⟩,⟨(R (R u90 Z1340 90) u92 92),Z4851,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R u108 Z2275 108),Z5591,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z2977,Z6228,Z2977,Z2977⟩⟩,⟨⟨Z714,Z4046,Z7263,Z714⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4990,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2401,Z5743,Z2401,Z2401⟩,⟨(R u127 Z3162 127),Z6440,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3217,(R Z6486 u92 92),(R u1 Z8 1)⟩,⟨(R u79 Z746 79),Z4144,Z7356,(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5024 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u108 Z2498 108),(R (R Z5779 u36 36) u100 100),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R Z167 u36 36),Z3370,Z6662,(R Z167 u36 36)⟩,⟨Z974,(R (R Z4516 u36 36) u100 100),Z7703,Z974⟩,⟨Z1950,Z5173,Z1950,Z1950⟩,⟨Z2647,Z5980,Z2647,Z2647⟩⟩,⟨⟨Z397,Z3647,(R Z6934 u92 92),Z397⟩,⟨(R u24 (R u22 Z1186 22) 24),Z4747,(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨Z2144,(R Z5452 u87 87),Z2144,Z2144⟩,⟨(R Z2855 u87 87),Z6126,(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨Z579,Z3859,(R Z7112 u92 92),Z579⟩,⟨Z1414,Z4888,Z1414,Z1414⟩,⟨Z2340,Z5646,Z2340,Z2340⟩,⟨Z3018,Z6284,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3249 127),Z6528,(R u65 Z32 65)⟩,⟨(R u15 Z763 15),Z4212,Z7435,(R u15 Z763 15)⟩,⟨Z1782,Z5053,Z1782,Z1782⟩,⟨(R u113 Z2531 113),(R Z5799 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3458,Z6710,(R u1 Z213 1)⟩,⟨Z990,(R (R Z4564 u36 36) u100 100),Z7741,Z990⟩,⟨Z2029,(R Z5238 u102 102),Z2029,Z2029⟩,⟨Z2695,Z6018,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z434 65),Z3697,(R Z6979 u92 92),(R u65 Z434 65)⟩,⟨Z1254,(R Z4800 u87 87),Z1254,Z1254⟩,⟨(R u108 Z2173 108),(R (R (R Z5471 u36 36) u87 87) u100 100),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2906,Z6162,Z2906,Z2906⟩⟩,⟨⟨(R u79 Z646 79),Z3883,Z7159,(R u79 Z646 79)⟩,⟨Z1496,Z4917,Z1496,Z1496⟩,⟨Z2358,Z5701,Z2358,Z2358⟩,⟨Z3071,Z6320,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u63 Z3266 63),Z6566,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4342 u87 87),Z7486,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1887,Z5115,Z1887,Z1887⟩,⟨(R u49 Z2547 49),Z5837,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u22 Z267 22),Z3553,Z6783,(R u22 Z267 22)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z4620 u102 102),Z7804,(R (R Z1070 u86 86) u87 87)⟩,⟨Z2076,Z5266,Z2076,Z2076⟩,⟨(R u113 Z2743 113),(R Z6056 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z485 u26 26),Z3746,Z7000,(R Z485 u26 26)⟩,⟨(R u90 Z1322 90),Z4835,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2214 u44 44),(R Z5492 u87 87),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u113 Z2946 113),Z6198,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z691,Z4004,Z7201,Z691⟩,⟨Z1530,(R Z4962 u87 87),Z1530,Z1530⟩,⟨Z2381,(R Z5721 u102 102),Z2381,Z2381⟩,⟨Z3124,Z6408,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 Z3299 127),Z6608,(R u65 Z115 65)⟩,⟨Z938,Z4452,(R Z7658 u92 92),Z938⟩,⟨Z1930,Z5146,Z1930,Z1930⟩,⟨Z2594,(R Z5907 u92 92),Z2594,Z2594⟩⟩,⟨⟨(R u79 Z331 79),Z3596,Z6891,(R u79 Z331 79)⟩,⟨(R u24 (R u22 Z1089 22) 24),Z4692,(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z2110,Z5310,Z2110,Z2110⟩,⟨(R Z2801 u86 86),Z6092,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z519 15),Z3794,Z7038,(R u15 Z519 15)⟩,⟨Z1366,Z4856,Z1366,Z1366⟩,⟨(R u108 (R Z2290 u100 100) 108),(R (R Z5598 u36 36) u100 100),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R Z2990 u26 26),Z6236,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z718,Z4076,Z7275,Z718⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5000,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5748,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3166 127),Z6448,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3222,Z6494,(R u65 Z19 65)⟩,⟨(R u79 Z750 79),(R Z4156 u102 102),Z7387,(R u79 Z750 79)⟩,⟨Z1729,Z5029,Z1729,Z1729⟩,⟨(R u49 Z2512 49),(R (R Z5783 u36 36) u100 100),(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨Z181,Z3413,Z6670,Z181⟩,⟨Z978,Z4531,Z7710,Z978⟩,⟨Z1989,Z5186,Z1989,Z1989⟩,⟨(R Z2668 u36 36),Z5988,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R Z403 u88 88),Z3665,Z6938,(R Z403 u88 88)⟩,⟨(R u24 Z1191 24),(R Z4753 u87 87),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2154,(R Z5457 u87 87),Z2154,Z2154⟩,⟨Z2871,Z6134,Z2871,Z2871⟩⟩,⟨⟨(R u108 Z595 108),Z3864,Z7119,(R u108 Z595 108)⟩,⟨(R Z1420 u26 26),Z4898,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2345,(R Z5654 u102 102),Z2345,Z2345⟩,⟨(R u63 Z3025 63),Z6292,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3253 127),Z6536,(R u1 Z37 1)⟩,⟨(R u15 Z768 15),Z4248,Z7441,(R u15 Z768 15)⟩,⟨(R Z1789 u36 36),(R Z5058 u87 87),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2535 113),(R Z5808 u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3465,Z6716,(R u65 Z226 65)⟩,⟨Z1012,(R (R Z4578 u36 36) u100 100),Z7747,Z1012⟩,⟨Z2034,Z5247,Z2034,Z2034⟩,⟨Z2700,Z6028,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z447 65),Z3706,Z6983,(R u65 Z447 65)⟩,⟨(R Z1260 u26 26),(R (R Z4804 u87 87) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2177 108),(R (R Z5476 u87 87) u102 102),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z2910 u88 88),Z6170,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z657 79),Z3922,Z7177,(R u79 Z657 79)⟩,⟨(R u22 Z1502 22),Z4924,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2362,(R (R Z5709 u36 36) u100 100),Z2362,Z2362⟩,⟨(R Z3092 u44 44),Z6328,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z3270 63),Z6576,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4354 u87 87),(R Z7633 u92 92),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,Z5125,Z1897,Z1897⟩,⟨(R u49 Z2551 49),Z5853,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3561,(R Z6819 u92 92),(R Z294 u86 86)⟩,⟨(R u24 (R u22 Z1077 22) 24),Z4636,Z7814,(R u24 (R u22 Z1077 22) 24)⟩,⟨(R Z2080 u102 102),(R (R Z5273 u36 36) u100 100),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2753,Z6064,Z2753,Z2753⟩⟩,⟨⟨Z492,Z3760,Z7012,Z492⟩,⟨(R u90 Z1332 90),(R Z4840 u102 102),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u108 Z2223 108),(R Z5503 u87 87),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u113 Z2955 113),Z6206,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z695,(R Z4016 u102 102),Z7238,Z695⟩,⟨(R u90 Z1538 90),Z4979,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2390,Z5728,Z2390,Z2390⟩,⟨(R u63 Z3128 63),Z6416,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3320,Z6622,(R u65 Z126 65)⟩,⟨Z951,Z4470,(R Z7671 u92 92),Z951⟩,⟨Z1934,(R (R Z5152 u36 36) u100 100),Z1934,Z1934⟩,⟨(R u49 Z2598 49),Z5930,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z364,Z3616,Z6906,Z364⟩,⟨(R u22 Z1093 22),Z4708,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2121,(R (R (R Z5433 u36 36) u87 87) u100 100),Z2121,Z2121⟩,⟨(R (R Z2805 u86 86) u102 102),Z6100,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z539 79),Z3809,Z7062,(R u79 Z539 79)⟩,⟨(R Z1390 u92 92),(R (R Z4860 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z5603,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z2997,(R Z6248 u92 92),Z2997,Z2997⟩⟩,⟨⟨Z722,(R Z4088 u102 102),Z7290,Z722⟩,⟨Z1629,Z5007,Z1629,Z1629⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z5753 u36 36) u100 100) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3189,(R Z6456 u92 92),Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3226,Z6504,(R u65 Z23 65)⟩,⟨(R u79 Z754 79),Z4172,(R Z7424 u92 92),(R u79 Z754 79)⟩,⟨(R Z1735 u36 36),Z5038,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2520 49),(R Z5789 u102 102),(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨(R Z191 u100 100),Z3432,Z6694,(R Z191 u100 100)⟩,⟨(R u24 Z982 24),Z4540,Z7719,(R u24 Z982 24)⟩,⟨Z2002,(R Z5211 u87 87),Z2002,Z2002⟩,⟨(R Z2672 u36 36),Z5996,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u1 Z408 1),Z3675,Z6944,(R u1 Z408 1)⟩,⟨(R u24 (R u22 Z1195 22) 24),Z4760,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨(R u108 Z2164 108),(R Z5461 u87 87),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2880,Z6142,Z2880,Z2880⟩⟩,⟨⟨(R Z612 u92 92),Z3874,Z7126,(R Z612 u92 92)⟩,⟨Z1470,Z4902,Z1470,Z1470⟩,⟨Z2350,Z5661,Z2350,Z2350⟩,⟨(R u127 Z3050 127),(R Z6304 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3257 127),Z6546,(R u1 Z41 1)⟩,⟨(R u79 Z788 79),(R Z4326 u87 87),Z7459,(R u79 Z788 79)⟩,⟨(R Z1815 u100 100),(R Z5091 u87 87),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2539 113),(R Z5812 u102 102),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3493,Z6731,(R u65 Z239 65)⟩,⟨(R Z1020 u92 92),(R Z4592 u102 102),Z7764,(R Z1020 u92 92)⟩,⟨Z2044,(R (R Z5258 u36 36) u100 100),Z2044,Z2044⟩,⟨(R u49 Z2717 49),Z6036,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z455,Z3722,Z6990,Z455⟩,⟨(R u90 Z1267 90),(R Z4809 u87 87),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2181,(R (R Z5480 u87 87) u102 102),Z2181,Z2181⟩,⟨(R u49 Z2920 49),Z6182,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z669,Z3978,Z7191,Z669⟩,⟨(R u22 Z1509 22),Z4935,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2366,(R (R Z5713 u36 36) u100 100),Z2366,Z2366⟩,⟨(R Z3096 u44 44),Z6340,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u63 Z3274 63),Z6588,(R u1 Z89 1)⟩,⟨(R Z888 u26 26),(R Z4364 u87 87),(R Z7641 u92 92),(R Z888 u26 26)⟩,⟨(R Z1920 u102 102),Z5136,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2571 113),Z5870,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3579,Z6830,(R (R Z298 u86 86) u102 102)⟩,⟨(R u22 Z1081 22),Z4656,Z7838,(R u22 Z1081 22)⟩,⟨Z2084,(R Z5280 u102 102),Z2084,Z2084⟩,⟨Z2767,Z6072,Z2767,Z2767⟩⟩,⟨⟨Z498,Z3764,Z7018,Z498⟩,⟨(R (R u90 Z1336 90) u92 92),Z4847,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R u108 Z2269 108),(R Z5507 u87 87),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2965,Z6220,Z2965,Z2965⟩⟩,⟨⟨Z705,Z4032,Z7245,Z705⟩,⟨(R Z1550 u86 86),Z4986,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2397,Z5736,Z2397,Z2397⟩,⟨(R u127 Z3151 127),Z6428,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3326,Z6630,(R u65 Z130 65)⟩,⟨(R Z965 u87 87),Z4484,(R Z7687 u92 92),(R Z965 u87 87)⟩,⟨Z1938,(R Z5157 u102 102),Z1938,Z1938⟩,⟨(R u113 Z2623 113),Z5958,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3632,Z6910,(R u24 Z372 24)⟩,⟨(R u24 Z1130 24),Z4724,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2131,(R Z5440 u87 87),Z2131,Z2131⟩,⟨(R u63 Z2820 63),Z6108,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z550 79),Z3830,Z7072,(R u79 Z550 79)⟩,⟨Z1400,(R Z4872 u102 102),Z1400,Z1400⟩,⟨Z2303,Z5607,Z2303,Z2303⟩,⟨(R u90 Z3004 90),Z6256,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z728 15),Z4100,(R Z7340 u92 92),(R u15 Z728 15)⟩,⟨(R Z1656 u88 88),Z5011,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2475 u44 44),(R (R (R Z5758 u36 36) u100 100) u102 102),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3197,(R Z6464 u92 92),Z3197,Z3197⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3208,(R Z6480 u92 92),(R u1 Z5 1)⟩,⟨(R u79 Z743 79),(R Z4130 u87 87),Z7346,(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5020 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u108 Z2491 108),(R (R Z5764 u36 36) u100 100),(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R Z163 u36 36),Z3355,Z6652,(R Z163 u36 36)⟩,⟨(R u24 Z971 24),Z4508,Z7695,(R u24 Z971 24)⟩,⟨Z1943,(R Z5163 u102 102),Z1943,Z1943⟩,⟨(R u113 Z2635 113),Z5968,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z390,Z3641,Z6917,Z390⟩,⟨(R u24 (R u22 Z1183 22) 24),Z4739,(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨Z2141,(R Z5446 u87 87),Z2141,Z2141⟩,⟨(R u127 Z2840 127),(R Z6122 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z562,Z3849,Z7081,Z562⟩,⟨Z1411,Z4881,Z1411,Z1411⟩,⟨Z2321,(R Z5623 u102 102),Z2321,Z2321⟩,⟨(R u90 Z3010 90),Z6272,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3237 63),Z6522,(R u65 Z29 65)⟩,⟨(R u15 Z760 15),Z4188,(R Z7432 u92 92),(R u15 Z760 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5050,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2528 113),(R Z5796 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3452,Z6704,(R u1 Z201 1)⟩,⟨(R u24 Z987 24),(R (R (R Z4553 u36 36) u100 100) u102 102),Z7730,(R u24 Z987 24)⟩,⟨Z2025,(R Z5221 u87 87),Z2025,Z2025⟩,⟨Z2688,Z6008,Z2688,Z2688⟩⟩,⟨⟨(R u1 Z423 1),Z3688,(R Z6974 u92 92),(R u1 Z423 1)⟩,⟨(R u24 Z1202 24),(R Z4769 u87 87),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2169,(R (R (R Z5468 u36 36) u87 87) u100 100),Z2169,Z2169⟩,⟨Z2897,Z6156,Z2897,Z2897⟩⟩,⟨⟨(R u15 Z632 15),Z3880,Z7148,(R u15 Z632 15)⟩,⟨Z1482,(R Z4912 u102 102),Z1482,Z1482⟩,⟨Z2355,(R Z5675 u102 102),Z2355,Z2355⟩,⟨(R u127 Z3062 127),Z6314,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3263 127),Z6560,(R u65 Z62 65)⟩,⟨(R u79 Z793 79),(R (R Z4336 u87 87) u102 102),Z7473,(R u79 Z793 79)⟩,⟨Z1875,(R Z5098 u87 87),Z1875,Z1875⟩,⟨(R u49 Z2544 49),Z5824,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z262,Z3505,Z6761,Z262⟩,⟨Z1037,(R Z4608 u102 102),Z7799,Z1037⟩,⟨Z2064,Z5263,Z2064,Z2064⟩,⟨(R u113 Z2732 113),Z6050,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3738,Z6995,(R Z482 u26 26)⟩,⟨(R u90 Z1319 90),Z4827,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2204,(R Z5487 u87 87),Z2204,Z2204⟩,⟨(R u49 Z2932 49),Z6192,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z688,Z4001,Z7198,Z688⟩,⟨(R u22 Z1520 22),(R (R Z4957 u87 87) u102 102),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2377,(R Z5718 u102 102),Z2377,Z2377⟩,⟨(R u108 Z3111 108),(R Z6402 u92 92),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u127 Z3295 127),Z6600,(R u1 Z101 1)⟩,⟨Z926,Z4440,(R Z7649 u92 92),Z926⟩,⟨Z1927,Z5141,Z1927,Z1927⟩,⟨(R u113 Z2576 113),Z5886,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3589,Z6884,(R u15 Z315 15)⟩,⟨(R u22 Z1086 22),Z4676,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2104,Z5296,Z2104,Z2104⟩,⟨Z2781,Z6086,Z2781,Z2781⟩⟩,⟨⟨Z512,Z3773,Z7033,Z512⟩,⟨Z1341,Z4852,Z1341,Z1341⟩,⟨(R u108 Z2281 108),Z5593,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z2986,Z6230,Z2986,Z2986⟩⟩,⟨⟨Z715,Z4048,Z7268,Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4991,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5744,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3163 127),Z6442,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3218,(R Z6488 u92 92),(R u1 Z9 1)⟩,⟨(R u79 Z747 79),Z4146,Z7361,(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5025 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2504,(R (R Z5780 u36 36) u100 100),Z2504,Z2504⟩⟩,⟨⟨Z173,Z3380,Z6664,Z173⟩,⟨(R u24 Z975 24),(R Z4520 u102 102),Z7706,(R u24 Z975 24)⟩,⟨Z1977,Z5174,Z1977,Z1977⟩,⟨Z2652,(R Z5982 u92 92),Z2652,Z2652⟩⟩,⟨⟨(R Z400 u88 88),Z3649,Z6935,(R Z400 u88 88)⟩,⟨(R u24 Z1187 24),Z4748,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2145,(R (R (R Z5454 u36 36) u87 87) u100 100),Z2145,Z2145⟩,⟨Z2859,Z6128,Z2859,Z2859⟩⟩,⟨⟨(R Z587 u44 44),Z3860,(R Z7116 u92 92),(R Z587 u44 44)⟩,⟨(R Z1415 u26 26),Z4891,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2342,Z5647,Z2342,Z2342⟩,⟨(R u63 Z3019 63),Z6286,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3250 127),Z6530,(R u65 Z34 65)⟩,⟨(R u15 Z764 15),(R (R Z4213 u36 36) u100 100),Z7436,(R u15 Z764 15)⟩,⟨Z1783,Z5054,Z1783,Z1783⟩,⟨(R u113 Z2532 113),(R Z5800 u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z218,Z3460,Z6712,Z218⟩,⟨Z999,(R (R Z4568 u36 36) u100 100),Z7742,Z999⟩,⟨Z2030,Z5240,Z2030,Z2030⟩,⟨(R Z2697 u100 100),Z6022,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z437 65),Z3701,(R Z6980 u92 92),(R u65 Z437 65)⟩,⟨(R Z1256 u26 26),(R Z4801 u87 87),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2174 108),(R (R (R Z5472 u36 36) u87 87) u100 100),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z2907 u88 88),Z6164,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z647 79),Z3885,Z7168,(R u79 Z647 79)⟩,⟨Z1497,Z4918,Z1497,Z1497⟩,⟨Z2359,Z5704,Z2359,Z2359⟩,⟨Z3073,Z6322,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u63 Z3267 63),Z6568,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4344 u87 87),Z7578,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1893,Z5116,Z1893,Z1893⟩,⟨(R u49 Z2548 49),Z5843,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z269,Z3555,Z6785,Z269⟩,⟨(R (R Z1071 u86 86) u87 87),Z4624,Z7806,(R (R Z1071 u86 86) u87 87)⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R (R Z5268 u36 36) u100 100) u102 102),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u113 Z2744 113),Z6058,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z486,Z3756,Z7008,Z486⟩,⟨(R u90 Z1323 90),Z4836,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u108 Z2217 108),(R Z5494 u87 87),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u113 Z2947 113),Z6200,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z692,Z4006,(R Z7227 u92 92),Z692⟩,⟨(R u90 Z1532 90),(R Z4963 u87 87),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2384,(R Z5722 u102 102),Z2384,Z2384⟩,⟨(R u63 Z3125 63),Z6410,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3300 127),Z6616,(R u65 Z116 65)⟩,⟨Z939,Z4456,(R Z7663 u92 92),Z939⟩,⟨Z1931,Z5147,Z1931,Z1931⟩,⟨(R u49 Z2595 49),Z5914,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3613,Z6899,(R u79 Z335 79)⟩,⟨(R u24 (R u22 Z1090 22) 24),Z4696,(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z2112,Z5311,Z2112,Z2112⟩,⟨(R (R Z2802 u86 86) u102 102),Z6094,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z524 15),Z3797,Z7049,(R u15 Z524 15)⟩,⟨Z1387,Z4857,Z1387,Z1387⟩,⟨(R u108 Z2291 108),(R Z5599 u102 102),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R Z2991 u26 26),Z6242,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z719,Z4080,Z7276,Z719⟩,⟨Z1606,(R (R Z5002 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5749,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3177,(R Z6450 u92 92),Z3177,Z3177⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3223,Z6496,(R u65 Z20 65)⟩,⟨(R u79 Z751 79),Z4160,Z7394,(R u79 Z751 79)⟩,⟨Z1730,Z5033,Z1730,Z1730⟩,⟨(R u49 Z2514 49),(R (R Z5785 u36 36) u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z184,Z3417,Z6672,Z184⟩,⟨Z979,Z4534,Z7711,Z979⟩,⟨Z1990,Z5188,Z1990,Z1990⟩,⟨Z2669,Z5990,Z2669,Z2669⟩⟩,⟨⟨(R Z404 u88 88),Z3666,Z6939,(R Z404 u88 88)⟩,⟨(R u24 Z1192 24),Z4757,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2155,(R Z5458 u87 87),Z2155,Z2155⟩,⟨(R u24 Z2872 24),Z6136,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u108 Z600 108),Z3866,Z7120,(R u108 Z600 108)⟩,⟨Z1447,Z4899,Z1447,Z1447⟩,⟨Z2347,Z5656,Z2347,Z2347⟩,⟨(R u63 Z3037 63),Z6298,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3254 127),Z6540,(R u1 Z38 1)⟩,⟨(R u79 Z785 79),(R Z4320 u87 87),Z7442,(R u79 Z785 79)⟩,⟨(R Z1812 u100 100),Z5070,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2536 113),(R Z5809 u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3467,(R Z6719 u92 92),(R u65 Z227 65)⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R Z4580 u36 36) u100 100),Z7752,(R (R Z1017 u88 88) u92 92)⟩,⟨Z2038,(R (R Z5248 u36 36) u100 100),Z2038,Z2038⟩,⟨(R u49 Z2706 49),Z6030,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3716,Z6984,(R u65 Z449 65)⟩,⟨(R u90 Z1262 90),(R Z4805 u87 87),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2178 108),(R (R Z5477 u87 87) u102 102),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z2911 u88 88),Z6172,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z3934 u36 36) u100 100),Z7185,(R u79 Z658 79)⟩,⟨Z1503,Z4926,Z1503,Z1503⟩,⟨Z2363,(R (R Z5710 u36 36) u100 100),Z2363,Z2363⟩,⟨Z3093,Z6334,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z3271 63),Z6578,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4356 u87 87),(R Z7635 u92 92),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1912,Z5127,Z1912,Z1912⟩,⟨(R u113 Z2568 113),Z5867,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3572,(R Z6826 u92 92),(R Z295 u102 102)⟩,⟨(R u24 (R u22 Z1078 22) 24),Z4640,Z7817,(R u24 (R u22 Z1078 22) 24)⟩,⟨(R Z2081 u100 100),(R (R Z5274 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2756,Z6066,Z2756,Z2756⟩⟩,⟨⟨(R u90 Z495 90),Z3761,Z7014,(R u90 Z495 90)⟩,⟨(R u90 Z1333 90),Z4841,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u108 Z2224 108),(R Z5504 u87 87),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u113 Z2956 113),Z6210,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z696,Z4020,Z7239,Z696⟩,⟨(R u90 Z1539 90),Z4980,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2393,Z5730,Z2393,Z2393⟩,⟨(R u63 Z3138 63),Z6420,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3323,Z6624,(R u65 Z127 65)⟩,⟨Z952,Z4472,(R Z7676 u92 92),Z952⟩,⟨Z1935,(R (R Z5153 u36 36) u100 100),Z1935,Z1935⟩,⟨(R u49 Z2610 49),Z5943,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3618,Z6907,(R u24 Z365 24)⟩,⟨(R u22 Z1094 22),Z4712,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2125,(R Z5436 u87 87),Z2125,Z2125⟩,⟨Z2806,Z6102,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z543 79),Z3813,Z7067,(R u79 Z543 79)⟩,⟨(R Z1392 u92 92),(R (R Z4864 u36 36) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2295,Z5604,Z2295,Z2295⟩,⟨(R u90 Z2998 90),Z6250,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z723,Z4092,Z7292,Z723⟩,⟨(R (R Z1653 u88 88) u92 92),Z5008,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨Z2454,(R (R (R Z5755 u36 36) u100 100) u102 102),Z2454,Z2454⟩,⟨Z3194,(R Z6458 u92 92),Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3227,Z6510,(R u65 Z24 65)⟩,⟨(R u79 Z755 79),Z4176,(R Z7426 u92 92),(R u79 Z755 79)⟩,⟨(R Z1736 u36 36),Z5041,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2524 49),(R Z5791 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z192 u100 100),Z3434,Z6696,(R Z192 u100 100)⟩,⟨(R u24 Z983 24),Z4544,Z7721,(R u24 Z983 24)⟩,⟨Z2003,(R (R (R Z5212 u36 36) u87 87) u100 100),Z2003,Z2003⟩,⟨(R Z2673 u36 36),Z5998,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u1 Z411 1),Z3680,Z6945,(R u1 Z411 1)⟩,⟨(R u24 (R u22 Z1196 22) 24),Z4764,(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨(R u108 Z2165 108),(R Z5462 u87 87),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2886,Z6144,Z2886,Z2886⟩⟩,⟨⟨Z618,Z3875,Z7127,Z618⟩,⟨Z1471,Z4903,Z1471,Z1471⟩,⟨Z2351,Z5662,Z2351,Z2351⟩,⟨(R u127 Z3051 127),Z6306,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3258 127),Z6548,(R u1 Z42 1)⟩,⟨(R u79 Z789 79),(R Z4328 u87 87),Z7461,(R u79 Z789 79)⟩,⟨Z1817,(R (R (R Z5092 u36 36) u87 87) u100 100),Z1817,Z1817⟩,⟨(R u113 Z2540 113),(R Z5813 u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z244,Z3495,Z6749,Z244⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z4593 u102 102),Z7765,(R (R Z1021 u88 88) u92 92)⟩,⟨Z2045,(R Z5259 u102 102),Z2045,Z2045⟩,⟨(R u49 Z2719 49),Z6038,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z459,Z3724,Z6991,Z459⟩,⟨(R u90 Z1268 90),(R Z4810 u87 87),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2182,(R Z5481 u87 87),Z2182,Z2182⟩,⟨(R u49 Z2921 49),Z6184,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z671,Z3980,Z7192,Z671⟩,⟨Z1510,(R Z4953 u87 87),Z1510,Z1510⟩,⟨Z2367,(R (R Z5714 u36 36) u100 100),Z2367,Z2367⟩,⟨(R Z3097 u44 44),Z6342,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u127 Z3291 127),Z6590,(R u1 Z90 1)⟩,⟨(R u90 Z904 90),(R Z4368 u87 87),(R Z7643 u92 92),(R u90 Z904 90)⟩,⟨(R Z1922 u102 102),Z5137,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2572 113),Z5871,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3582,Z6835,(R (R Z299 u86 86) u102 102)⟩,⟨(R u22 Z1082 22),Z4660,Z7839,(R u22 Z1082 22)⟩,⟨Z2086,(R Z5282 u102 102),Z2086,Z2086⟩,⟨(R u22 Z2768 22),Z6074,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u90 Z499 90),Z3765,Z7019,(R u90 Z499 90)⟩,⟨(R (R u90 Z1337 90) u92 92),Z4848,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u108 Z2271 108),(R Z5508 u87 87),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2966,Z6222,Z2966,Z2966⟩⟩,⟨⟨Z706,Z4034,Z7246,Z706⟩,⟨Z1553,Z4987,Z1553,Z1553⟩,⟨(R Z2398 u102 102),Z5737,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3152 127),Z6434,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨Z139,Z3327,Z6632,Z139⟩,⟨(R Z966 u87 87),Z4488,Z7688,(R Z966 u87 87)⟩,⟨Z1939,(R Z5158 u102 102),Z1939,Z1939⟩,⟨(R u113 Z2624 113),Z5960,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z375,Z3633,Z6913,Z375⟩,⟨(R u24 Z1133 24),Z4732,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2133,(R Z5441 u87 87),Z2133,Z2133⟩,⟨(R u63 Z2821 63),Z6110,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z551 79),Z3842,Z7074,(R u79 Z551 79)⟩,⟨Z1401,(R Z4873 u102 102),Z1401,Z1401⟩,⟨Z2304,(R (R (R Z5608 u36 36) u100 100) u102 102),Z2304,Z2304⟩,⟨(R u90 Z3006 90),Z6260,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z731 15),Z4104,(R Z7341 u92 92),(R u15 Z731 15)⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R (R Z5012 u36 36) u100 100) u102 102),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R Z2476 u44 44),(R (R (R Z5759 u36 36) u100 100) u102 102),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3198,(R Z6466 u92 92),Z3198,Z3198⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3211,(R Z6482 u92 92),(R u1 Z6 1)⟩,⟨(R u79 Z744 79),(R Z4132 u87 87),Z7350,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5021 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u108 Z2492 108),(R (R Z5767 u36 36) u100 100),(R u108 Z2492 108),(R u108 Z2492 108)⟩⟩,⟨⟨(R Z164 u36 36),Z3357,Z6658,(R Z164 u36 36)⟩,⟨Z972,Z4512,Z7696,Z972⟩,⟨Z1944,(R Z5164 u102 102),Z1944,Z1944⟩,⟨(R u113 Z2636 113),Z5970,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z392,Z3642,Z6921,Z392⟩,⟨(R u24 (R u22 Z1184 22) 24),Z4740,(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨Z2142,(R Z5450 u87 87),Z2142,Z2142⟩,⟨(R u127 Z2846 127),(R Z6124 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z565,Z3854,Z7103,Z565⟩,⟨Z1412,Z4882,Z1412,Z1412⟩,⟨Z2326,Z5636,Z2326,Z2326⟩,⟨(R u90 Z3011 90),Z6280,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3247 63),Z6524,(R u65 Z30 65)⟩,⟨(R u15 Z761 15),(R Z4196 u87 87),(R Z7433 u92 92),(R u15 Z761 15)⟩,⟨(R Z1762 u100 100),Z5051,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2529 113),(R Z5797 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3454,Z6706,(R u1 Z206 1)⟩,⟨(R u24 Z988 24),(R (R (R Z4556 u36 36) u100 100) u102 102),Z7732,(R u24 Z988 24)⟩,⟨Z2027,Z5236,Z2027,Z2027⟩,⟨Z2691,Z6014,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z424 1),Z3690,(R Z6976 u92 92),(R u1 Z424 1)⟩,⟨Z1235,Z4773,Z1235,Z1235⟩,⟨Z2171,(R (R (R Z5469 u36 36) u87 87) u100 100),Z2171,Z2171⟩,⟨Z2899,Z6158,Z2899,Z2899⟩⟩,⟨⟨(R u15 Z634 15),Z3881,Z7150,(R u15 Z634 15)⟩,⟨Z1494,Z4913,Z1494,Z1494⟩,⟨Z2356,(R Z5678 u102 102),Z2356,Z2356⟩,⟨(R u127 Z3063 127),Z6316,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3264,Z6562,(R u65 Z63 65)⟩,⟨(R u79 Z794 79),(R Z4338 u87 87),Z7484,(R u79 Z794 79)⟩,⟨Z1879,(R Z5099 u87 87),Z1879,Z1879⟩,⟨(R u49 Z2545 49),Z5833,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u22 Z263 22),Z3506,Z6762,(R u22 Z263 22)⟩,⟨Z1043,(R Z4612 u102 102),Z7801,Z1043⟩,⟨Z2065,Z5264,Z2065,Z2065⟩,⟨(R u113 Z2733 113),Z6052,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3739,Z6997,(R Z483 u26 26)⟩,⟨(R u90 Z1320 90),Z4831,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2210 u44 44),(R Z5489 u87 87),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2940 113),Z6194,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z689,Z4002,Z7199,Z689⟩,⟨(R u90 Z1527 90),(R Z4958 u87 87),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2378,(R Z5719 u102 102),Z2378,Z2378⟩,⟨(R u108 Z3114 108),(R Z6404 u92 92),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u127 Z3297 127),Z6604,(R u1 Z103 1)⟩,⟨Z934,Z4444,(R Z7650 u92 92),Z934⟩,⟨Z1928,Z5143,Z1928,Z1928⟩,⟨(R u113 Z2577 113),Z5887,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3591,Z6886,(R u15 Z320 15)⟩,⟨(R u24 (R u22 Z1087 22) 24),Z4680,(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z2107,Z5304,Z2107,Z2107⟩,⟨Z2790,Z6088,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z513 15),Z3774,Z7034,(R u15 Z513 15)⟩,⟨Z1343,Z4854,Z1343,Z1343⟩,⟨(R u108 Z2284 108),Z5596,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R Z2987 u26 26),Z6232,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z716,Z4052,Z7270,Z716⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4997,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5745,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3164 127),Z6444,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3220,(R Z6490 u92 92),(R u1 Z12 1)⟩,⟨(R u79 Z748 79),Z4148,Z7380,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5026 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2509 49),(R (R Z5781 u36 36) u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z175,Z3395,Z6666,Z175⟩,⟨(R u24 Z976 24),Z4524,Z7708,(R u24 Z976 24)⟩,⟨Z1978,Z5177,Z1978,Z1978⟩,⟨Z2658,(R Z5984 u92 92),Z2658,Z2658⟩⟩,⟨⟨Z401,Z3651,Z6936,Z401⟩,⟨(R u24 Z1189 24),Z4749,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2146,(R (R Z5455 u87 87) u102 102),Z2146,Z2146⟩,⟨Z2860,Z6130,Z2860,Z2860⟩⟩,⟨⟨(R Z588 u44 44),Z3861,(R Z7117 u92 92),(R Z588 u44 44)⟩,⟨(R Z1416 u26 26),Z4895,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2343,Z5650,Z2343,Z2343⟩,⟨(R u63 Z3023 63),Z6288,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3251 127),Z6532,Z35⟩,⟨(R u15 Z765 15),Z4228,Z7437,(R u15 Z765 15)⟩,⟨(R Z1786 u36 36),Z5055,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2533 113),(R Z5801 u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3462,Z6713,(R u65 Z221 65)⟩,⟨Z1000,(R (R Z4572 u36 36) u100 100),Z7744,Z1000⟩,⟨Z2032,Z5244,Z2032,Z2032⟩,⟨(R Z2698 u100 100),Z6024,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u65 Z440 65),Z3703,(R Z6981 u92 92),(R u65 Z440 65)⟩,⟨(R Z1257 u26 26),(R Z4802 u87 87),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 Z2175 108),(R (R Z5473 u87 87) u102 102),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z2908 u88 88),Z6166,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u79 Z648 79),Z3886,Z7169,(R u79 Z648 79)⟩,⟨Z1499,Z4919,Z1499,Z1499⟩,⟨Z2360,Z5707,Z2360,Z2360⟩,⟨Z3082,Z6324,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u63 Z3268 63),Z6570,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4348 u87 87),Z7586,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1894,(R Z5118 u102 102),Z1894,Z1894⟩,⟨(R u49 Z2549 49),Z5845,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z275,Z3559,Z6789,Z275⟩,⟨(R (R Z1072 u86 86) u87 87),Z4628,Z7807,(R (R Z1072 u86 86) u87 87)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5269 u36 36) u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u113 Z2745 113),Z6060,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3758,Z7009,(R u90 Z488 90)⟩,⟨(R u90 Z1324 90),Z4837,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2218 108),(R Z5499 u87 87),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u113 Z2952 113),Z6202,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z693,Z4008,(R Z7235 u92 92),Z693⟩,⟨(R u90 Z1533 90),(R Z4964 u87 87),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2386,(R Z5723 u102 102),Z2386,Z2386⟩,⟨(R u63 Z3126 63),Z6412,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3317,Z6618,(R u65 Z117 65)⟩,⟨Z940,Z4464,(R Z7665 u92 92),Z940⟩,⟨Z1932,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1932,Z1932⟩,⟨(R u49 Z2596 49),Z5918,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z353,Z3614,Z6902,Z353⟩,⟨(R u24 (R u22 Z1091 22) 24),Z4700,(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨Z2113,(R Z5431 u87 87),Z2113,Z2113⟩,⟨(R (R Z2803 u86 86) u102 102),Z6096,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z525 15),Z3799,Z7051,(R u15 Z525 15)⟩,⟨(R Z1388 u92 92),Z4858,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z5600,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z2992,Z6244,Z2992,Z2992⟩⟩,⟨⟨Z720,(R (R Z4084 u36 36) u100 100),Z7281,Z720⟩,⟨(R u24 Z1617 24),(R Z5003 u102 102),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5750,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3183,(R Z6452 u92 92),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3224,Z6498,(R u65 Z21 65)⟩,⟨(R u79 Z752 79),Z4164,Z7412,(R u79 Z752 79)⟩,⟨(R Z1733 u36 36),Z5035,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2515 49),(R (R Z5786 u36 36) u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z188,Z3418,Z6690,Z188⟩,⟨Z980,Z4536,Z7714,Z980⟩,⟨Z1996,(R Z5209 u87 87),Z1996,Z1996⟩,⟨(R Z2670 u36 36),Z5992,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z405 u88 88),Z3668,Z6942,(R Z405 u88 88)⟩,⟨(R u24 (R u22 Z1193 22) 24),(R (R Z4758 u36 36) u100 100),(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨Z2156,(R Z5459 u87 87),Z2156,Z2156⟩,⟨(R u24 Z2875 24),Z6138,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u108 Z606 108),Z3868,Z7122,(R u108 Z606 108)⟩,⟨Z1452,Z4900,Z1452,Z1452⟩,⟨Z2348,Z5658,Z2348,Z2348⟩,⟨(R u127 Z3045 127),Z6300,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3255 127),Z6542,(R u1 Z39 1)⟩,⟨(R u79 Z786 79),(R Z4322 u87 87),Z7443,(R u79 Z786 79)⟩,⟨(R Z1813 u100 100),(R Z5089 u87 87),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2537 113),(R Z5810 u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3488,Z6720,(R u65 Z232 65)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R Z4584 u36 36) u100 100),Z7753,(R (R Z1018 u88 88) u92 92)⟩,⟨Z2039,Z5251,Z2039,Z2039⟩,⟨(R u49 Z2707 49),Z6032,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3718,Z6985,(R u65 Z450 65)⟩,⟨(R u90 Z1264 90),(R Z4806 u87 87),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2179,(R (R Z5478 u87 87) u102 102),Z2179,Z2179⟩,⟨Z2912,Z6174,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z659 79),Z3950,Z7186,(R u79 Z659 79)⟩,⟨Z1504,(R (R Z4927 u36 36) u100 100),Z1504,Z1504⟩,⟨Z2364,(R (R Z5711 u36 36) u100 100),Z2364,Z2364⟩,⟨(R Z3094 u44 44),Z6336,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u63 Z3272 63),Z6580,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4360 u87 87),(R Z7636 u92 92),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1918 u102 102),(R (R Z5128 u36 36) u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2569 113),Z5868,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3575,(R Z6827 u92 92),(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1079 22) 24),Z4648,Z7828,(R u24 (R u22 Z1079 22) 24)⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z5275 u36 36) u100 100),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u22 Z2757 22),Z6068,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨Z496,Z3762,Z7015,Z496⟩,⟨(R u90 Z1334 90),Z4845,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u108 Z2225 108),(R Z5505 u87 87),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u113 Z2958 113),Z6212,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z697,Z4024,Z7240,Z697⟩,⟨Z1542,(R (R Z4981 u36 36) u100 100),Z1542,Z1542⟩,⟨(R Z2395 u102 102),Z5731,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3139 63),Z6424,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3324,Z6626,(R u65 Z128 65)⟩,⟨Z953,(R (R Z4476 u36 36) u100 100),(R Z7677 u92 92),Z953⟩,⟨Z1936,(R (R Z5154 u36 36) u100 100),Z1936,Z1936⟩,⟨(R u113 Z2621 113),Z5954,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z366,Z3619,Z6908,Z366⟩,⟨(R u22 Z1095 22),Z4716,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2128,(R Z5438 u87 87),Z2128,Z2128⟩,⟨(R u63 Z2814 63),Z6104,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z544 79),Z3823,(R Z7070 u92 92),(R u79 Z544 79)⟩,⟨Z1393,(R (R Z4865 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2300,Z5605,Z2300,Z2300⟩,⟨(R u90 Z3001 90),Z6252,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z726 15),Z4096,Z7296,(R u15 Z726 15)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5009,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2469,(R (R (R Z5756 u36 36) u100 100) u102 102),Z2469,Z2469⟩,⟨Z3195,(R Z6460 u92 92),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3228,Z6512,(R u65 Z25 65)⟩,⟨(R u79 Z757 79),Z4178,(R Z7427 u92 92),(R u79 Z757 79)⟩,⟨Z1737,Z5047,Z1737,Z1737⟩,⟨(R u113 Z2525 113),(R Z5792 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R Z193 u100 100),Z3437,Z6698,(R Z193 u100 100)⟩,⟨Z984,Z4548,Z7722,Z984⟩,⟨Z2004,(R Z5214 u87 87),Z2004,Z2004⟩,⟨Z2678,Z6000,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z414 1),Z3682,(R Z6971 u92 92),(R u1 Z414 1)⟩,⟨(R u24 (R u22 Z1197 22) 24),Z4765,(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨(R u108 Z2166 108),(R Z5463 u87 87),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2888,Z6146,Z2888,Z2888⟩⟩,⟨⟨(R u15 Z619 15),Z3876,Z7129,(R u15 Z619 15)⟩,⟨Z1478,(R Z4906 u87 87),Z1478,Z1478⟩,⟨Z2352,(R (R (R Z5663 u36 36) u100 100) u102 102),Z2352,Z2352⟩,⟨(R u127 Z3056 127),Z6308,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3259 127),Z6554,(R u1 Z43 1)⟩,⟨(R u79 Z790 79),(R (R (R Z4330 u36 36) u87 87) u100 100),Z7466,(R u79 Z790 79)⟩,⟨Z1871,(R (R Z5093 u87 87) u102 102),Z1871,Z1871⟩,⟨Z2541,(R Z5814 u102 102),Z2541,Z2541⟩⟩,⟨⟨Z247,Z3496,(R Z6752 u92 92),Z247⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z4596 u102 102),Z7768,(R (R Z1022 u88 88) u92 92)⟩,⟨Z2050,Z5260,Z2050,Z2050⟩,⟨Z2724,Z6040,Z2724,Z2724⟩⟩,⟨⟨Z460,Z3733,Z6992,Z460⟩,⟨Z1273,(R Z4811 u87 87),Z1273,Z1273⟩,⟨Z2187,(R Z5483 u87 87),Z2187,Z2187⟩,⟨(R u49 Z2926 49),(R Z6186 u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z680,(R Z3990 u87 87),Z7193,Z680⟩,⟨(R u22 Z1514 22),(R Z4954 u87 87),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2368,(R (R Z5715 u36 36) u100 100),Z2368,Z2368⟩,⟨(R u108 Z3100 108),Z6344,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 Z3292 127),Z6594,(R u1 Z91 1)⟩,⟨(R u90 Z905 90),Z4428,(R Z7644 u92 92),(R u90 Z905 90)⟩,⟨Z1923,(R (R Z5138 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u113 Z2573 113),Z5872,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z300,Z3585,Z6837,Z300⟩,⟨(R u22 Z1083 22),Z4664,Z7849,(R u22 Z1083 22)⟩,⟨Z2089,(R Z5283 u102 102),Z2089,Z2089⟩,⟨(R u22 Z2769 22),Z6076,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u90 Z501 90),Z3767,Z7020,(R u90 Z501 90)⟩,⟨(R (R u90 Z1338 90) u92 92),(R (R Z4849 u36 36) u100 100),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u108 Z2272 108),Z5587,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z2968,Z6224,Z2968,Z2968⟩⟩,⟨⟨Z708,Z4036,Z7253,Z708⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4988,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2399 u102 102),Z5738,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3153 127),Z6436,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨Z141,Z3328,Z6640,Z141⟩,⟨Z967,Z4496,Z7689,Z967⟩,⟨Z1940,(R Z5160 u102 102),Z1940,Z1940⟩,⟨(R u113 Z2632 113),Z5962,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z380,Z3635,Z6914,Z380⟩,⟨(R u24 Z1135 24),Z4733,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2134,(R Z5442 u87 87),Z2134,Z2134⟩,⟨(R u63 Z2826 63),Z6112,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z555 79),Z3843,Z7078,(R u79 Z555 79)⟩,⟨Z1402,(R Z4874 u102 102),Z1402,Z1402⟩,⟨Z2315,(R (R Z5615 u36 36) u100 100),Z2315,Z2315⟩,⟨(R u90 Z3007 90),Z6264,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z736 15),Z4108,Z7343,(R u15 Z736 15)⟩,⟨Z1659,(R (R Z5013 u36 36) u100 100),Z1659,Z1659⟩,⟨(R Z2477 u44 44),(R (R (R Z5760 u36 36) u100 100) u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3200,(R Z6470 u92 92),Z3200,Z3200⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37658 ok37658)
