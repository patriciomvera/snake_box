import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s26829 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136355146301546) (lf 155653) (lf 155653)) (node (lf 3691307031) (lf 8412724203990356328502) (lf 3691307031) (lf 3691307031)) (node (lf 139653010940118) (lf 1130517868833275972) (lf 139653010940118) (lf 139653010940118)) (node (lf 3227925) (lf 792721500313878560) (lf 3227925) (lf 3227925))) (node (node (lf 99516339658901) (lf 8412670144302153367576) (lf 99516339658901) (lf 99516339658901)) (node (lf 125358554316997) (lf 9150548947436481200212) (lf 125358554316997) (lf 125358554316997)) (node (lf 66528037642341) (lf 8191093033839028895752) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227975) (lf 882802288954474544) (lf 3227975) (lf 3227975))) (node (node (lf 18143888236565) (lf 8633995046589074866204) (lf 18143888236565) (lf 18143888236565)) (node (lf 6375989323) (lf 8855464099248444571744) (lf 6375989323) (lf 6375989323)) (node (lf 62129856913489) (lf 87963749056524) (lf 62129856913489) (lf 62129856913489)) (lf 100065759117336)) (node (node (lf 15637717129) (lf 9150638997438796218412) (lf 15637717129) (lf 15637717129)) (node (lf 53332287348761) (lf 1130525562327777302) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445854497302812360920) (lf 8560081965106489327636) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 136351656640566))) (node (node (node (lf 4630814725) (lf 8633778871607937433624) (lf 4630814725) (lf 4630814725)) (node (lf 8120623129) (lf 8412670162993851039802) (lf 8120623129) (lf 8120623129)) (node (lf 1859683) (lf 1130534362313244752) (lf 1859683) (lf 1859683)) (node (lf 3277089) (lf 1044925280483098660) (lf 3277089) (lf 3277089))) (node (node (lf 12215058583) (lf 9371927857734559154200) (lf 12215058583) (lf 12215058583)) (node (lf 13356277897) (lf 8855464092651374805076) (lf 13356277897) (lf 13356277897)) (node (lf 16712016101) (lf 792708306174345224) (lf 16712016101) (lf 16712016101)) (node (lf 3277151) (lf 8560262132181328658494) (lf 3277151) (lf 3277151))) (node (node (lf 2080595991) (lf 8486484144393913319452) (lf 2080595991) (lf 2080595991)) (node (lf 1728595) (lf 9150639029324633423974) (lf 1728595) (lf 1728595)) (node (lf 9445818464106941382832) (lf 882809985133166604) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 102265050841116)) (node (node (lf 1417261) (lf 8412634130898297126964) (lf 1417261) (lf 1417261)) (node (lf 123709622509721) (lf 137999447048224) (lf 123709622509721) (lf 123709622509721)) (node (lf 1720444884563640414) (lf 82468338483222) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 126457528238156))) (node (node (node (lf 9887797121270329483268) (lf 8264952076524132401176) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 34638576148511) (lf 8855473085556978401338) (lf 34638576148511) (lf 34638576148511)) (node (lf 130307497435301) (lf 999873890375270408) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375405) (lf 8191210143922015158310) (lf 3375405) (lf 3375405))) (node (node (lf 2214797333) (lf 7822194192156302082076) (lf 2214797333) (lf 2214797333)) (node (lf 15638143113) (lf 8634058128869695373398) (lf 15638143113) (lf 15638143113)) (node (lf 16175177963) (lf 1071931485487448072) (lf 16175177963) (lf 16175177963)) (lf 3457387)) (node (node (lf 2617548835) (lf 7822230229749414133804) (lf 2617548835) (lf 2617548835)) (node (lf 119311307530389) (lf 137997836697608) (lf 119311307530389) (lf 119311307530389)) (node (lf 1859795) (lf 675621312932266004) (lf 1859795) (lf 1859795)) (lf 116559775957036)) (node (node (lf 7449468971) (lf 8412724202890844700724) (lf 7449468971) (lf 7449468971)) (node (lf 6376087579) (lf 1130512369261789222) (lf 6376087579) (lf 6376087579)) (node (lf 2105593) (lf 855771894291628058) (lf 2105593) (lf 2105593)) (lf 125358687682646))) (node (node (node (lf 5435957257) (lf 7896044216647034552344) (lf 5435957257) (lf 5435957257)) (node (lf 12752126112) (lf 8412697194487219961932) (lf 12752126112) (lf 12752126112)) (node (lf 131407277777095) (lf 8191029983444245594120) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359035) (lf 1071961172301299754) (lf 3359035) (lf 3359035))) (node (node (lf 972865490711134356) (lf 8264961085922410414108) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 5436448843) (lf 8634085152666482901082) (lf 5436448843) (lf 5436448843)) (node (lf 69826438324327) (lf 999880487445102604) (lf 69826438324327) (lf 69826438324327)) (lf 3408249)) (node (node (lf 1368103) (lf 8043744281021662281772) (lf 1368103) (lf 1368103)) (node (lf 119311441649815) (lf 138001997414412) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 7674566191972782178324) (lf 7986798679) (lf 7986798679)) (lf 125356405981236)) (node (node (lf 3959873587) (lf 7896161326730020814902) (lf 3959873587) (lf 3959873587)) (node (lf 696349) (lf 138004682096682) (lf 696349) (lf 696349)) (node (lf 3260681) (lf 1071961172301299738) (lf 3260681) (lf 3260681)) (lf 128657893703776)))) (node (node (node (node (lf 286739) (lf 139654620758136) (lf 286739) (lf 286739)) (node (lf 105015642841239) (lf 9150593966940080570422) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690018385) (lf 138001997447238) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277079) (lf 891800692116209696) (lf 3277079) (lf 3277079))) (node (node (lf 98966516727957) (lf 9150539907251877609496) (lf 98966516727957) (lf 98966516727957)) (node (lf 56630687883331) (lf 8486484175180238897236) (lf 56630687883331) (lf 56630687883331)) (node (lf 136904835916005) (lf 7305658325498614562824) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195211) (lf 999895880608333872) (lf 3195211) (lf 3195211))) (node (node (lf 1946378253) (lf 8043735265026314502172) (lf 1946378253) (lf 1946378253)) (node (lf 7449862223) (lf 8855473106447699329120) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792662138960) (lf 90164919828492) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 117657945423896)) (node (node (lf 1044931881714614408) (lf 7822239241346715402292) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 66526426865689) (lf 137999849668634) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153058410180968664) (lf 1044916484390338580) (lf 1153058410180968664) (lf 1153058410180968664)) (lf 119859250413626))) (node (node (node (lf 581639) (lf 6641602569237720039448) (lf 581639) (lf 581639)) (node (lf 171531867439128) (lf 8043744288718243676218) (lf 171531867439128) (lf 171531867439128)) (node (lf 6913024067) (lf 1130534363252768862) (lf 6913024067) (lf 6913024067)) (node (lf 3309861) (lf 8560081973902582349860) (lf 3309861) (lf 3309861))) (node (node (lf 14362787991) (lf 9150593950447406153752) (lf 14362787991) (lf 14362787991)) (node (lf 15638143175) (lf 8855473099850629562452) (lf 15638143175) (lf 15638143175)) (node (lf 1974505) (lf 8781505937789120135176) (lf 1974505) (lf 1974505)) (node (lf 3391845) (lf 8560289158177139441734) (lf 3391845) (lf 3391845))) (node (node (lf 6375596055) (lf 9371927859933582409756) (lf 6375596055) (lf 6375596055)) (node (lf 6107619411) (lf 9372026982006338224234) (lf 6107619411) (lf 6107619411)) (node (lf 1666396739890462770) (lf 1044942872669356044) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 117658213859356)) (node (node (lf 26941055082509) (lf 8412670159695316156468) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101272277) (lf 137999447310368) (lf 15101272277) (lf 15101272277)) (node (lf 141304358887647) (lf 855766397539041302) (lf 141304358887647) (lf 141304358887647)) (lf 139651667968076))) (node (node (node (lf 647185) (lf 9371756720948718764056) (lf 647185) (lf 647185)) (node (lf 11732412989545260630046) (lf 9372026955618059157562) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9003074085041038983332) (lf 7305577260705321746440) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244337) (lf 936839987327483942) (lf 3244337) (lf 3244337))) (node (node (lf 2214797321) (lf 7527082315773431414812) (lf 2214797321) (lf 2214797321)) (node (lf 1044953874094915720) (lf 8412724221582542372950) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16175177957) (lf 81365605449740) (lf 16175177957) (lf 16175177957)) (lf 3375473)) (node (node (lf 6644097059) (lf 8043600165833586163756) (lf 6644097059) (lf 6644097059)) (node (lf 1098997070630109332) (lf 1130531058946473992) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2040053) (lf 738671705165348884) (lf 2040053) (lf 2040053)) (lf 126455380754476)) (node (node (lf 1450033) (lf 9371954894725486215220) (lf 1450033) (lf 1450033)) (node (lf 50033349713947) (lf 1130525563401519142) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162371) (lf 91262283989018) (lf 3162371) (lf 3162371)) (lf 136353804124246))) (node (node (node (lf 1543675923) (lf 7896125281440327368728) (lf 1543675923) (lf 1543675923)) (node (lf 4765294659) (lf 9150566957436944203852) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941383) (lf 855758700152045576) (lf 135805726941383) (lf 135805726941383)) (node (lf 3522875) (lf 108856617779242) (lf 3522875) (lf 3522875))) (node (node (lf 17044376608787) (lf 7527109337371195686940) (lf 17044376608787) (lf 17044376608787)) (node (lf 5436448837) (lf 8634103167064992415834) (lf 5436448837) (lf 5436448837)) (node (lf 110621361574202983892762670) (lf 82466190835724) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3219847)) (node (node (lf 10847144912193109417990) (lf 8265123224305089069100) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 118211661586583) (lf 138004682096652) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 738671705568083988) (lf 16712130791) (lf 16712130791)) (lf 136351522422836)) (node (node (lf 1482805) (lf 8486457137089800208438) (lf 1482805) (lf 1482805)) (node (lf 69825498701915) (lf 138000521052208) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 114354578604058) (lf 3195149) (lf 3195149)) (lf 126459138850916)))) (node (node (node (node (lf 872488965) (lf 6862891440528599253016) (lf 872488965) (lf 872488965)) (node (lf 855784546461073558) (lf 8855491097756464660534) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287299617) (lf 1130531063107223622) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195163) (lf 1044923081460105248) (lf 3195163) (lf 3195163))) (node (node (lf 954862087519273109) (lf 8486466127796380549144) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12027736550504384708614) (lf 9371927890719907987540) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145191) (lf 8191102041038283653128) (lf 16175145191) (lf 16175145191)) (node (lf 3211601) (lf 8560262124484747264048) (lf 3211601) (lf 3211601))) (node (node (lf 10738704532) (lf 8634031075386093895708) (lf 10738704532) (lf 10738704532)) (node (lf 12396644407632502292496) (lf 9150639026026098540640) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 141303419363561) (lf 104457765732364) (lf 141303419363561) (lf 141303419363561)) (lf 126454038577176)) (node (node (lf 32438747504683) (lf 8633895980591412068404) (lf 32438747504683) (lf 32438747504683)) (node (lf 12691900403601495457816) (lf 138001997414426) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 2056379) (lf 8781695095570539806740) (lf 2056379) (lf 2056379)) (lf 131953878499386))) (node (node (node (lf 1188959098322862084) (lf 8043555118842196099096) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 32439015923739) (lf 8634058113476532584506) (lf 32439015923739) (lf 32439015923739)) (node (lf 128658297356515) (lf 74768535617544) (lf 128658297356515) (lf 128658297356515)) (node (lf 3260711) (lf 8560262117887677497380) (lf 3260711) (lf 3260711))) (node (node (lf 1677910037) (lf 9150620972045170425880) (lf 1677910037) (lf 1677910037)) (node (lf 15638077637) (lf 9150639019429028773972) (lf 15638077637) (lf 15638077637)) (node (lf 58830516477995) (lf 891787497976676360) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359079) (lf 1044957166320730186) (lf 3359079) (lf 3359079))) (node (node (lf 87046200935750735069642768) (lf 8855446047466539712540) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14698602707) (lf 1130485978969063432) (lf 14698602707) (lf 14698602707)) (node (lf 2007219) (lf 122052099522572) (lf 2007219) (lf 2007219)) (lf 126454307012636)) (node (node (lf 15839133869) (lf 8043744285419708792884) (lf 15839133869) (lf 15839133869)) (node (lf 14564368537) (lf 137999715483684) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099734106302) (lf 972859988790296598) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 125358553464916))) (node (node (node (lf 647215) (lf 8043600154838469885976) (lf 647215) (lf 647215)) (node (lf 17114325179) (lf 8486457149184428113996) (lf 17114325179) (lf 17114325179)) (node (lf 65427989127207) (lf 675614712641273864) (lf 65427989127207) (lf 65427989127207)) (node (lf 3391797) (lf 1071947978161864742) (lf 3391797) (lf 3391797))) (node (node (lf 88520954929301) (lf 8412526031313100505116) (lf 88520954929301) (lf 88520954929301)) (node (lf 58829979639883) (lf 9371954913417183887446) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676909) (lf 81366679191564) (lf 15906676909) (lf 15906676909)) (lf 3482023)) (node (node (lf 55528894275589) (lf 8633913990591875072044) (lf 55528894275589) (lf 55528894275589)) (node (lf 1761367) (lf 137998775795724) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 936830091722440724) (lf 2023543) (lf 2023543)) (lf 139649520484396)) (node (node (lf 11216124826914795126800) (lf 8043618185729653817398) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 794715) (lf 138001460477994) (lf 794715) (lf 794715)) (node (lf 3252619) (lf 4966400026) (lf 3252619) (lf 3252619)) (lf 126458467762266))) (node (node (node (lf 5570256915) (lf 8486421091800106762264) (lf 5570256915) (lf 5570256915)) (node (lf 1613893) (lf 8634085144969901506636) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 6125039683181291503624) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277119) (lf 122052099522602) (lf 3277119) (lf 3277119))) (node (node (lf 50031738724379) (lf 8264979100320919928860) (lf 50031738724379) (lf 50031738724379)) (node (lf 13960323268) (lf 8855473103149164445786) (lf 13960323268) (lf 13960323268)) (node (lf 140203773485287) (lf 90162369609740) (lf 140203773485287) (lf 140203773485287)) (lf 3408255)) (node (node (lf 11879637157) (lf 8855446056262632734764) (lf 11879637157) (lf 11879637157)) (node (lf 9076798002144061571222) (lf 1130494776001740822) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783959) (lf 8560027921910960783380) (lf 17114783959) (lf 17114783959)) (lf 116560447045686)) (node (node (lf 99517816152213) (lf 8265105215404137693238) (lf 99517816152213) (lf 99517816152213)) (node (lf 105785658223678075989245982) (lf 1130534360165761072) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162383) (lf 130849266286618) (lf 3162383) (lf 3162383)) (lf 139653278580836)))) (node (node (node (node (lf 1409392645) (lf 8043483061248158040088) (lf 1409392645) (lf 1409392645)) (node (lf 1107989974220062870) (lf 8265060181606887161914) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1153045214564909264) (lf 138003608223818) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3326235) (lf 8560289137286418513952) (lf 3326235) (lf 3326235))) (node (node (lf 84023517438318590189256710) (lf 9371909843336049639448) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15436792007) (lf 8855446078252865290324) (lf 15436792007) (lf 15436792007)) (node (lf 1908967) (lf 891787497708011528) (lf 1908967) (lf 1908967)) (node (lf 3178841) (lf 936853181467017278) (lf 3178841) (lf 3178841))) (node (node (lf 2214846491) (lf 8043744272225569259548) (lf 2214846491) (lf 2214846491)) (node (lf 16174948557) (lf 9372063005305799114848) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464107210014928) (lf 130849266024460) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 139648178307096)) (node (node (lf 10994520702001000833058) (lf 8264979113515059462196) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 136903762043093) (lf 138003608223770) (lf 136903762043093) (lf 136903762043093)) (node (lf 2007277) (lf 8560009908611962896406) (lf 2007277) (lf 2007277)) (lf 119860458373196))) (node (node (node (lf 42334217707533) (lf 7527082313574408159256) (lf 42334217707533) (lf 42334217707533)) (node (lf 137451705688242) (lf 8855446063959214129210) (lf 137451705688242) (lf 137451705688242)) (node (lf 1603338648727339044) (lf 792708304429219848) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3195179) (lf 91264431505446) (lf 3195179) (lf 3195179))) (node (node (lf 1677910025) (lf 9372062965723380514840) (lf 1677910025) (lf 1677910025)) (node (lf 15637979273) (lf 9372062998708729348180) (lf 15637979273) (lf 15637979273)) (node (lf 1126030764565946594) (lf 936823494653067272) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3260777) (lf 8560289168072744091736) (lf 3260777) (lf 3260777))) (node (node (lf 10805813401) (lf 8634112140179386712092) (lf 10805813401) (lf 10805813401)) (node (lf 5973385285) (lf 137997836435464) (lf 5973385285) (lf 5973385285)) (node (lf 2023603) (lf 1044953867785797644) (lf 2023603) (lf 2023603)) (lf 139648446742556)) (node (node (lf 4228259887) (lf 8412697181293080428596) (lf 4228259887) (lf 4228259887)) (node (lf 136904298930329) (lf 1130534359360454692) (lf 136904298930329) (lf 136904298930329)) (node (lf 17249067233) (lf 8560289131788860375062) (lf 17249067233) (lf 17249067233)) (lf 136353669906516))) (node (node (node (lf 3288473613) (lf 8855256894083166552088) (lf 3288473613) (lf 3288473613)) (node (lf 12819243169) (lf 9371900864724097204300) (lf 12819243169) (lf 12819243169)) (node (lf 65428391780391) (lf 7305586267904576503816) (lf 65428391780391) (lf 65428391780391)) (node (lf 3178809) (lf 972874282441244714) (lf 3178809) (lf 3178809))) (node (node (lf 119307817394327) (lf 9371756723147742019612) (lf 119307817394327) (lf 119307817394327)) (node (lf 12175328519692063703115) (lf 9150666042126304673878) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 62129856929895) (lf 891794094777597964) (lf 62129856929895) (lf 62129856929895)) (lf 3473779)) (node (node (lf 12148121765) (lf 7896161321232462676012) (lf 12148121765) (lf 12148121765)) (node (lf 103367511432038939215151126) (lf 137999849668620) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 6051252713483388846100) (lf 8121147447) (lf 8121147447)) (lf 116560312827956)) (node (node (lf 1974449) (lf 7822338321638029361206) (lf 1974449) (lf 1974449)) (node (lf 794709) (lf 138002668585002) (lf 794709) (lf 794709)) (node (lf 3482023) (lf 96761989693466) (lf 3482023) (lf 3482023)) (lf 136354072559706))) (node (node (node (lf 46732801155093) (lf 9371864807339775852568) (lf 46732801155093) (lf 46732801155093)) (node (lf 14295867589) (lf 8043744303011894837332) (lf 14295867589) (lf 14295867589)) (node (lf 1908841) (lf 8560009900915381501960) (lf 1908841) (lf 1908841)) (node (lf 3457347) (lf 1044953867785797674) (lf 3457347) (lf 3457347))) (node (node (lf 10404368998033204142098) (lf 8043699236229295472668) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 5436465223) (lf 9371999951612480929882) (lf 5436465223) (lf 5436465223)) (node (lf 139654084813034) (lf 4966268940) (lf 139654084813034) (lf 139654084813034)) (lf 16643981319)) (node (node (lf 15637815463) (lf 9371972904725949218860) (lf 15637815463) (lf 15637815463)) (node (lf 53332287348821) (lf 1130512368188047382) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577650871) (lf 972858889278406676) (lf 16577650871) (lf 16577650871)) (lf 125356540198966)) (node (node (lf 1499191) (lf 8486484158687564480566) (lf 1499191) (lf 1499191)) (node (lf 140202699612375) (lf 1130522266477199422) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293455) (lf 738678304785334304) (lf 3293455) (lf 3293455)) (lf 136354877866086))))) (node (node (node (node (node (lf 286725) (lf 139653681234026) (lf 286725) (lf 286725)) (node (lf 7986405415) (lf 8486511180285328752694) (lf 7986405415) (lf 7986405415)) (node (lf 139652943790294) (lf 1130522266879852612) (lf 139652943790294) (lf 139652943790294)) (node (lf 3162391) (lf 855771895097180192) (lf 3162391) (lf 3162391))) (node (node (lf 117108525703317) (lf 8486457120597125791768) (lf 117108525703317) (lf 117108525703317)) (node (lf 1630279) (lf 9371909876321398472788) (lf 1630279) (lf 1630279)) (node (lf 1621361843598311524) (lf 747672307753074696) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3260743) (lf 891809488209231920) (lf 3260743) (lf 3260743))) (node (node (lf 18143888236557) (lf 8855355975473992138780) (lf 18143888236557) (lf 18143888236557)) (node (lf 7449731147) (lf 9150612004428334268512) (lf 7449731147) (lf 7449731147)) (node (lf 62129856913457) (lf 855771894291628044) (lf 62129856913457) (lf 62129856913457)) (lf 102264782405656)) (node (node (lf 15637815433) (lf 9371999926323713490988) (lf 15637815433) (lf 15637815433)) (node (lf 66526426882073) (lf 1130534358420930582) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153058410315284712) (lf 855765298027413524) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 139650191573046))) (node (node (node (lf 73735) (lf 8855139800492854706200) (lf 73735) (lf 73735)) (node (lf 8120606745) (lf 8486457139288823463994) (lf 8120606745) (lf 8120606745)) (node (lf 6913040483) (lf 1130525566756962392) (lf 6913040483) (lf 6913040483)) (node (lf 3293473) (lf 1071946878649974820) (lf 3293473) (lf 3293473))) (node (node (lf 14362542231) (lf 8412724187497681911832) (lf 14362542231) (lf 14362542231)) (node (lf 14564335815) (lf 9150611997831264501844) (lf 14564335815) (lf 14564335815)) (node (lf 1908965) (lf 7305766411889671651336) (lf 1908965) (lf 1908965)) (node (lf 3318163) (lf 8560289157077627813956) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 8634058096983858167836) (lf 4228112411) (lf 4228112411)) (node (lf 5839167571) (lf 9150666050922397696102) (lf 5839167571) (lf 5839167571)) (node (lf 9445818463007429755056) (lf 104458571202572) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 918820090991050759)) (node (node (lf 26941055131685) (lf 7896161325630509187124) (lf 26941055131685) (lf 26941055131685)) (node (lf 16711885015) (lf 1130500274231050272) (lf 16711885015) (lf 16711885015)) (node (lf 1720444884563640382) (lf 972859988790034454) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 128656551526476))) (node (node (node (lf 139271) (lf 8412526029114077249560) (lf 139271) (lf 139271)) (node (lf 69823216705591) (lf 9371981919621785370682) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003074085041039229124) (lf 1044909887320064008) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522861) (lf 8781505954281794551846) (lf 3522861) (lf 3522861))) (node (node (lf 1677893641) (lf 8043555121041219354652) (lf 1677893641) (lf 1677893641)) (node (lf 1044953874766020804) (lf 8855419057754612645974) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 15906726117) (lf 8560262102494514708488) (lf 15906726117) (lf 15906726117)) (lf 3539307)) (node (node (lf 2885984291) (lf 8264952087519248678956) (lf 2885984291) (lf 2885984291)) (node (lf 117112149942421) (lf 1130517864806744072) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859763) (lf 7969669061156398088212) (lf 1859763) (lf 1859763)) (lf 119858310889516)) (node (node (lf 4228243495) (lf 8634085131775761973300) (lf 4228243495) (lf 4228243495)) (node (lf 6107586635) (lf 137999849963558) (lf 6107586635) (lf 6107586635)) (node (lf 17248952545) (lf 87965896540186) (lf 17248952545) (lf 17248952545)) (lf 126458199326806))) (node (node (node (lf 3288604689) (lf 8043618169236979400728) (lf 3288604689) (lf 3288604689)) (node (lf 17181425840) (lf 8486484170782192386124) (lf 17181425840) (lf 17181425840)) (node (lf 131407277777063) (lf 8559964864919107715080) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391803) (lf 891820483057057834) (lf 3391803) (lf 3391803))) (node (node (lf 972861642219094152) (lf 8412535038512355262492) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 44535388921869) (lf 8855446081551400173658) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324303) (lf 1044916484389896204) (lf 69826438324303) (lf 69826438324303)) (lf 3449251)) (node (node (lf 10846928735012479320070) (lf 8265105209906579554348) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 135804250415255) (lf 16844931084) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798647) (lf 7969714097152671875092) (lf 7986798647) (lf 7986798647)) (lf 126455917625396)) (node (node (lf 12282405043) (lf 8043735279319965663286) (lf 12282405043) (lf 12282405043)) (node (lf 630813) (lf 1130507971886301232) (lf 630813) (lf 630813)) (node (lf 3293449) (lf 107757106135066) (lf 3293449) (lf 3293449)) (lf 131956428636256)))) (node (node (node (node (lf 548883) (lf 6346382606463792283672) (lf 548883) (lf 548883)) (node (lf 105015642742935) (lf 9371954895824997842998) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690018337) (lf 1130517868967493702) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293463) (lf 936836688792600608) (lf 3293463) (lf 3293463))) (node (node (lf 116558702772373) (lf 9371900836136794882072) (lf 116558702772373) (lf 116558702772373)) (node (lf 56630687948871) (lf 8634058127770183745620) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257893) (lf 747672309900558344) (lf 15638257893) (lf 15638257893)) (node (lf 3244363) (lf 1044931877553127472) (lf 3244363) (lf 3244363))) (node (node (lf 18143888187405) (lf 8265096193911231774748) (lf 18143888187405) (lf 18143888187405)) (node (lf 1712209) (lf 9150621011627589025888) (lf 1712209) (lf 1712209)) (node (lf 1657386792662138928) (lf 972867685371379724) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 119856968712216)) (node (node (lf 127554490237064) (lf 8043600170231632674868) (lf 127554490237064) (lf 127554490237064)) (node (lf 66526963769369) (lf 16844668954) (lf 66526963769369) (lf 66526963769369)) (node (lf 2089211) (lf 8560262109091584475156) (lf 2089211) (lf 2089211)) (lf 123157785346106))) (node (node (node (lf 1122313) (lf 7527046284777389129752) (lf 1122313) (lf 1122313)) (node (lf 171531867422744) (lf 8265105217603160948794) (lf 171531867422744) (lf 171531867422744)) (node (lf 15504023779) (lf 1130534363923857512) (lf 15504023779) (lf 15504023779)) (node (lf 3162407) (lf 855774094120435748) (lf 3162407) (lf 3162407))) (node (node (lf 1253401) (lf 9371954879332323426328) (lf 1253401) (lf 1253401)) (node (lf 14564253833) (lf 9150621005030519259220) (lf 14564253833) (lf 14564253833)) (node (lf 2040041) (lf 7305793433487435923464) (lf 2040041) (lf 2040041)) (node (lf 3424613) (lf 8781650087062056714310) (lf 3424613) (lf 3424613))) (node (node (lf 6375858207) (lf 8412724189696705167388) (lf 6375858207) (lf 6375858207)) (node (lf 6107586627) (lf 9372063010803357253738) (lf 6107586627) (lf 6107586627)) (node (lf 2023669) (lf 108856617779212) (lf 2023669) (lf 2023669)) (lf 119857237147676)) (node (node (lf 1351106279510458404) (lf 8634031088580233429044) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 136904298930389) (lf 1130522264463933472) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204310388959) (lf 8191210135125922136086) (lf 140204310388959) (lf 140204310388959)) (lf 117661971955796))) (node (node (node (lf 253959) (lf 7527091320773662916632) (lf 253959) (lf 253959)) (node (lf 11732696719070832476190) (lf 8043735291414593568844) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1892455) (lf 666607516607741960) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 972868784883318822) (lf 3309873) (lf 3309873))) (node (node (lf 48930482233353) (lf 7822230220953321111580) (lf 48930482233353) (lf 48930482233353)) (node (lf 1044953874766020744) (lf 8486511197877514797142) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 16175177933) (lf 720657306387382284) (lf 16175177933) (lf 16175177933)) (lf 3408241)) (node (node (lf 1351717) (lf 8264961094718503436332) (lf 1351717) (lf 1351717)) (node (lf 9002984002601856041108) (lf 1130534357481406472) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007269) (lf 81366679240724) (lf 2007269) (lf 2007269)) (lf 128654404042796)) (node (node (lf 62125695672337) (lf 9371981916323250487348) (lf 62125695672337) (lf 62125695672337)) (node (lf 16779034843) (lf 1130531060959739942) (lf 16779034843) (lf 16779034843)) (node (lf 3187075) (lf 91264431472666) (lf 3187075) (lf 3187075)) (lf 139652339056726))) (node (node (node (lf 1812111379) (lf 8043699234030272217112) (lf 1812111379) (lf 1812111379)) (node (lf 5033730115) (lf 9371927886321861476428) (lf 5033730115) (lf 5033730115)) (node (lf 131407143297191) (lf 891787497707880456) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162431) (lf 1071965570347876394) (lf 3162431) (lf 3162431))) (node (node (lf 32437673631771) (lf 7822257242551085383708) (lf 32437673631771) (lf 32437673631771)) (node (lf 44535388872717) (lf 8855464095949909688410) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090855) (lf 882787994900283404) (lf 132507192090855) (lf 132507192090855)) (lf 3416479)) (node (node (lf 88859811120685952352403462) (lf 8634058105779951190060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 122609976533143) (lf 137998641610772) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130775) (lf 6493992585651732906004) (lf 16712130775) (lf 16712130775)) (lf 139650057355316)) (node (node (lf 3557187605) (lf 8634031089679745056822) (lf 3557187605) (lf 3557187605)) (node (lf 69825498701911) (lf 1130517867491098672) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244301) (lf 118753161986074) (lf 3244301) (lf 3244301)) (lf 128658162139236)))) (node (node (node (node (lf 1409359877) (lf 7526974227183351070744) (lf 1409359877) (lf 1409359877)) (node (lf 1107989974220161190) (lf 9150639002936354357302) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123710025179345) (lf 1130534361642156102) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244315) (lf 1071944679626981408) (lf 3244315) (lf 3244315))) (node (node (lf 1237015) (lf 8634040080386325397528) (lf 1237015) (lf 1237015)) (node (lf 12027736550504854511622) (lf 8412724220483030745172) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16175145191) (lf 8781397851398063046664) (lf 16175145191) (lf 16175145191)) (node (lf 3244369) (lf 8560289146082511536176) (lf 3244369) (lf 3244369))) (node (node (lf 1310877) (lf 8855392004271011168284) (lf 1310877) (lf 1310877)) (node (lf 12396716465226540220432) (lf 9371999954911015813216) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507192074449) (lf 4966400012) (lf 132507192074449) (lf 132507192074449)) (lf 128653061865496)) (node (node (lf 58827026571307) (lf 8855256909476329340980) (lf 58827026571307) (lf 58827026571307)) (node (lf 12691900407449987498008) (lf 16844931098) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2105595) (lf 82468338352150) (lf 2105595) (lf 2105595)) (lf 136351925076026))) (node (node (node (lf 1188963496369373188) (lf 8264916047727113371672) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1414164371814629418) (lf 8855419042361449857082) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1876069) (lf 738665108095467528) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 8781695104366632828964) (lf 3309863) (lf 3309863))) (node (node (lf 18143619768329) (lf 9371981900930087698456) (lf 18143619768329) (lf 18143619768329)) (node (lf 14027366537) (lf 9371999948313946046548) (lf 14027366537) (lf 14027366537)) (node (lf 1630363545429098570) (lf 8191246156226359771144) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3408231) (lf 1071978764487606346) (lf 3408231) (lf 3408231))) (node (node (lf 10625756950164884652056) (lf 9150593952646429409308) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 119861130461395) (lf 137997836304392) (lf 119861130461395) (lf 119861130461395)) (node (lf 2056439) (lf 127550328750092) (lf 2056439) (lf 2056439)) (lf 128653330300956)) (node (node (lf 129754184655012) (lf 8265105214304626065460) (lf 129754184655012) (lf 129754184655012)) (node (lf 136903762026649) (lf 1130500274499485732) (lf 136903762026649) (lf 136903762026649)) (node (lf 9445881521099733975230) (lf 8191327228716233981974) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 126458065109076))) (node (node (node (lf 9961593105864873607174) (lf 8264961083723387158552) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 17114325175) (lf 8634031101774372962380) (lf 17114325175) (lf 17114325175)) (node (lf 57731273252903) (lf 6124994647185017716744) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424565) (lf 8560262118987189125158) (lf 3424565) (lf 3424565))) (node (node (lf 84122774184073) (lf 8633886960198017777692) (lf 84122774184073) (lf 84122774184073)) (node (lf 58829979607107) (lf 9150621006130030886998) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906480301) (lf 792714901499052044) (lf 15906480301) (lf 15906480301)) (lf 3359091)) (node (node (lf 10773132750418740527108) (lf 7822338316140471222316) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 52232775721031) (lf 16844537868) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523817079) (lf 972858889278275604) (lf 8523817079) (lf 8523817079)) (lf 100067638165556)) (node (node (lf 1369155862660497424) (lf 8264979114614571089974) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 745557) (lf 138001863180330) (lf 745557) (lf 745557)) (node (lf 3293443) (lf 118753161723930) (lf 3293443) (lf 3293443)) (lf 1053962166686400519))) (node (node (node (lf 1220629) (lf 8633995044390051610648) (lf 1220629) (lf 1220629)) (node (lf 46734412128323) (lf 8855446073854818779212) (lf 46734412128323) (lf 46734412128323)) (node (lf 9076843046387410583718) (lf 7305631303900850290696) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309887) (lf 127550328750122) (lf 3309887) (lf 3309887))) (node (node (lf 32437673615379) (lf 8633913981795782049820) (lf 32437673615379) (lf 32437673615379)) (node (lf 15839396045) (lf 9371981937213971415130) (lf 15839396045) (lf 15839396045)) (node (lf 1144046262788374758) (lf 91262015455244) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3441023)) (node (node (lf 11208532105) (lf 9150593961442522431532) (lf 11208532105) (lf 11208532105)) (node (lf 9076770979996205891734) (lf 137998775959574) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783927) (lf 747678906970325012) (lf 17114783927) (lf 17114783927)) (lf 117659958689846)) (node (node (lf 134152566751396) (lf 9150548930943806783542) (lf 134152566751396) (lf 134152566751396)) (node (lf 123710025195735) (lf 1130512370872401982) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211535) (lf 1044953867785797658) (lf 3211535) (lf 3211535)) (lf 1053968763756265479)))) (node (node (node (node (lf 2483134469) (lf 8264843990133075312664) (lf 2483134469) (lf 2483134469)) (node (lf 9076653868811560468630) (lf 8486421110491804434490) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1153045214564909216) (lf 138004682096714) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178785) (lf 747687703063347236) (lf 3178785) (lf 3178785))) (node (node (lf 84023517546408279848181766) (lf 8265123213309972791320) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 14027382981) (lf 9150593983432754987092) (lf 14027382981) (lf 14027382981)) (node (lf 16175145189) (lf 74771757088776) (lf 16175145189) (lf 16175145189)) (node (lf 3227993) (lf 972881979022852158) (lf 3227993) (lf 3227993))) (node (node (lf 2214846487) (lf 8265105201110486532124) (lf 2214846487) (lf 2214846487)) (node (lf 132506252353741) (lf 9371981942711529554020) (lf 132506252353741) (lf 132506252353741)) (node (lf 9445818464107210014896) (lf 96761989693452) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 94568469331996)) (node (node (lf 10994736874783114616866) (lf 7822338320538517733428) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 119311441764505) (lf 138004279394330) (lf 119311441764505) (lf 119311441764505)) (node (lf 140754267570412) (lf 738672807227195414) (lf 140754267570412) (lf 140754267570412)) (lf 1008918473160097799))) (node (node (node (lf 42334217805837) (lf 7822230218754297856024) (lf 42334217805837) (lf 42334217805837)) (node (lf 16778772667) (lf 9150593969139103825978) (lf 16778772667) (lf 16778772667)) (node (lf 1603336999258325028) (lf 891787497707765768) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244331) (lf 1071947978161602598) (lf 3244331) (lf 3244331))) (node (node (lf 48929945346057) (lf 6641602571436743295004) (lf 48929945346057) (lf 48929945346057)) (node (lf 15638143185) (lf 8265123247394833252438) (lf 15638143185) (lf 15638143185)) (node (lf 137454927315179) (lf 972852292208902152) (lf 137454927315179) (lf 137454927315179)) (node (lf 3359083) (lf 8781650096957661364312) (lf 3359083) (lf 3359083))) (node (node (lf 15100813469) (lf 8855491083462813499420) (lf 15100813469) (lf 15100813469)) (node (lf 5973385237) (lf 1130500272620437512) (lf 5973385237) (lf 5973385237)) (node (lf 2056419) (lf 1044957166320730124) (lf 2056419) (lf 2056419)) (lf 98967589650476)) (node (node (lf 7449485359) (lf 8855419039062914973748) (lf 7449485359) (lf 7449485359)) (node (lf 16711884953) (lf 137999849701414) (lf 16711884953) (lf 16711884953)) (node (lf 2105599) (lf 8781650060673777647638) (lf 2105599) (lf 2105599)) (lf 139652204838996))) (node (node (node (lf 5435957261) (lf 9150404799263056248856) (lf 5435957261) (lf 5435957261)) (node (lf 17248542897) (lf 8043744298613848326220) (lf 17248542897) (lf 17248542897)) (node (lf 61029808136231) (lf 675614715862499336) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227961) (lf 1044931877552914474) (lf 3227961) (lf 3227961))) (node (node (lf 88520954912905) (lf 7527091322972686172188) (lf 88520954912905) (lf 88520954912905)) (node (lf 12175328519692063694914) (lf 9372026971011221946454) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 69826572574827) (lf 81368826675212) (lf 69826572574827) (lf 69826572574827)) (lf 3539315)) (node (node (lf 15369347237) (lf 8043735273822407524396) (lf 15369347237) (lf 15369347237)) (node (lf 119311441748119) (lf 16844668940) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800679) (lf 720657307058569236) (lf 8523800679) (lf 8523800679)) (lf 117659824472116)) (node (node (lf 1466419) (lf 8043699250522946633782) (lf 1466419) (lf 1466419)) (node (lf 794701) (lf 138003205521450) (lf 794701) (lf 794701)) (node (lf 3178761) (lf 104458571202586) (lf 3178761) (lf 3178761)) (lf 139652607492186))) (node (node (node (lf 46732801187861) (lf 7896161310237346398232) (lf 46732801187861) (lf 46732801187861)) (node (lf 15369609413) (lf 8265105231896812109908) (lf 15369609413) (lf 15369609413)) (node (lf 62129454243941) (lf 738665108498317320) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195205) (lf 1044957166320730154) (lf 3195205) (lf 3195205))) (node (node (lf 10404369013426501156891) (lf 8265060165114212745244) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 6376005711) (lf 9372026973210245202010) (lf 6376005711) (lf 6376005711)) (node (lf 139654084813030) (lf 118753161592844) (lf 139654084813030) (lf 139654084813030)) (lf 85772107743256)) (node (node (lf 15637733513) (lf 8634112148975479734316) (lf 15637733513) (lf 15637733513)) (node (lf 66526426882133) (lf 137998776221718) (lf 66526426882133) (lf 66526426882133)) (node (lf 2039929) (lf 1044916484390076436) (lf 2039929) (lf 2039929)) (lf 126456051843126)) (node (node (lf 3691405351) (lf 8634058111277509328950) (lf 3691405351) (lf 3691405351)) (node (lf 123160269373654) (lf 1130525565012131902) (lf 123160269373654) (lf 123160269373654)) (node (lf 3326223) (lf 747685504040091680) (lf 3326223) (lf 3326223)) (lf 139653412798566))))) (node (node (node (node (node (lf 548869) (lf 136355548954736) (lf 548869) (lf 548869)) (node (lf 34638307581975) (lf 8634085132875273601078) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 1130531062973005892) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 7969849211738563002400) (lf 3211543) (lf 3211543))) (node (node (lf 117110136316053) (lf 8634031073187070640152) (lf 117110136316053) (lf 117110136316053)) (node (lf 47834057990211) (lf 8265123246295321624660) (lf 47834057990211) (lf 47834057990211)) (node (lf 1621361844068098150) (lf 6494001586253917896712) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3293511) (lf 936845484885622832) (lf 3293511) (lf 3293511))) (node (node (lf 15944730714125) (lf 9150503880653881835548) (lf 15944730714125) (lf 15944730714125)) (node (lf 6375989319) (lf 9371972933313251541088) (lf 6375989319) (lf 6375989319)) (node (lf 62129856716849) (lf 87965896540172) (lf 62129856716849) (lf 62129856716849)) (lf 112160387203096)) (node (node (lf 96768164659336) (lf 9372026947921477763116) (lf 96768164659336) (lf 96768164659336)) (node (lf 66526963769429) (lf 137999446966298) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058410315284696) (lf 936830091722833940) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 112162668904506))) (node (node (node (lf 188423) (lf 9150287705672744402968) (lf 188423) (lf 188423)) (node (lf 171527438237720) (lf 8855392020763685584954) (lf 171527438237720) (lf 171527438237720)) (node (lf 7181475939) (lf 1130534362850115672) (lf 7181475939) (lf 7181475939)) (node (lf 3195173) (lf 792723699337134116) (lf 3195173) (lf 3195173))) (node (node (lf 117659959230615) (lf 8486511163792654336024) (lf 117659959230615) (lf 117659959230615)) (node (lf 15638077639) (lf 9371972926716181774420) (lf 15638077639) (lf 15638077639)) (node (lf 16712081641) (lf 855758700957646856) (lf 16712081641) (lf 16712081641)) (node (lf 3342687) (lf 1071965570347909190) (lf 3342687) (lf 3342687))) (node (node (lf 6375596059) (lf 8855419025868775440412) (lf 6375596059) (lf 6375596059)) (node (lf 6107603027) (lf 9372063008604333998182) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 972881979022753804) (lf 974947) (lf 974947)) (lf 112160655638556)) (node (node (lf 26941055131661) (lf 8043735278220454035508) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564384921) (lf 1130507970812559392) (lf 14564384921) (lf 14564384921)) (node (lf 1720444884563509310) (lf 999881586956910614) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 131955086458956))) (node (node (node (lf 253969) (lf 8633886957998994522136) (lf 253969) (lf 253969)) (node (lf 69823216705583) (lf 8855491099955487916090) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074085041039229092) (lf 5534689829625983565832) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178801) (lf 882796791396335654) (lf 3178801) (lf 3178801))) (node (node (lf 48929945329673) (lf 8264916049926136627228) (lf 48929945329673) (lf 48929945329673)) (node (lf 972891882010476680) (lf 9150566962934502342742) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15906726093) (lf 8560289124092278980616) (lf 15906726093) (lf 15906726093)) (lf 3244399)) (node (node (lf 2886000675) (lf 8486313016404165951532) (lf 2886000675) (lf 2886000675)) (node (lf 119311307415701) (lf 1130522262853320712) (lf 119311307415701) (lf 119311307415701)) (node (lf 1728691) (lf 8559964871516177481748) (lf 1728691) (lf 1728691)) (lf 123156845821996)) (node (node (lf 7449468967) (lf 8855446060660679245876) (lf 7449468967) (lf 7449468967)) (node (lf 6107521051) (lf 1130517866820010022) (lf 6107521051) (lf 6107521051)) (node (lf 2105585) (lf 972865486348091418) (lf 2105585) (lf 2105585)) (lf 128657222615126))) (node (node (node (lf 5436088337) (lf 8264979098121896673304) (lf 5436088337) (lf 5436088337)) (node (lf 17181425824) (lf 8634058123372137234508) (lf 17181425824) (lf 17181425824)) (node (lf 128108608413863) (lf 747672307484540936) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440955) (lf 107757106135082) (lf 3440955) (lf 3440955))) (node (node (lf 972865490711134344) (lf 8633895967397272535068) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 42336231399437) (lf 9150593986731289870426) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324271) (lf 1071938082556772364) (lf 69826438324271) (lf 69826438324271)) (lf 3473785)) (node (node (lf 10847144907794593103878) (lf 8486466138791496826924) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 122609976631495) (lf 138002668584972) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986667575) (lf 8560009907512451268628) (lf 7986667575) (lf 7986667575)) (lf 128654940913716)) (node (node (lf 12550840499) (lf 8265096208204882935862) (lf 12550840499) (lf 12550840499)) (node (lf 1826911) (lf 1130511270421233712) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 1044942872669356058) (lf 3326217) (lf 3326217)) (lf 136354475212896)))) (node (node (node (node (lf 548899) (lf 6641530511643681980440) (lf 548899) (lf 548899)) (node (lf 135802505322647) (lf 8634103147273783115830) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332689952801) (lf 1130522267014070342) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326231) (lf 972865486348435488) (lf 3326231) (lf 3326231))) (node (node (lf 116560313385109) (lf 8043744270026546003992) (lf 116560313385109) (lf 116560313385109)) (node (lf 12027664488512300269574) (lf 8855419056655101018196) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257893) (lf 7674593206973476683784) (lf 15638257893) (lf 15638257893)) (node (lf 3342667) (lf 8191291214212866113584) (lf 3342667) (lf 3342667))) (node (node (lf 2214830093) (lf 8412670146501176623132) (lf 2214830093) (lf 2214830093)) (node (lf 62127843434573) (lf 9371981940512506298464) (lf 62127843434573) (lf 62127843434573)) (node (lf 1657386792661942320) (lf 1044925280483049484) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 123155503644696)) (node (node (lf 127555161342088) (lf 8264961099116549947444) (lf 127555161342088) (lf 127555161342088)) (node (lf 12691900407449987498068) (lf 138000520839194) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2056427) (lf 8781623037976501747732) (lf 2056427) (lf 2056427)) (lf 126456320278586))) (node (node (node (lf 9739988966106397196292) (lf 7822194189957278826520) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1531963) (lf 8265123232001670463546) (lf 1531963) (lf 1531963)) (node (lf 15772459235) (lf 666607512983797768) (lf 15772459235) (lf 15772459235)) (node (lf 3211559) (lf 936838887815856164) (lf 3211559) (lf 3211559))) (node (node (lf 18143619768341) (lf 8634112137980363456536) (lf 18143619768341) (lf 18143619768341)) (node (lf 15637995657) (lf 9371981933915436531796) (lf 15637995657) (lf 15637995657)) (node (lf 1925227) (lf 882780298721918984) (lf 1925227) (lf 1925227)) (node (lf 3457381) (lf 999917870841004106) (lf 3457381) (lf 3457381))) (node (node (lf 1318945) (lf 8486511165991677591580) (lf 1318945) (lf 1318945)) (node (lf 14430150867) (lf 9372063014101892137072) (lf 14430150867) (lf 14430150867)) (node (lf 2056437) (lf 114354578604044) (lf 2056437) (lf 2056437)) (lf 123155772080156)) (node (node (lf 11812577444) (lf 8855392017465150701620) (lf 11812577444) (lf 11812577444)) (node (lf 123709622493337) (lf 1130525562998865952) (lf 123709622493337) (lf 123709622493337)) (node (lf 140203773386943) (lf 8781505945485701529622) (lf 140203773386943) (lf 140203773386943)) (lf 119860995244116))) (node (node (node (lf 385055) (lf 7822239225953552613400) (lf 385055) (lf 385055)) (node (lf 11732696719070564040734) (lf 8265096220299510841420) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 61029942616135) (lf 7969660047360073564168) (lf 61029942616135) (lf 61029942616135)) (node (lf 3326257) (lf 999890383050194982) (lf 3326257) (lf 3326257))) (node (node (lf 5972959257) (lf 8043591149838238384156) (lf 5972959257) (lf 5972959257)) (node (lf 1044953874766004360) (lf 8855446079352376918102) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16175177901) (lf 738671705165299724) (lf 16175177901) (lf 16175177901)) (lf 3441009)) (node (node (lf 55528894275619) (lf 8633895976193365557292) (lf 55528894275619) (lf 55528894275619)) (node (lf 1098995421161226388) (lf 134700106678284) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007253) (lf 855765297221812244) (lf 2007253) (lf 2007253)) (lf 131952938975276)) (node (node (lf 1369121227842879504) (lf 9371999930721760002100) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16779010258) (lf 1130534359494672422) (lf 16779010258) (lf 16779010258)) (node (lf 3195139) (lf 999890383049900058) (lf 3195139) (lf 3195139)) (lf 123159932829786))) (node (node (node (lf 1812127763) (lf 8265060162915189489688) (lf 1812127763) (lf 1812127763)) (node (lf 5033746499) (lf 8412724216084984234060) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266394310) (lf 74771756957704) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211583) (lf 114354578604074) (lf 3211583) (lf 3211583))) (node (node (lf 50029859676187) (lf 7896044218846057807900) (lf 50029859676187) (lf 50029859676187)) (node (lf 130306155323589) (lf 9150612001129799385178) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203907735787) (lf 82468338319372) (lf 140203907735787) (lf 140203907735787)) (lf 3359103)) (node (node (lf 15503646887) (lf 9150566939844758159404) (lf 15503646887) (lf 15503646887)) (node (lf 9076798002144061571270) (lf 137998775828502) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130743) (lf 7010501419716539875348) (lf 16712130743) (lf 16712130743)) (lf 102266795671606)) (node (node (lf 3557072917) (lf 9150539923744552026166) (lf 3557072917) (lf 3557072917)) (node (lf 69825364451415) (lf 1130525564072607792) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260685) (lf 122052099522586) (lf 3260685) (lf 3260685)) (lf 131956697071716)))) (node (node (node (node (lf 2483101701) (lf 7822122132363240767512) (lf 2483101701) (lf 2483101701)) (node (lf 1107989974220161174) (lf 9371999931821271629878) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123710025179297) (lf 138002668585034) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277083) (lf 8560226086891635212320) (lf 3277083) (lf 3277083))) (node (node (lf 47832447000599) (lf 8855401009271242670104) (lf 47832447000599) (lf 47832447000599)) (node (lf 98531217821735768159698950) (lf 8486511196778003169364) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016103) (lf 792708304429465608) (lf 16712016103) (lf 16712016103)) (node (lf 3342673) (lf 882809985535868990) (lf 3342673) (lf 3342673))) (node (node (lf 1286292) (lf 9150539909450900865052) (lf 1286292) (lf 1286292)) (node (lf 12396716473473078771728) (lf 9150666047623862812768) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507192074417) (lf 118753161723916) (lf 132507192074417) (lf 132507192074417)) (lf 131951596797976)) (node (node (lf 58827831877675) (lf 9371765743541136310324) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709622509781) (lf 138002668584986) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056429) (lf 999881586956779542) (lf 2056429) (lf 2056429)) (lf 139650460008506))) (node (node (node (lf 1188963496839159814) (lf 9150359763266782461976) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1414164371814629402) (lf 9371927876426256826426) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 57731139018789) (lf 747672307484426248) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326247) (lf 855775192826593318) (lf 3326247) (lf 3326247))) (node (node (lf 2214797335) (lf 9150638986443679940632) (lf 2214797335) (lf 2214797335)) (node (lf 15638143173) (lf 9150666041026793046100) (lf 15638143173) (lf 15638143173)) (node (lf 1630363545429098538) (lf 8560181037701221892104) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457383) (lf 8560262142076933308496) (lf 3457383) (lf 3457383))) (node (node (lf 10625756950164884619280) (lf 9371954881531346681884) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1744981) (lf 1130491476527284232) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 130849266286604) (lf 2023651) (lf 2023651)) (lf 131951865233436)) (node (node (lf 3288719403) (lf 9371909858729212428340) (lf 3288719403) (lf 3288719403)) (node (lf 16711950553) (lf 1130525563267301412) (lf 16711950553) (lf 16711950553)) (node (lf 17249067257) (lf 8560262110191096102934) (lf 17249067257) (lf 17249067257)) (lf 128657088397396))) (node (node (node (lf 1140957193) (lf 8412535036313332006936) (lf 1140957193) (lf 1140957193)) (node (lf 140200551866551) (lf 8855392030659290234956) (lf 140200551866551) (lf 140200551866551)) (node (lf 61029808365639) (lf 675614713715015688) (lf 61029808365639) (lf 61029808365639)) (node (lf 3473717) (lf 8560289140584953397286) (lf 3473717) (lf 3473717))) (node (node (lf 119307280507029) (lf 8855247889082935050268) (lf 119307280507029) (lf 119307280507029)) (node (lf 12175256455500821782594) (lf 9371981935014948159574) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 8855504637150434525356) (lf 855765297221763084) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3391859)) (node (node (lf 10773348923200854310916) (lf 8043699245025388494892) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48934106488855) (lf 137999446966284) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 1044916484389945364) (lf 8121147495) (lf 8121147495)) (lf 102266661453876)) (node (node (lf 1450157) (lf 8486340043499488362550) (lf 1450157) (lf 1450157)) (node (lf 745549) (lf 138001997414442) (lf 745549) (lf 745549)) (node (lf 3318163) (lf 122052099260442) (lf 3318163) (lf 3318163)) (lf 128657491050586))) (node (node (node (lf 29139004497941) (lf 8855355973274968883224) (lf 29139004497941) (lf 29139004497941)) (node (lf 55531042086981) (lf 9150593979034708475980) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266164902) (lf 720650712136286216) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 130849266286634) (lf 3350935) (lf 3350935))) (node (node (lf 50031738740763) (lf 7822338307344378200092) (lf 50031738740763) (lf 50031738740763)) (node (lf 15839371460) (lf 8855491117547673960538) (lf 15839371460) (lf 15839371460)) (node (lf 1144046262788374758) (lf 2818785292) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3473791)) (node (node (lf 15637733541) (lf 8634103141776224976940) (lf 15637733541) (lf 15637733541)) (node (lf 9076798001593970114710) (lf 1130500273559961622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 8560036929110215540756) (lf 16577781975) (lf 16577781975)) (lf 119858981978166)) (node (node (lf 134152566751380) (lf 8265123229802647207990) (lf 134152566751380) (lf 134152566751380)) (node (lf 140202833862875) (lf 138001460576318) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244303) (lf 1071975465952673818) (lf 3244303) (lf 3244303)) (lf 128658296356966)))) (node (node (node (node (lf 4630618117) (lf 8412417942723020161048) (lf 4630618117) (lf 4630618117)) (node (lf 3691421721) (lf 8043735281518988918842) (lf 3691421721) (lf 3691421721)) (node (lf 1153045214564843680) (lf 1130522267685158992) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3211553) (lf 90164919877668) (lf 3211553) (lf 3211553))) (node (node (lf 84023517546408279781031942) (lf 8412697165899917639704) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14564253893) (lf 9371954912317672259668) (lf 14564253893) (lf 14564253893)) (node (lf 16175145189) (lf 999873890375516168) (lf 16175145189) (lf 16175145189)) (node (lf 3277145) (lf 999903577189728318) (lf 3277145) (lf 3277145))) (node (node (lf 4228128799) (lf 8265123215508996046876) (lf 4228128799) (lf 4228128799)) (node (lf 16175079633) (lf 9371999957110039068772) (lf 16175079633) (lf 16175079633)) (node (lf 8892402629997261095088) (lf 972874282441244684) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 98966515908636)) (node (node (lf 10994736881380318609451) (lf 8043699249423435006004) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 15101272279) (lf 138004682096666) (lf 15101272279) (lf 15101272279)) (node (lf 2089087) (lf 747680006481952790) (lf 2089087) (lf 2089087)) (lf 123158993305676))) (node (node (node (lf 9887652997286160605188) (lf 7896017195049270280216) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16778748082) (lf 9371954898024021098554) (lf 16778748082) (lf 16778748082)) (node (lf 1603338648727093284) (lf 74771756843016) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3260715) (lf 792724798848761894) (lf 3260715) (lf 3260715))) (node (node (lf 5972893719) (lf 6715389547731715719196) (lf 5972893719) (lf 5972893719)) (node (lf 14564335753) (lf 8412697199984778100822) (lf 14564335753) (lf 14564335753)) (node (lf 137454793089250) (lf 999873890375778312) (lf 137454793089250) (lf 137454793089250)) (node (lf 3391851) (lf 8781695132953935151192) (lf 3391851) (lf 3391851))) (node (node (lf 15100813465) (lf 9371999917527620468764) (lf 15100813465) (lf 15100813465)) (node (lf 48933972254741) (lf 1130507969201946632) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 675621309711040532) (lf 2056403) (lf 2056403)) (lf 100067101294636)) (node (node (lf 3154468903) (lf 9150566944242804670516) (lf 3154468903) (lf 3154468903)) (node (lf 9150593986187843240088) (lf 1130500274633703462) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 17249018097) (lf 738678302235164698) (lf 17249018097) (lf 17249018097)) (lf 119861129461846))) (node (node (node (lf 2214731785) (lf 9371765728147973521432) (lf 2214731785) (lf 2214731785)) (node (lf 17248542881) (lf 8265105227498765598796) (lf 17248542881) (lf 17248542881)) (node (lf 108203214782563847118798918) (lf 7674521149379438624776) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277113) (lf 1071953475719790634) (lf 3277113) (lf 3277113))) (node (node (lf 119307817394325) (lf 7822239228152575868956) (lf 119307817394325) (lf 119307817394325)) (node (lf 1679437) (lf 8412724223781565628506) (lf 1679437) (lf 1679437)) (node (lf 69826572574823) (lf 936830091722391564) (lf 69826572574823) (lf 69826572574823)) (lf 3252619)) (node (node (lf 15369412773) (lf 8265096202707324796972) (lf 15369412773) (lf 15369412773)) (node (lf 122610110881991) (lf 138000520839180) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800663) (lf 7010483405318030360596) (lf 8523800663) (lf 8523800663)) (lf 119858847760436)) (node (node (lf 3691421747) (lf 8265060179407863906358) (lf 3691421747) (lf 3691421747)) (node (lf 794653) (lf 138003608223786) (lf 794653) (lf 794653)) (node (lf 3211529) (lf 972881979022753818) (lf 3211529) (lf 3211529)) (lf 125359358771296))) (node (node (node (lf 83417800140907063963435012) (lf 8043735262827291246616) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15369674949) (lf 8634040113371674230868) (lf 15369674949) (lf 15369674949)) (node (lf 66527500755045) (lf 6493992579054663139336) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162439) (lf 1071984262045827114) (lf 3162439) (lf 3162439))) (node (node (lf 10404369013426501148690) (lf 8412634117704157593628) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 7449747535) (lf 9372063002007264231514) (lf 7449747535) (lf 7449747535)) (node (lf 139654017663206) (lf 122052099129356) (lf 139654017663206) (lf 139654017663206)) (lf 94568200896536)) (node (node (lf 11879620745) (lf 8855473077860397006892) (lf 11879620745) (lf 11879620745)) (node (lf 48934106603545) (lf 1130517865746268182) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121032793) (lf 1071938082556952596) (lf 8121032793) (lf 8121032793)) (lf 128655075131446)) (node (node (lf 4228309031) (lf 8855419040162426601526) (lf 4228309031) (lf 4228309031)) (node (lf 1144037465621479638) (lf 1130531062570352702) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3178773) (lf 87965896622112) (lf 3178773) (lf 3178773)) (lf 1080992560946429959))))) (node (node (node (node (node (lf 286727) (lf 139654083887216) (lf 286727) (lf 286727)) (node (lf 105015642841255) (lf 8855446061760190873654) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510338137) (lf 1130534361507938372) (lf 6510338137) (lf 6510338137)) (node (lf 3227927) (lf 8560172043696106668064) (lf 3227927) (lf 3227927))) (node (node (lf 117110136348821) (lf 8855392002071987912728) (lf 117110136348821) (lf 117110136348821)) (node (lf 56630151012419) (lf 8412697198885266473044) (lf 56630151012419) (lf 56630151012419)) (node (lf 132506789404901) (lf 7010510420318724866056) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342663) (lf 972874282441457712) (lf 3342663) (lf 3342663))) (node (node (lf 1946378261) (lf 9371864809538799108124) (lf 1946378261) (lf 1946378261)) (node (lf 7449731143) (lf 8634112177562782056544) (lf 7449731143) (lf 7449731143)) (node (lf 62129454063665) (lf 972865486348091404) (lf 62129454063665) (lf 62129454063665)) (lf 116558433779736)) (node (node (lf 127555161342116) (lf 7527091336166825705524) (lf 127555161342116) (lf 127555161342116)) (node (lf 53332287332377) (lf 137999715434522) (lf 53332287332377) (lf 53332287332377)) (node (lf 1121531563521933528) (lf 972858889278668820) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 116560715481146))) (node (node (node (lf 319495) (lf 9371648634557661675544) (lf 319495) (lf 319495)) (node (lf 171531867439156) (lf 9150539925943575281722) (lf 171531867439156) (lf 171531867439156)) (node (lf 7181492323) (lf 1130531064717836382) (lf 7181492323) (lf 7181492323)) (node (lf 3227941) (lf 7969786163542802956324) (lf 3227941) (lf 3227941))) (node (node (lf 117659959230615) (lf 8855446045267516456984) (lf 117659959230615) (lf 117659959230615)) (node (lf 14027382921) (lf 8634112170965712289876) (lf 14027382921) (lf 14027382921)) (node (lf 16712081641) (lf 7969849198544423469064) (lf 16712081641) (lf 16712081641)) (node (lf 3375461) (lf 8560262136579375169606) (lf 3375461) (lf 3375461))) (node (node (lf 4228112407) (lf 9150566931048665137180) (lf 4228112407) (lf 4228112407)) (node (lf 5704933443) (lf 9150666053121420951658) (lf 5704933443) (lf 5704933443)) (node (lf 811059) (lf 107757106135052) (lf 811059) (lf 811059)) (lf 116558702215196)) (node (node (lf 24741897609229) (lf 8265096207105371308084) (lf 24741897609229) (lf 24741897609229)) (node (lf 136903762043033) (lf 1130512368859136032) (lf 136903762043033) (lf 136903762043033)) (node (lf 1720444884026638398) (lf 792716002755739670) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 136353133035596))) (node (node (node (lf 385041) (lf 8855247886883911794712) (lf 385041) (lf 385041)) (node (lf 69823216705567) (lf 9371999934020294885434) (lf 69823216705567) (lf 69823216705567)) (node (lf 9003056068993060733092) (lf 6124985639985762959368) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211569) (lf 891803990651093030) (lf 3211569) (lf 3211569))) (node (node (lf 5972893717) (lf 6715425576528734748700) (lf 5972893717) (lf 5972893717)) (node (lf 1044949476048404616) (lf 9371927891819419615318) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15906726061) (lf 675621309442588684) (lf 15906726061) (lf 15906726061)) (lf 3285391)) (node (node (lf 3422871587) (lf 7822239236948668891180) (lf 3422871587) (lf 3422871587)) (node (lf 1098997070630109380) (lf 1130525561388253192) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9224480056518695862450) (lf 8781325800401094754324) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 125355869110316)) (node (node (lf 7449600047) (lf 9150593965840568942644) (lf 7449600047) (lf 7449600047)) (node (lf 52232909840411) (lf 1130522264866586662) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105569) (lf 90164919828506) (lf 2105569) (lf 2105569)) (lf 131955757547606))) (node (node (node (lf 5436219409) (lf 7822338305145354944536) (lf 5436219409) (lf 5436219409)) (node (lf 17181311136) (lf 8855419052257054507084) (lf 17181311136) (lf 17181311136)) (node (lf 131407143526599) (lf 74769609474056) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473723) (lf 1071964470836232234) (lf 3473723) (lf 3473723))) (node (node (lf 972865490711117960) (lf 9150404801462079504412) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 5167996941) (lf 9371954915616207143002) (lf 5167996941) (lf 5167996941)) (node (lf 110620845065368920025317422) (lf 82465117093900) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3187075)) (node (node (lf 10847144912192639614982) (lf 9150548925446248644652) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 122609976631447) (lf 138003608223756) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114800375) (lf 8781370836397368541204) (lf 17114800375) (lf 17114800375)) (lf 131953475846196)) (node (node (lf 12550856883) (lf 8412670160794827784246) (lf 12550856883) (lf 12550856883)) (node (lf 53332690034775) (lf 1130512369932877872) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178765) (lf 108856617779226) (lf 3178765) (lf 3178765)) (lf 139653010145376)))) (node (node (node (node (lf 9518817198302440767492) (lf 6715317487938654404632) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 135801968320663) (lf 8634112154473037873206) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288977) (lf 1130525565549002822) (lf 6510288977) (lf 6510288977)) (node (lf 3162395) (lf 999887084515311648) (lf 3162395) (lf 3162395))) (node (node (lf 116560313417877) (lf 8265105198911463276568) (lf 116560313417877) (lf 116560313417877)) (node (lf 12027736546106338197510) (lf 9150566961834990714964) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803303) (lf 7969741112153366380552) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178833) (lf 8191327243009885143088) (lf 3178833) (lf 3178833))) (node (node (lf 10738704532) (lf 8486457122796149047324) (lf 10738704532) (lf 10738704532)) (node (lf 62128917192781) (lf 8855491120846208843872) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107241) (lf 91264431472652) (lf 132507192107241) (lf 132507192107241)) (lf 125354526933016)) (node (node (lf 127555161325704) (lf 8412535051706494795828) (lf 127555161325704) (lf 127555161325704)) (node (lf 12691792317210438565912) (lf 138001460477978) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2056411) (lf 8560289130689348747284) (lf 2056411) (lf 2056411)) (lf 128655343566906))) (node (node (node (lf 9739988966106397196292) (lf 7895981166252251250712) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 34638576050203) (lf 8486484160886587736122) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772475619) (lf 675614712372756488) (lf 15772475619) (lf 15772475619)) (node (lf 3227943) (lf 972867685371691044) (lf 3227943) (lf 3227943))) (node (node (lf 13745439023113) (lf 8855473066865280729112) (lf 13745439023113) (lf 13745439023113)) (node (lf 14564335813) (lf 8855491114249139077204) (lf 14564335813) (lf 14564335813)) (node (lf 61030076604459) (lf 8560172030501967134728) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539301) (lf 1044953867785797706) (lf 3539301) (lf 3539301))) (node (node (lf 10625473221738958618640) (lf 8634085118581622439964) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14698586323) (lf 137997836189704) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 118753161986060) (lf 2007251) (lf 2007251)) (lf 125354795368476)) (node (node (lf 129754184655012) (lf 9371900851529957670964) (lf 129754184655012) (lf 129754184655012)) (node (lf 16711885013) (lf 1130534359092019232) (lf 16711885013) (lf 16711885013)) (node (lf 9445881521099734106334) (lf 7674728322658879438870) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 123159530176596))) (node (node (node (lf 647199) (lf 7896026202248525037592) (lf 647199) (lf 647199)) (node (lf 12819325111) (lf 8412670172889455689804) (lf 12819325111) (lf 12819325111)) (node (lf 61029942616103) (lf 8559955857719852957704) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375413) (lf 1044926379994988582) (lf 3375413) (lf 3375413))) (node (node (lf 5972893705) (lf 8264952078723155656732) (lf 5972893705) (lf 5972893705)) (node (lf 58829979623499) (lf 9150593984532266614870) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676941) (lf 747678904554258444) (lf 15906676941) (lf 15906676941)) (lf 3457393)) (node (node (lf 55528894341157) (lf 8855256905078282829868) (lf 55528894341157) (lf 55528894341157)) (node (lf 1098997070629994644) (lf 137998641561612) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2007221) (lf 81368826724372) (lf 2007221) (lf 2007221)) (lf 136350985551916)) (node (node (lf 1369155862660497452) (lf 7822257256844736544822) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 137453853434066) (lf 138000520839210) (lf 137453853434066) (lf 137453853434066)) (node (lf 3219847) (lf 104457765732378) (lf 3219847) (lf 3219847)) (lf 125358956118106))) (node (node (node (lf 3422773267) (lf 8412634115505134338072) (lf 3422773267) (lf 3422773267)) (node (lf 97322144410151951708749891) (lf 8486511192379956658252) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9076870068535266394278) (lf 999873890375385096) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244351) (lf 118753161986090) (lf 3244351) (lf 3244351))) (node (node (lf 32437539397651) (lf 8043618171436002656284) (lf 32437539397651) (lf 32437539397651)) (node (lf 129756332400836) (lf 8634112174264247173210) (lf 129756332400836) (lf 129756332400836)) (node (lf 140203907735783) (lf 936831191234035724) (lf 140203907735783) (lf 140203907735783)) (lf 3383707)) (node (node (lf 15436529831) (lf 9371927868729675431980) (lf 15436529831) (lf 15436529831)) (node (lf 8191327264458147414166) (lf 1130491477466808342) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783975) (lf 738671707715567636) (lf 17114783975) (lf 17114783975)) (lf 112162400469046)) (node (node (lf 1387137825643986964) (lf 8043744286519220420662) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 105785658228184424664121374) (lf 1130531061630828592) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293453) (lf 127550328750106) (lf 3293453) (lf 3293453)) (lf 136354743648356)))) (node (node (node (node (lf 4630585349) (lf 7895909108658213191704) (lf 4630585349) (lf 4630585349)) (node (lf 1107986125593821334) (lf 7822338323837052616762) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123710025113761) (lf 138003205521482) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293467) (lf 8560262115688654241824) (lf 3293467) (lf 3293467))) (node (node (lf 84022336846697872777953286) (lf 9150548914451132366872) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15503909063) (lf 8634085149367948017748) (lf 15503909063) (lf 15503909063)) (node (lf 16712016103) (lf 855758700152176648) (lf 16712016103) (lf 16712016103)) (node (lf 3359063) (lf 891817184790626366) (lf 3359063) (lf 3359063))) (node (node (lf 10738704532) (lf 9371900838335818137628) (lf 10738704532) (lf 10738704532)) (node (lf 15101206733) (lf 9372026976508780085344) (lf 15101206733) (lf 15101206733)) (node (lf 132507191877809) (lf 127550328487948) (lf 132507191877809) (lf 132507191877809)) (lf 136349643374616)) (node (node (lf 58827831894059) (lf 7822257255745224917044) (lf 58827831894059) (lf 58827831894059)) (node (lf 14564384981) (lf 138003205521434) (lf 14564384981) (lf 14564384981)) (node (lf 2105581) (lf 720658408717680662) (lf 2105581) (lf 2105581)) (lf 116561923440716))) (node (node (node (lf 1253513) (lf 9371720692151699734552) (lf 1253513) (lf 1253513)) (node (lf 1414164371814563866) (lf 8412724206189379584058) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1603338648727339076) (lf 74769609359368) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3162411) (lf 882796790993469478) (lf 3162411) (lf 3162411))) (node (node (lf 48930482233367) (lf 9150666008041444212760) (lf 48930482233367) (lf 48930482233367)) (node (lf 14564237449) (lf 9372026969911710318676) (lf 14564237449) (lf 14564237449)) (node (lf 1630361895557480490) (lf 8781541966586139164680) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3178857) (lf 8560289163674697580624) (lf 3178857) (lf 3178857))) (node (node (lf 10625756950164750401552) (lf 8855464061865049227292) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5704933397) (lf 1130494775062216712) (lf 5704933397) (lf 5704933397)) (node (lf 2023635) (lf 999917870841004044) (lf 2023635) (lf 2023635)) (lf 136349911810076)) (node (node (lf 3288719399) (lf 8265123228703135580212) (lf 3288719399) (lf 3288719399)) (node (lf 15101272217) (lf 1130531060825522212) (lf 15101272217) (lf 15101272217)) (node (lf 17249067249) (lf 8781623039076013375510) (lf 17249067249) (lf 17249067249)) (lf 131955623329876))) (node (node (node (lf 2214731789) (lf 8633895965198249279512) (lf 2214731789) (lf 2214731789)) (node (lf 139650796044470) (lf 9150539935839179931724) (lf 139650796044470) (lf 139650796044470)) (node (lf 61029808365607) (lf 7231799291609604079624) (lf 61029808365607) (lf 61029808365607)) (node (lf 3522869) (lf 96761989693482) (lf 3522869) (lf 3522869))) (node (node (lf 88520954929289) (lf 9150395794262824747036) (lf 88520954929289) (lf 88520954929289)) (node (lf 12175328513094859710530) (lf 8855491115348650704982) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 1957999) (lf 882786895388639244) (lf 1957999) (lf 1957999)) (lf 3424627)) (node (node (lf 10773348927598900822020) (lf 8265060173910305767468) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 52232641372183) (lf 137999715434508) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147479) (lf 1071938082556821524) (lf 8121147479) (lf 8121147479)) (lf 112162266251316)) (node (node (lf 16174686381) (lf 8855274924974350483510) (lf 16174686381) (lf 16174686381)) (node (lf 745501) (lf 16844931114) (lf 745501) (lf 745501)) (node (lf 3350935) (lf 130849266024474) (lf 3350935) (lf 3350935)) (lf 131956025983066))) (node (node (node (lf 46731190542357) (lf 9150503878454858579992) (lf 46731190542357) (lf 46731190542357)) (node (lf 11953940561512599404548) (lf 9371954907919625748556) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9076870067985174806694) (lf 7969714090555602108424) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3547567) (lf 999917870841004074) (lf 3547567) (lf 3547567))) (node (node (lf 10404224882845128286226) (lf 7896125283639350624284) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 5436465227) (lf 9150639022727563657306) (lf 5436465227) (lf 5436465227)) (node (lf 131957436268774) (lf 104457765601292) (lf 131957436268774) (lf 131957436268774)) (lf 3539327)) (node (node (lf 11879637129) (lf 8855464070661142249516) (lf 11879637129) (lf 11879637129)) (node (lf 1777753) (lf 1130507970141470742) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 81368826855444) (lf 16577781943) (lf 16577781943)) (lf 123157516910646)) (node (node (lf 134152566636692) (lf 8412697182392592056374) (lf 134152566636692) (lf 134152566636692)) (node (lf 140202833862871) (lf 1130517868430622782) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260687) (lf 1044957166320730138) (lf 3260687) (lf 3260687)) (lf 131956831289446)))) (node (node (node (node (lf 2483200005) (lf 8486204919017992585240) (lf 2483200005) (lf 2483200005)) (node (lf 8120623157) (lf 8265096210403906191418) (lf 8120623157) (lf 8120623157)) (node (lf 1153045214162190496) (lf 1130525566220091472) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3244321) (lf 972867685371428900) (lf 3244321) (lf 3244321))) (node (node (lf 118209782161559) (lf 8634058094784834912280) (lf 118209782161559) (lf 118209782161559)) (node (lf 15637995717) (lf 8634103163766457532500) (lf 15637995717) (lf 15637995717)) (node (lf 16712016101) (lf 1071931485487185928) (lf 16712016101) (lf 16712016101)) (node (lf 3244383) (lf 1044939574134521918) (lf 3244383) (lf 3244383))) (node (node (lf 6375612447) (lf 8412697168098940895260) (lf 6375612447) (lf 6375612447)) (node (lf 131956429430988) (lf 8855491124144743727206) (lf 131956429430988) (lf 131956429430988)) (node (lf 9445818464107209818288) (lf 1044931877552914444) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 100066027552796)) (node (node (lf 10994736881380318601250) (lf 8265060178308352278580) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 136904298930391) (lf 1130494776672829472) (lf 136904298930391) (lf 136904298930391)) (node (lf 69826438225983) (lf 855766396733571094) (lf 69826438225983) (lf 69826438225983)) (lf 125358016593996))) (node (node (node (lf 9887797112474236461060) (lf 8043591147639215128600) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1564735) (lf 8634112156672061128762) (lf 1564735) (lf 1564735)) (node (lf 128108474179749) (lf 972852292208394248) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309867) (lf 855775193632063526) (lf 3309867) (lf 3309867))) (node (node (lf 18143619751945) (lf 7527046286976412385308) (lf 18143619751945) (lf 18143619751945)) (node (lf 15638077577) (lf 8486484176279750525014) (lf 15638077577) (lf 15638077577)) (node (lf 137454927306978) (lf 1044909887320571912) (lf 137454927306978) (lf 137454927306978)) (node (lf 3441003) (lf 8781695136252470034526) (lf 3441003) (lf 3441003))) (node (node (lf 123156108116120) (lf 9372026939125384740892) (lf 123156108116120) (lf 123156108116120)) (node (lf 5704818709) (lf 1130512367248523272) (lf 5704818709) (lf 5704818709)) (node (lf 2056371) (lf 675621310784782356) (lf 2056371) (lf 2056371)) (lf 102266124582956)) (node (node (lf 4228243499) (lf 9371927873127721943092) (lf 4228243499) (lf 4228243499)) (node (lf 1794139) (lf 1130507971215212582) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 87963749056538) (lf 17249018081) (lf 17249018081)) (lf 123159664394326))) (node (node (node (lf 3288473609) (lf 7822257240352062128152) (lf 3288473609) (lf 3288473609)) (node (lf 17248428193) (lf 8265123241897275113548) (lf 17248428193) (lf 17248428193)) (node (lf 108203214782563847118798886) (lf 7969669054559328321544) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309881) (lf 104458571202602) (lf 3309881) (lf 3309881))) (node (node (lf 720660063086346376) (lf 8043600157037493141532) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 44535388921925) (lf 8486511200076538052698) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856897103) (lf 972858889278226444) (lf 62129856897103) (lf 62129856897103)) (lf 3375481)) (node (node (lf 125356406571173) (lf 9150539918246993887276) (lf 125356406571173) (lf 125356406571173)) (node (lf 122610110881943) (lf 138001460477964) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800631) (lf 720657309206052884) (lf 8523800631) (lf 8523800631)) (lf 123157382692916)) (node (node (lf 3959857203) (lf 8412634131997808754742) (lf 3959857203) (lf 3959857203)) (node (lf 696397) (lf 138004279394346) (lf 696397) (lf 696397)) (node (lf 3227913) (lf 999903577189629978) (lf 3227913) (lf 3227913)) (lf 126458870415456))) (node (node (node (lf 83418980732527781374738436) (lf 8265096191712208519192) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 125908377247941) (lf 8855401042256591503444) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642343) (lf 738665110645800968) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211591) (lf 855780691190202416) (lf 3211591) (lf 3211591))) (node (node (lf 1286173) (lf 8486421093999130017820) (lf 1286173) (lf 1286173)) (node (lf 5302214727) (lf 8634103170363527299168) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 738678302235164684) (lf 1974385) (lf 1974385)) (lf 98966247473176)) (node (node (lf 15637815461) (lf 8855491092258906521644) (lf 15637815461) (lf 15637815461)) (node (lf 66526963769431) (lf 1130522263792844822) (lf 66526963769431) (lf 66526963769431)) (node (lf 1693419988264484952) (lf 792714903244111892) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 131953610063926)) (node (node (lf 4228309015) (lf 9371927874227233570870) (lf 4228309015) (lf 4228309015)) (node (lf 139653010940122) (lf 1130534361105285182) (lf 139653010940122) (lf 139653010940122)) (node (lf 3195157) (lf 1071944679626719264) (lf 3195157) (lf 3195157)) (lf 131957099724906))))))
set_option maxRecDepth 524288 in
private def p26829 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15f4281848492ef0a3c149826906a625dc15982bd180525de60082b718392596136828e8e8f163c2c585ce829b16442c5814d04ad173e1b58402829b001c025814d17d62ef45e78145038a009c0fc81630c5e17442fa8b5d12ca14fc29985cf00a6015c5d18747042d25961818be88e8f2d742c7858b0a7a14cc7688bed0612014c02a8b3b01ae0af43a380a28b9f163c2c58b8d024a04645f68ed1174505365de8bcf028a071401381f902c618bc2e885f516ba016c17e80531e1a2e340928bed0c66175434282fd004e163c2c5840306a20dac5f3845b0525001e02585910b16053400385cf04ae082c0b68f4912ee2d440908b528b9f012c00381c1029a16442c7858b1e62095c0fc820b02da173c4bb8b5112ca068c5ab8173165e3d5c17e830916ca3b445b34977834a25962c6858b0ea21d2c27087488b9f07042ca85930b1e162c5ae8b75004a2594768851f17d6016c17e805312ee17cc59d85cf02e605ec31c8bb317de069c0a18501033625f4270898492cb2dd40e08bed061225dc4b28b3a92ef0094008805501723d124b2cbed16ea16542c9853d0a7614cc296817302f62ecc28d844517de069c4bb843517ca0a845f3837506ae11344b2400780962f3c5ad8f471e6201640dd85910b163d6c12b81f904162dcc0038f5703522ce40b98bb09e8f16442c5825704163d1a7aec607012d3d6e2c7858b05fa0c245ec8ed117b93d660368b8a9eaf009402f80b900a617c42fa85cb0ba2176c3038a11805a000404b49d7807a07342f486478dd2191a4a7c5910b1a275c4a7819514213d567a880529ea71b743034f518c0e3d3e36e85f48c9717543254f4d9e9a2e640948b6c9e9b04840928b809e97001414740078376073478d8645000e00942e58b730c6e066c2578b7a9e932e340908b749e8f2e2c0908b7292f31b9c30149778b1a162c4ba897909b625da7a2c02d1e2f014c78b85da9e870d5c04e4f418d8e185279fc5d10c5e080478f4f3d836e009c78d4bb9977218aa79dc121012d3ce632281cc9e6b1b9c3154f318b26099a5b4c6e90c21012e02581d5029b16540d8404b97c2012c0a6825917e206945b44f2f8dce19f2790c6111e171ba42f945cd836a018c798414d975e05347978f34829b2f84785814d04162f340de8145004e07e45d78f210156033461280a306be30a478885cd1e53014c79485f89e6b2f84785814d04162f340de814503f22ebc79085cd1e693cde2c8858d02261ccc0ca87209e6b009c0b18f33825e18ac373861a9e6304bc0298f170c35053678581f9175e3c842c9853f0a662e0c01280b5042e099c0a680970c06172c30d8f2f025e01740bb8b4a9e5f2e740818b689e5b17442ef80349e57182436386309e3b025c016860317731b9c2ed496d8c3a251637485fe8097163c02587428e8f0a9c1b6404b97c2162c025875082a31bbc369404b809616442c5825703f2082c5e68027028a06f40b1862b0b9619143a38bf102a207323a3c259175e2da40898b9d02061c6a2e6cbaf00ae2da20a8cbf100b22da20a6c06d1739012e7958c291706012c4b687470b22162c29f8533047e095c0fc821702da2e740368151029a306c2c682d30e950536036814c82a300942c7858b013a025c1a880b5017a0ff478e8bae829b009430186050b96173c32c85cd1e5a057c4a28151177205340074f2d8a7e07a4775822502e602e45a5415182be25140a88bb8928b08941138945017a11f47874f2b98360f1c5ce4f2982c63c9e2ea86329e4b1bc435ec6eb0d793c8e31980530baa17e2025cf21175e09640258bf09e4304645ce404b8b22162c12b804d008a073432285cb0c5619f40254f1f828a058a025c1f9009e0134025858f0b162e740908125170630a41058403179a0d441b58163182600341464f1d882a309278dc1cd00a63c663228f178dce17c2788c301183525b64b685930a6614b42c1849f12db128c4b646cf8dea142c2ecc5d90d9d3c3e2a985a31d8b3b142bf496d92da16542c9853b0a5a110c3a78f0f0e9a0abc28c4f0f985614b42ca853b088614cc23f8749053a11b24b6cf0f0b1e3c4478b849f12be0f4c4b64f178b2614cc29685810e9d3c4629e852d1e213c5618582ee9e2705747754f1184fa0d1a787cc250afa128c6154f0d8a7e14cc10b4f0b8b22162c12b4f098b2a164c2c6858b03b213f428d4f078a9a09e41a345858a9a0e642c24f058ace15242558eee9e07027c10b4f018aa61692328c6eb0ca13bfe0408efd8a9e078c0fa448f8a9216f42474efb8a9a0cb41cd808306913be62b583a31def170477ac5490b091b5e36b8528891f123c2c04ef38a9212942c046978dde1a5a329c6e30ca5143e287859a8d93168428486ed0dde1b22778c54b068d3bbe2da85829ddb07c40444eeb8a9e07ca2c4c5bf0b113ba631586e70c8908f62c8823c8cd71b9c3354ee387f63b8c1b946838d063b9e36386089dcb07940f94ee387f615c41ff4ee18b82162276fc3bf0b163b445a34edd81a2022a76dc3b50b113b662a485670b093b5e2c5858d0b22291a76ac67d0dce1a3a5a3cb41078e2d1a769c5c70b350dbe14d836e9da3105c1ff4ecf8a7a3b36297859a9d971b84354c6eb0d513b2629e852f09a6166a763c5450a6e05b410b4ec58dbe3b0e37786ec9d833b0454c837b15993b061bf838514fd) (q (ReplayFast.packedGroup 6 0x18cc111857d0d46215c5cb860b01b203745b58b6c9323164c131494f8b26098c296853f0a66164c2c6817102fe084c2c18b9b1322284c0ec815d129e12045064a15970e27360d38b5283e708fc2c5858d142a3d7c5c381a3171a14b429f853b0a66162c2ca858d042607cc0bc89cd088a053c58e4f5f847e14fc29985931eb7084c0b882629eb3090c7ac823f0b26098c0b881fd17113d66296853f0a76162c2ca858d170e3bac4e6814f163a1114250821f165508de11a823703c2077c0c88f5916662d4c0d381a5170e05f45c64f59971e3d3e0118f4b04b22e1402e80c9044a197c32e86a30d8e178c318802d1e3e00545c48171170d3d2e5c681a516a53c062c5858d0a2613e2376c6ef0dda3c027a4cb8b095e2e4a5a3cb4716653d1e2c7858b0b2616542c68ed10a4613e27a2c06d15ad3c2e78581c90086162c2c985950b1a3cc427e84f908c206347a1c2a70a453cf60da81b717753cc629d85331e6212642394f318b16163427e4f0d89fe13e2785c1c90086162c2c6859104ae05b427e4edf804a2f745ea8f5902523d0a76bc3011785308e27e84f90922148a0e7c1cf16da04645b74b6b812e01b40348b6a983b014c785863898231b9c31b4bdf80a622bc78f4b518dba18ba594c61f15ef1b742ef4457804e115a574c30317852b5e01280531ea20272507c6ef0cc125ae227845b18211f4e1008a0e8b97066c273c6370b963ce2253c14102c9073e08d81211709010e0218007039d115e009802c839f16442c5853f0a66085c12b41cb88ae2f0a021c007039e010c5e1414d8dd217a2021c04b000e010c0e781cb029a129c5a884e6894f012c22bc45b181111560fc8f1e839f072c021814d000e012c2ca85930b1e16342c584af039e2e24227845b17362e443a38b9908aa0a9428f8af516520fb41f48ad7161e0d8420c44558a0a0a945ca41cf8096072c021814d000e08fc0e784af0fa62f243a38bc108aa113425783c50b2a163c2c684a70296068c0d7896a839f012c0e584af0086053411f8457089e2f7c0e781a3078a129e2ca85930b1e16342c58af909ba2bd428d84a7093a2bdc57484391e02116676186a68793302c3a38c1e839f113c22b8459028a12bc0dd85950b1e16342c5819b0c6e172c32281cf09ba260c57c8ed7035e056c1e4823102962c7421c81518a5205443534bdf8086012c0e584af0fa716542c9858f0b1a162c1e38af909ba2bd4254851a8397010c025814d0376001c2c7858d0b162eec5c5802708b62f543a387d317ae2f741818125078e014c2f885cb0c8a074c26e84d915f1010e025814d0376001c021874703962eec5ee8b8b061217463a38bdd024a009c2e880530fa7019c02f8bd9054e2ce22e8c0270b22162c2fa85d10c5e05a40fc82568397010c3a3804b029a06ec00381cb09ce12bc5ac8b890fa62f225acc027028a26140cd862d16af1ba431c47d38096001c0a680430396139c25783c70b1e16343ea44e78e8e2e4c5e18c19024a0c2479e806700be30541538b4083971d1c0dd81a509ce072c3e98b93178630640928027130a0c2479148af9e9e18ba3e9c58f0b1a12bc5b388af004e2d5c3e948af860622ba3f9c13b04cd139e3a381bb16a20c0c25784e70d8a174431787f317921ff601389848fe716542c9858f0b1a1ff428d84930fe62d6457747fd8b1e16343fe8af516b326145abc3c717112d460d28b62963f3b441334ad389b62bca457cb5916a62d9c60e89848bab16442c6858b1486136c51f4043800e2d5c299853b08ee012c0a681bb0b2a164c2c8858f00862d6c5dd8bd500b20c1c2ea8b39006e22bc28f8bd90a0a2bc45a88a40915f16542c9853d0a6614b415f82b3057a146c5ef858117b60d1c2818aa9115e0e2459145d58022300401881650bb600342e5867d051d010e00385330a7611dc025814d15a6010c58f85d492fb136c4be4b1f806e2c7a021c58f0b16018c02f805916aa2cbc768804295a72b4c033805916c917560dd858f0b1a175c2ea806300be2cd45998b411dbe12bc57745d786060c1c60445d596ae16442c7858d0baa2f045c88c09130a12bc3178a3f15de174407a8c048bab175c4c28633180217545a0868512c9175e2c8858f0b1a2e245e184af04da28fc577828f01ea1a1c02985d70bf5300631586330b9617542ed86851801307631781250ba230162fa80529807014c2f885f50b9617442ed868118033d2c0184be580a60a3c2fa8bb38dba1a025a8c5910b16095c0fc81d30c8a172c2f8862b00a605a45a84b1f96ae14cc29d8477037616542c9853d0a5a2b4c15f82b3057a146c1a385811766140c4578b1f15522c8c32283890b962f1c315898497672d5c6088c0517960c1c1348985051e2e8e31986a30d092b4e5ab85330a7611dc2ca85930a3e2b4a58fc5910b1a2c7c520819503a12d5e013802917812b4e0dd85910b1e163456982fd0a0a2c7c5788a41032a074432285cb0be218ac029898516a303d45c44ad3978a302c4c283070c661754342828f12ef09b460a404380ce010c0dd89771792307c4c282bd057e18ac6118c270b9615f428186b7090925de03380430376164c29e85330a5a25dc4c28bc517820afc15e8bcb0b062f1c1b6857d06a62b4a4c2c14502c925de0338049008618ac31985cb0baa1adc342897718160af415f8c0d1822) (ReplayFast.packedGroup 6 0xa34308800b07ae03da7f8c0231fdf00140184fed89fa118c2914fe983fa3c7a7efc4050629145627c84fd0a2a11ca7b8c0230b1e162c1468f7106213e861e08fdf1f423fa40e381230782008c2c7858b00a617d436e86810c0e2f5c7f68bd50e8e2dcc201806d06a20d7404c80bb17b53fb61368feb8046163c2c58fea978f008c2c7858b17821d1c5b8840300da0d441ae809901762f1a7f5c40306a20a327f1c1c70246008c02985f50dba1a042c7858b17ae2eec7f58bd50e8e3f8c5b94feb8046163c2c5826d08b60a541a884029fd30f047ef8be09fc7100c036820506a22b5a7efc1230046163c2c5858d07fe10147ef8f6909f22f547f184ff12f619f434086e70dba1a3c2fa831500a606e47d94fdf8b1e162c20181231fba3f847ef8fe30e8e0d745dd8bdb16e63f9e05d8fe5840a3c427f1cbd505fe2f5a7f0c1b903862ef27efc1230046014c2fa86dd0d0225ec5ea858f0b16100c1a881230e8e2eec7ed8b7292f7163c2c5840306a2008c4bd8bd69fbb163c2c5840306a2048c29d85330b1a072427c84fd0a2a11cc3a38bd717763ecc5b981c305ee3f6e036820515ad3f6661481c1060e008c2c5859100a617d436e86071fb22f24003825704b207e41058f95975a3e545c04fd983820c1c011814508b63c8a7ebc58b0b2616542c685910616141428f8a4909c229127eacbc9185214ec299858d0b22303c7e9c4771fa3116c51f4bdf8046162c2c8825904ae2eb40fc811917bd3f3e0cf800901ed092e12586809f9b032409a4fcb977e09645cf80c9025d24e62c684db09ba1754078893897ff012c5ff4a43983614ec299858b0b2211dc0e58a42947b30542c585930b2210745d4840d14793f260188fc795ee18ea601c05f05fe300a1e0c3c1078a3062774c1d31dd23c7a4b2c2f7004625924c2c58b0b1a13f422582f700c2008c0df80530be617d437486dd0c2218e4340862f05a63f146078f69130a2f227e2c023051d2d7602f805516b93e1e1828f8684971b74337824a9f87014c2f886e70d1e0c4a7e0c2fb00c2008c18a83e705253efe1a880ab01453ef627c84ff03a53eee29d85330b1616342c88f0104ae13f410584729f7313f47dbc44b1e453ed62c5858d09f23da45f3851718153ece5e7851717b13ec611780fc9f5f2ddc5bd8fad85a63e627b3c59f1ecd3eae2fd80529f532e041e38b7a9f4f30a41e38c1a9f4b2e0c1818b7a9f472f547b48fa09ecb3d940df81c117e63da45ff4f6597a22f547b48f649f432f5c1818be09e5b3cb431d4f9b9eca3e6a7cfcbfb078e2fd27cecbd7078e2f727cdcbd103822ffa7a4c023016602625cec1911e922e727ccc4af05b53d960df8f649f2f12bc1e28a309ed3162c2c68f6885a706fc117800b001a03f4169819e9807008c6014f5d816601b436e8f5c9f2b02cc04b45d78bae304c17f8c1a9f2717c402945df8bbe1b7432481d29f23008c01a4f8f9ed606e45e84f8d971605147914f8b86022e4a78cc0531e32074a5f7cbef08c22f9a7c4cf89038a071c5df4f89979a070c5ff4f8780a617c437385db00613e162578a309e473c8c0b24f8381723c427c0cf7d02d13dfe2578bd09efb3ba40e94f7b8dd61b5636a85289ef302e404b4f778b1616347bac1d909f13dbe0118f6e9ee708bc1244f179e2e00d27b8c351080a0ff27b7c01500593db6011802e9ed706fc0da8be29ed311ac27e4f67895e30627b2c1c717c13d8e2c9859509fe146c2358bd517ce2fcc0df805f03a53c7620683149e23008c50886a30c66058c00480031e39284601185e30c162842184c3091e2122be45781688ce31b1c338463f8d4618fa7accf5917393d86340828c9ebf0d7c0514f59845e2f82343c6750d0d3d3e17c894c9e9717cc0294f21845e014c79080f69e132f3c1178be297572ca4097497f930225fa5cdc53b0a66162c2c68a12812f01b404b4b87845e0662331c6eb0cc52dfe011805d023604bc04b8f530c3d2dae363863c968b0d441fe8b98963b066c50ac03d135718fc35185ee91a709645c64845942a21144d5807711a5285650a807500f2244250ac88500f620824c1c6a30ba526064c08b6f01962cc24c0c0bb016e2cd24bfcb7f175602cc5a2497b84da0a324bac51709f125362fc80528a5b164c1324191832226440c88f0b171906460c8894d0b16164412b819112ea253429685330b2616340ea81d912fe2e2c4c1817902da160c5cd897b08fe26024c1c58b0b1a2e240de8b590896137427a804a92eb162c2c681d5130525360ea894c92a305b4109494d971e2544296853f0a7614cc2c585950b1a260c121894d03b225fc109817102f205b45cd844512f611ec4ba49518b1a16440ea8950942713e423749cd8dba18bc78f41918322253e2c685910f1d1986225823783a613fc2794191971627340c841f38aba0fac2d2419183e62e2c0c8894f046e1984377864f0b1616445c38a1304ae082c5c480271e3e18cc35185e3142a09640be8b851666032402e8f4f005a077c00981ee942b3d2c5c54a138a7e14cc2c5858d0b22095c10b816d02ea05c478484f5008507ce0f98b8e941b2fd41818bfe929f07e40f9858b0b22095c5c74237846e07ce5c5823f03223d640f98247142a0684296853f0a66164c2c6894f132205f40b8817f1666084c5c485831736008c78f8a1304ca))) (q (q (ReplayFast.packedGroup 6 0x26045f780ed0b1e0f042c583ff0806253c29f85330b2223cc7a8841304ae085c1b5809f174e30345b081130196040c37d498185a2135c4a78a0d1f010b465f780ed0b1e0f042c583ff0806253c5ff8f4505a217ec5e28beb036e3dc22fdc58b0b1e164c58f42d18782253c2c7858b08060ffc5f78f4501da10141a8802b177e2fcc5fb8be31fa617ec3a38ed11e7a260408c8bf516ee2f4478b82d100da05147a486030c121b9c363861b0c7a04c4078819e9e8b162c2c9858d0a2a23cc1ae84f90a2e107a5f7c0ed0b1e0f042c583ff0806253c5f78fed17fe0bf47a2800717c606ec78b4f45929e0f042c7858b08060ffc0768bef1fda2ffc17e830b06a2164c2c88ff704ae09640fc820b1ffe2de620f835d17aa2de40e08f449fef253c1e0858f0b16100c1ff80ed17de3fb45ff82fd1fdf3d9478b4fed8a66162c2c8853d1ed22fcc12b820b1fbf0e741b94bef86160f044a78bef17fe0bf47c08f5100853f5e34783149f033e2478b4f518b1e162c1ff84030a7e14cc2c9859104b2095c20f835f042d2fe65f9874706ba2ddc5fc806d024202ec0298f5101312fbe18580ed0782162c2c985950b1a17547c084f909fa148c23c846117de06dc5e04f818782253c2ea830b01da3dc478b82f717e93dc6011858b0b2616542c6859104ae13e427e81f909fe148c225847908c22fbc7c08bc09e2f03b41e0858f0b16100c4a7802317e61d1c1ae8b7717f2048405d8f168bab163c2c584030b1a145414b84fc81db0f042c7858b08060d441ff894f004603b42ea8f711fae2ffc003830717c63f4c2fd81bb0232032c02985f10bea1b9c36e85db0d0200bc002828c9faf0a0c2c783c10b160ffc201894f0a66164c2ca858d0a7a13e427e8ff90896118c2918f4708263ffc1b98fbb17c63dac6018bf49ee31754076894f0782008c7e58bff060e3fac7b886810dba17d40298119008617ee2c7858b0bf53f4e5fb841317f13f2e1418f309ec3014c2f885f50dce1b742ed86811fde0a322fdcbf71da22e922eac0ed0b1e0f042c583ff080a100c1a8894f00460be42ea8f6317fe001c5e88be30382141418a86930d2a1b7433a86810bf60a4c02980f51fad175617c80ed0b1e0f042c583ff080a100c1a8894f00463d845ff8f710baa03d40298fdf1ff5175629982830a7611dc7f685d49ec3008c7b140ed8506163c1e0858b07fe100c4a780230a66164429e80ed1f9623cc7e98bff0bae3fe40e08fff00a63d845fa8ff718293ffe2c585910232073c5d28ffd8416095a7b0c26d06a2008c2fa86dd1ec13fe62c7858b07fe100c29985910a7a2f645e88ff78826095c10583729fa7162c2c9858d09f2145c1ce841e9f9703b42c783c10b160ffc202840306a2253c011859105f23d8c5ff8fcb17ea2f5c12c825703822ea40fc820b02323d145bd4fcb929e008c1e0858f0b16100c1a883ff080a3d8c5ff82f90b1a1644136828d0cfa1a0437386dd0d1e17d418882e3059e3f2c02980f50f1d3f2e0e08b5a9ec70be42c5858d09f213f427f8ed588963b52076c283129e0f04011851517fe0c1c7e58ff71fd61a0436e85f500a604640768ba911e7163c2c58ed104b22fda076c94f050614545ff83071f963fdc01183c11fd61a0436e85f500a603b407a81190cfa1b9c2f3858f0b1616342c88fd31f42004401f82cf1ec623cc76881129fd70c1c141858f0b16100c1a880231fd609b47fc4ff7838207145dd4feb860e3faa7e5c94f050614545ff8ff71ffa008c1e0858f0b16100c1a883ff080a253c141851517fe3fdc7fd83070a6614ec23b82930baa19f407a80f10dce014c30d8fca9ffb0a0c0e545d5860e175476ac2931daa0c527fdc307050617d436e86811ff3072c1494ff7929e0a0c28a8bff060e14cc29d84770b1e0f042c583ff080a100c1a8802304da0a3433e86810dce1b7430d868f0bea0c5418882cf1fe603d407880531f9707147e54ff389fe162c2c68591148e13745204fdf8bea1b7434085f10dce1a3c011858f0b1609b44b2828d08b60d445de83fd0a0a3f7a7f6c45b1fae2ef2520c5910baa29027b8c1bb038a2ef22f4c01104da0b8c01f85eb0bd21b7437486810d223dc24a7c3c1129e3f9602e805500c2163c2c58b651da22d527e9c2830b1e14ec299858b0b1a164428a84771fa63b445d48baf173e12bc7e84fd3982a30842578f629f43163c2c58b651da22e8228ac53b0a66162c2c685149ec70a0c29d85330b1a16447e98bc4982f3fb427c494f9f42048c1e080230b1e162c7b1840307fe0d442028ff3129e30243a3835d16f6305c03680bb0132180c373861b1fca3da460d82fd182a3b4409a8ba89fcb2dec0df8fe51785253e7d08f63045e0b444a74ff58c063b443738baf12fe186c09a4ff38b1e162c1ff84050246008c17f82f9182a3b442098ba9182e032c594c035165204d27b1cfa1037e048c1e080230b1e162c02985f50dba181c7f983c518121d1c5bd840300da0d441ae80990176305a5bec58f0b160ffc202858d09f213f45be84631ec52e0e2c7858b08060d440118c1317060d740368099017630925bec1c90b1616347da84f909fe0c521e4c3c916f93ede0118fb69707304c3a38b829fb7048c7ed4fb98046162c2c68fb89fe73e840df81230046014c2fa86dd0d0217cc374822f0782163c2c5840306a2) (ReplayFast.packedGroup 6 0x100c5068b8386a2008c5ea836b06ba2dcc5ed806d017602625bec58f0b1a16445ee8c29045e3e1460c49859ed22df460742d980460a241228f6500a617cc374868901da26145c182d8930b0a24076858f0b223da45f98a0d17a909160768023048a26147cd80530be61ba43448b9f129f17d436e86810be61ba4344861101da008c2c7858b17be100c1a8828d129e002c7d84bdf81da30a45ee8b6f183126165d6898517f52eb6011858f0b16100c1ff8351080a3d8a4c2cbdd130a3062122c0ed004609147cd80530be61ba43448b83173f2f445ff8b6f17e92e0e076858f0b1616443c487db0b3e3d62122c30b01da163c2ca824516be0bcc5fa82d185c61e62122c58b0b1a13f422580ed0046163c2c887890fb60b44122805292ff008c7ca42d3804625fc0e080530be217d437386dd0c36181c7bc82d292ff008c4bf8ba116e63d7430f4b6f84da3e624c0c2890b16164412b820b03f208fc12c8fff00462e844c08b7296c33f645ee42d385a62dba4c0c0b3012e180c37380358bb600d24bdc58f0b16164451a8a2d07d628a216ccbd117fe0b645fa494f8bea1b74340897a8793048c0928bfa85a317d436e86810be61ba430889651f8a0b445fa42898a7e14cc2c585910512095c10b894f13020c2428a874707910c2602583090606175c3a38c1893030c2c7a88980929f0a24076858f0b1a2e0c4a78bc50baa2f0c02587d5095e2eea4a7c2890b22162c299853f04ae085c12c80ed0b1e14ec7bb804b173e04645b0840306d6253c5d34b9f85123ddc5d6804a97070a2412c80ed0b1e164c1858f51083a2e0c5cf8bc917a710343e64b8384b22d842c5823f0b1a2e0c7ba8bfe978f008c5e34bad8b22162c12b81f90046071402985f10bea1b9c36e85db0c5e2eb45e3c0c9005a000c0b14b83838a008c02985f50dba18bc5d6830b04b2164c20e8b8317be2f725d6c58b0b22095c0fc825900463c7c5d04b838046071402985f10dce1a3c076858f0b1616342068ae715c2136c78e48af915e014a5b0c12502322eb2574c1bd1e3d25fe5d082d3881a3f32144c28905a62fdc07685d512eb2ffc5fa858f0b1a3dfc3ea494f88b611dc3e845d58b1616344ba42d3851203b42c7853f0a66162c2c6812305a6175420183ff17a610144a785d70e8e0d7410d8fa512fe2ba410289ff09c627ea4bfc02b0b1e162c6108ff51705253e14185d68bab0f241848c29060630621e4c58b0b1a13e428b8c1f06023052169c12301da008c1698bd31f12014c2fa86dd0d02181c2ea8feb178e0b4c1448123004603b45e98f8900a617d436e86810c0e17547f585f10dce186c2c7858b07fe1014201835107ca00ac7ed83c91da2104c4a7874716de25fc09a494f974e3034065813102062d822eac58f0b16100c1a88023129e2e0a169c12305120b4c076858f0b1616342c885d517de08bc5188f6714692fbe5ee80ed0b1e162c579c59f0fb51756076858f0b2228345f042d38b16163427c8517178a2f640e181451f7103ee16980fb07c60b52144c28915e60bf417b85d518352bce6038bbf051203b4011858f0b16100c1ff85d506a210147c48bff17f2163c29d85330b1616341418bef08b611dc33e8af315de1b9c26d8fd6984b1ba43444c07851203b460382fd05ee2f4c60d4c0782460a2407680230b1e162c201835117a63e2402985f30bea1ba436e86110c721a24340860717de301c5c18bc70e8e3f6c7d78fe2980f163c2c5840306a203b45e981230046014c2fa86dd0d022fbc2f886e70d1e0ffc202831118120b8c5b04bef8046253a5e9c58f0b223f74506c22f0f110a26076802313020a245fd8bbf024a2fd45e98f8917fe014c2f885f30dce1ba42ed86891fe228325e9c58b0b1a13f42258bd1037a2c7a4c0c2fb05ee3062144c28901da2fbc7c48c070246008c02985f30dd218442f886e70bb6048c076802313022f4c1178c0b81fa00040184bd38bee1b1c35085f30dd21a2409180ed17c22f742cf83ef08122f5c5ed82d5053a0b7c5e94c078b1e162c2c88c0f1826167c51a822f17a92fbe09180ed0046163c2c5858d0b22145427c84fd09fe112c5f78bc9177606fc1178053146a17c414b86e714521a3c1f5831497df048c0e18b1f8046014c2f886e70bb600c40018f2285b312bc17082d8941b3e645e849818be21b9c2ed8ff0851303b4011858f0a7614cc2c5858d05060be428a8f8908ee0a245fd8bbf17fe049422d805315e62bbc2f885f509b61b9c36e868f0d020c541f5894e85130a0c28a8f8905f2008c09180530bea1b74340894f0bea1b7434085f30dd21a2429982830a7611dc17c80ed05123f144c081cb08b63e645dd49818bea1b7434082f901da14cc141853b08ee0a247e285f30dd21a246148c1b179a0d4c16a8453184a0b7c61582b5180d0a262c7858b04da0a2460c8c1b0b3e2bca4a7c283051a0a4c13681cb18350f0629f85330426029a168c12301da002c13680fd045e2f5a076c3c11fca0f042c585930b1a0b444c080ed000e13f42318f4704cd03b64c082d101da253c5f98be31ed23e3c5068f1693030b445f780ed0b1e0f042c583ff0806253c015859111e6260412b820b163e104c4bf80e50e06044c07886fa963f164c605835d083d26060e480ed05a22fbc7da894f141a3fba168c2d113022c7c26b8042963f)) (q (ReplayFast.packedGroup 6 0x2d5201ac00700aa00d45af4051977e2ffc2c7853b0a66163423b8bf308b62bba01ac5910b1e03b4506800700aa2d7c003805500ba01847d0803517de2f8201ac0350baa264201ac0070017018402a8b64800f091401a8043006a002c00382450b1616342c8825709fa13e40fc84ff01f619840b680510bf6071c11b8ed7179108de0118ee8838f2fa41808bec81f72f645eb83010bf62f72005c245006a010c01a858b0b1a164412b84fd02da16342c58245000e002c07d81b5038e08dc27c84ff004617ec5e481251e3108de0178bc4838f002c07d81b50b1600d42c8825703f2008c2c68f1f0c561b9c3228fbc81f7162c01a859104ae07e411f8007004603ec7b4820b1ff20fbc5ea40fb80160914003803517b23c042c5858d09fa112c2c8825703f2008c29d8533177617ec2398f3d115e17447a640718046014c2f886e70c8a162c2c68fb7046d00d612289908017091400580430016001c1228beb0046162c2c6859104ae13f45e781f9089600d47da8bbd0bf606f45f68125115d00d65f4858b0b1a13f42258023050609b47dd828f16ea19f437380b90069002e12280ed00462f8c091800b17e2071c02985f30dd2184431c868917d23eb45e7400b848a2f8c091800700e2002c7da4071848a2f8c09180ed00463f8402985f30dd2184431c868917d22f3c78480fa8017002c5e74007848a164c2ca830b000e01c429184a900e30bf417b8c1b0b16163427c406f845e08144e84007848a01bc021830b048a164c2ca806f0a3e001c07680230b1e162c2c880711f36138c09180530bea1b7430384b10a0a0a245198b7d045e2e0c20144b180de3e6c01180ed061609142c985950a3e01c4271812300a617cc37486110be21b9c2ed84b089c7163c2c68bff17a214142eb44b19eb21392144c58f0b1614142cf8afa80e30c2c12285930b2a01bc28f80ed09c501be003830b048a01bc017824500e23cf47b8407197ce3da47b88289179d01be1858245005e001c2c7858b00de048c09083c917e6173c5bb406f800e0c2c037858b0b1a01c45df81b717a205147db84fc80e30c2c003806f004606e402985f10be61b9c37485db0c2225d4185800700de06e42f4406f89ae091407680230b1e162c2c985950b1a16445f18be702462fa47b48bcf1e122ef47f08145146228d47db8053096213cc51785f30a46156c374847908ba184435980fd0dd601c403786d4800f0c2c12280ed0b1e14ec299858b0b2616542c682830d42147c4a78007009611dc47982d3177a116c5698aee929f0c2c12285930b2a1a8428f80ed0046163c2c584e3129e048c1e48bff08060ffc28288f306a2101476a494f8d4203b4122830b0b26165428f84e30b1e253c5ff85050fad253e3508f9b0046014c2f986e90c2217c4373868f0bb603b4122830b0b26165428f84e3129e25d611784e4929f163c2c58be10a0a2bec18a859f080a0ffc5ee48f38a0a0b4a350c30b0cc309142c585930b2a1634611402f8b16164c2ca858d182d002e01182451ed6014c2fa86dd0d0217cc37486110be21b9c2ed80ed1e1203f4005800100da0a340178fbf16e917a601180530be21b9c322858b0b1a2eec3308b1e8baf2fd42578af489cb03b40118c0a89c7163c2c5858d0b223c245f88a31146a136c51943ef85062f745eb8b7304da3b7c1ab860d0d0e0a32169c58f0b16163457d8af509c22bc2144c1bd17790916076858f0b1616340e48289048a0b4c1f78fa31f6a13945ff87db09c61f52272c0ed09c90fbe169828305fe30542ea85d685a70be417e82f718363da460442458512091416981231ffe096447983c885a7091414481c901da163c2c5858d0b220b4c1f7825904ae07e41058fb5009617a43ea8113095e1cac5d4810316c517a65d08b73016601b45bf810316b50fbe16982450512072407680231f6a3d9402985f50dba181c4ba8bdb07de13962c7859114190fbe2c7858b17c22bcc5e842d98b1e162c2c8822f0b3e28d2169c245051203b42c7858b0b220a0c169823f04ae07e41058f7700960fbc03682d916c2100c7fc835103822b5a16cc2830a6614f41f2837505b10fbe16982890b16164412b820b01da008c5b981c116f6014c5b78c250be50b662c7858b0b1a01b41ab8ac1158e139456b42d3848a03b401182d91f36014c2f986e90d122e7c4a78023048a0b647cd805301da163c2c88a0d05a50b660e480230b16163427c84fd0baa3ecc2258bf712ee06fc5f242d38bee1b1c35085f30dd21a240768be10b3e0fbc5eb826d07b60b52122c28901da163c2c58591048a048c0908fff04b20f245bb840306d61e245f98b5f17ea03ac2f4424586160a242c7858b0b261644122823f04b2095c0fc820b05b20b4c4c0804b12fe100c1ff835116f125fe0118bdd12fe07047aa49818b1e162c7b48c0f08063fb41ff42d385b20914144858b0b22095c10581f904b208fc18580ed0b1e164c1f282d3083a2ffc7b48bd3174d0b6612282890b16164412b820b0b1e14cc29e828313020b647bb8fd9130b100c7ef83fe85b309144c082830512162c2c88257041607e412c823f061603b42c785330b26163429e83e505a610741ba8bff12f613e40eb87d5032a1d0a122c28901da008c1228f6500a617c42fa86e70dba1914347860705b226144ba8bdb81da163c2c5859116fa) (ReplayFast.packedGroup 6 0x3cdc38d41cb86320bba0cbc6e70c1d064e00789830c6501c60388bdc8017162c2c6800a805f26440c9802f000e05dc5994193832600bc4c8800702ee2cf20c9c991005e065c0c98177045e001c2c6859116822d2c257878e832f00bc003819702ee2d020cbc02f032605dc11780070baa2d0c2ca8591165e0bcc1718784832700bc00381771671047660e819e81db27e44fe847b13ed01c62578c2880df17dc029402f805e2642028c1fd1ee501363368f72806b0edc20f402f8a7614cc2c68591005e00d45ce812302420f245fa8bbf17a22ffc5bb8747095e11dc5f9805108b603d451f403580de2e3c0938035009a2db2037c12302420f245bb804d8e8e1452017c02f0a7e14cc026821b00e22e74076806f023a2fd45df8bff16ee12bc100806d028a009c0038b3d0b1e162c2c689fb1f3e100c1a8809d0c121b1c318816b089e0ab45fe411d8a7e14cc10d819303fa04720c9c22f0b221db2037c0ed00e214fc299804d043614ec2c6847700de2fd45df8bf317fe2ddc22d84af0fa501be29980710a7611dc0768b9d0a7e013410d8591045e01bc5e18b7b1836072c10289d480df03b40388b9d009a01bc2c785330b1614f44c2411d83fe2dc2037c22f0a7e14cc10d853d06ea01bc08e8197078e064c61440ed80e22e7429f8533009a086c01780070b1e162c59c8bd117ae2eec5b98be1040a0c0c07681cf08060d447ed82a717b2016c5ad41cf8b1e162c5ee8f9d0b3e27fa076c58f0a7614cc5ea8477048e0f144fc40718a7e14cc026821b0b2a17540768191171e2e4c5c48b6d172a0814038824481db01342c7858b0b1a03b428a84fd039e0a5c20141cf8baa14fc299821b0b1e165417981cf17ea3e7c5fb82d116bd073e2c7858d0b2208bc3b687890f1e1e147d482cf040a2f0a0cbc58f0b2227445148197027a218c04a81fd16e1065e2c7859113a225ec5e48205170101be29f85330436001c2c78591166e2cc459e8b4700dd03b62ea853f0a66086c2c785950b1a2f445eb8bbb16e608143be877500e30bcc167876e809b01340388b9d01da0a0c0268071173a073c3a380ed032e2fd47cf8bff095e0a9c5fd8ba50b1e164c2c6841d17ee103457041978e8e2e741178197051230642cf82a714790a26117858f0b1a16447cb41978e8e3e9c1538c290b26065a0e7c0ed039e0a0e06b853f0a66084c05041cf8a6614ec23b80ed0b1a073c5fa8bbf17e62ffc22d84af0fe9073e299853b08ee163c2c58593045e073c5e18c091836290c22d859f148230641ff840306be08de18e841e839f08bc299853b08ee163c2c585930b1a164408e83ff08060d7c20f82bf039e12bc51f896b178211345e541cf8a6614ec23b858f0b1a16445e68c131856114c5178a3f059e0c5c50d411d845e162c2c68591023a12bc523859f1fa90476299853b08ee164c6098c29078e047415f8197883a065c61041c79fe629120cbc58f0b2208bc16c8a2d081a2eba0c9c4af1fa904762c78591045e0b645178bcd08a630aa076c0070b1e14ec299858d0b222cdc59e8b41169608bc2578a31168e1d1c23b8fd1167d01c602680070b161634296851509fa1d1c03880ed166501c614b807081db001c2c78591168e283459e409b939a19ba038c0d70781013601780070b1e162c59c8bd71776009c0268be1060601c43a3840317aa0d441368247052a1a14351817d0c66129c5d8407197c22e2c5eb8bd10b1e162c5ee859f078e1f6a026c0071672162c2c6852d01ae145427e8297014500be01781bf037a2efa017c1c717a1002e5cd84f4800f002c003858b0b22095c10580710b1e073c7a6828304b200ba003c09b000e2e245c6800700e20114026800b0b1616342c882831716095c0fc8f0d046d026e038800b000e14fc299858b0b22096412b8217170a047c5cc87470a2a0a0a038c11d00e216442c58007032216341418b8b036a065c0c98b8d09f2075c39f4071801601c42c5859104ae082c0fc800717260a0c5b680b901362e347ab82ff01d9026e2c5800b0b22095c0fc80070046163c12c85d5170a2e5417b80530be217d437386dd0c36181c09a809b080a10345a2407180e2047602f805d0016001c4698b8480e301c40038b89037a2e2a038c071000e2e4c5c4811d06020bdc5cc85fb17290476003800b0046162c2c880530bea2e2c36e862f08aa095a038c00b000e008c29f85330b16164412c825703f2085c5c48b8500e2014c7bb830880e317c42fa86e70dba176c3178bc68017001c0058b8e805f3b44017400b8506001c08e80ed023a002c7f080070b1e162c5c68b911712017c038840306d60d745b68b97024e3f9a038c007171605145c6805f006a2e647c58070823b002c003858f0b1616345c68b9303723f2c01784fd0896300c08e80351da22e12005c00b0507001c5ce424797c2116c5dd400b8baa001c5ca800b0baa001c122c58f0b2a2d4c17982d11725071e0e18bba8017001c5c785d5000e2e5400381c7001603b67b48b90801716342c585d5001613f422580ed037e001c0c880230b2a16445c48b9305e60bdc16787850f52091c7c641c78b1a162c2ea800b09f213fc27e844b01da06fc003802305f22eb401a80530be217d437386dd0d1e1a047e08b9881f73cbc2ed40ed800e2e2a01ac12b1731001e0038b5d006a001c02a805d04b2)))) (q (q (ReplayFast.packedGroup 6 0x191e2be8228833b01340fc8dcb1c7e38e471e822f037e343c0d2819d0c7a19c4124464395ee00c2273c02309cd18e60138f228c6f009c457463380523002123c1bf048d18be0dc81d28c5706f45ac42958a923b6a018c023006100ce011803282c7009c0b1429180520a42147c029051d0a36014828c852700a414a416b80520a4a0b3c02702cd05a6013816a82cb009c0b2409d804e05a2012c0250139026601280988c531b8c36b46278dc61aaa312c6dd0d35188636e865a8c2b1b7431346018dba1802308c6e71f2516ce37385b28c1f19dc33446098cee195a303c6770c8509be368826e8c071b4436045ff8da21ad22fdc6d10d59172637785c88bf31bbc35d45f78dde1ac22fac6750d4917ce33a86948be31a8c32f45e98d4618a22ebc6c70d391756363865c8ba71b1c31045d18dd219ea2e7c6e90c4914a636d85288b971b6429445c98da614a2137c67904dd003e2e9800e8b67172400745b180ba00b6011802c849308bc09181bf049116be0138ae88b1301b40128f3a8b0b15ac2c245878a923bba2c1c5bd1de516062a485888a7f152477044458a96111229dc58b0b6114b62c585ae8a3f162c2d944e58a9216021a4c54d069112f62c684bc8797163c1e543cd8b1e0f32221c54b088511262a58448888f152c223434f8a9a0d3a1a5c54d06950d1e2a68346869b15341a644bb8b1a12ea25fc58d097d12e62c684b883eb153c0fa41f78a9e07da271c5490b05123e2a485868477164411d42398b2208e21e7c58f079d115e2b4848e87df153c7724007800e2d02186c007167d0bf60038b3a850b001c5a44053836a172a026c04d00a60a1471f42d982321392142c2611cbe05146ed8e7f036e13d46c18d2300b2069400c81051639073e19d807e814f133c2cd4053809a0c341f781b9014e014c6e58cf91ba2370c0d2814503360a1416c40538246014c01381cf1936344c6fe805f0022040c064802d975600b20e7c1b9045e0bf2029c1b91c72322c6fd8d0f045e017c0818011034a014a053c4f5039e35dc6e88e391936344c03580130246017c08280a70156115a053ce39193613d46bb80a700be009c09180130372147c06284e31cdd147e082805f0246004c035845788ae176c2ee86e70dd2183c2ff841d81f20f4c03f41cf89ea06e40e78d4f1b9631b467c8013028a017c0d2841d0335073e27a81b9024608bc0e782fd828a0bf40cf45159896041461e41cf9a1e35cc0d2806b020a06740e780f689eb034405044e788222ca2272c05f017e04045d5845689c70d841af8e691f0e39c2258c05f094f008c796447785a204ba22ac05f08ad09060a280270062176c373862b0c6e3c7c120819e883b009c7e443ef9bb238f472b83c983860f060a28051845e067c31c86e90cda048c028430d809a01c4130430185f60c1418043099cd20a8473243038606040c0808cda860734140828d5e85b306e416c42fd8c761b74317802703723fa216cc0630399026e0fe809a848f048c117824701ed0b46310861d0d8e1ba431e86111f9d0a16323863880e3035c0504053942a0672026c071009a38fc73f8e5f1b5205140db80271a4606940cd8f3f0c7501360298dd91c7a395c6d38123045e070c0a282050099014e0dc82fd05a237446d08d13024601b41028059008238741028123004e06e416c80bd1cde060415e82ab1ce639b473482f908a622ba020c059004e05040d4801b02c618cc31586a30dce17e42e985ef0c161914029800f008202740e88285061a0c0673482a71cd90b460dc814506020b446c94301828a009c0dc8205060608140a28027037208bc180819e860733e40d2819b0603273431d42fd837238e46e58d0f045e01640d284e703390b6610280970c06182437386c70c8a19643188027037208a40b181690282387416980671cda0af415f8e6f0afa39ca169c1d308fe060473942d1845e067c31d86dd0c5e009c0dc81911e3d025e0918027040a025a144c41707f501360cf86390dd20132141c415027d091e0e7819e84370ffc20083310799073e5b5861480e301c40e781230322086c71e8e39191636740dc805f01723dcc50886a30ce5086e09181c3043632846d38d1b01720154788421b8386048c04d8da11936017c7c1409b8386009c091809b1ee5073e71f8e7f194a36a40db805f0172071e09082011e2106460fe81ff1b3901c66e58ddb18da37646c981c3040a017c05c81271e21012e017858b0b22095c10d802f0a6614fc10b82590a76044c0388191039e1d1c28a8477009607642c7858b0b1a091c0e3858b0b1a03c449e89391275071e2c68591038d073e0c8858f0a7614cc2c5858d03b205f40c1800b08de012c0e783c7048f2be416984dd15dd073e5e48bdd16ce2ed461381bd034e113c5ac4071805e14cc29f821704b214ec08980710e8e145423b804b173a12bc5dd8ba116b62f54081845b0e6101c601782590b22164c2ca8071170a2e645c58b9d16a617541798b95083a10341718a19032a07544ab4071805e09642c5858d00e22e842578f75009501c6089858f0b2201c41e3872b0f12040c5ad819503aa1d0a038c58b0b1a2f7403881cf16cd091633a868c843700bc12c821b005e09640038b35166616340898b2f02061cca10dc00716722ccc59a858b0b1a12bc5a58113165e073e27c810303ae) (q (ReplayFast.packedGroup 6 0x137c31b82f90e220a5c73444df9ce6114c73482ab1cde123c2be8716808306dc0138da100da08042c480410c163b9c70e8f2700de060404e82f91ce6112c38987011cd2141c14c8579042e1c542a184c1097911567368d131ba206dc013823f1aee07ac6d082d9030239cc36b865885b337446898d77020a19cc70e41eb8032041403581b70402162402086050c1638744a28b691e4e060403e807f01f203dc0b1809d1ce607ac19282330292114422a40538c86051434a8cf90c8606dc013804d00a6018c08c82d90156033405a8d2f19da02840518f5f03f20d8469885af0db234aa16cc063023206dc01386dd115e30f416c8cdb0b9a03fc3b680d51a5e3e442ed85e10bc63cd430885d30c961ff409a81d30896102c27f84df1a621b4c69a48af8dba046409685cd0dab03fc18180d30ed91736031812d036e009c2e6812f0c3e188c5a8864b0ffa074c22584ff09be34d436a84fa8fa702840518f5f03f20d8465e85af0db232c23b6c0a1011207e40f486db8db616ba39fc50705f23f0a369c5ad09f51ad610085888d37069c34d46ab83be08ca321cdcb0c8638e2351c4530c5512c61ab802488ab183c29441cf8b2e099a04cc64b03a5014e3218145036a026402f80531a0a0694008819b0c762bdc3748f6c80a7026402f8643028a06d402981cf0156034436e81a500221a8a0e7c05f028a009c0da86d3039e033c05c8d2f19da13d40fc80a31ebe16bc1b08d311e4e1ad469541cf828a1b4c02f86dd0d5613d2029c09900be00ac3218145004e06d402980ab0962069466d86dd00d6004c22a80d90bb6177457b8d2f1e6a30442d989450ffa067c39f8d2d039e0a1c6958747854a063239fc06b036a1cfc0e7cc0501d6073a39fc44b050e0bec6958d310ddf0dac14c44b1815612c2029c0990c8605143698cdb00a607e42d78f270bc61bbc22a40538c86051404c86d30dde014a369c05f0da51bbe0618cda80a7190c02f814500a6069405086dc8dd302ac01380cf017238346cb80a101463d7c0fc83611c1e16bc70486e7824a1b6679386b28dab16ec13346ab83f216bc79385e31f2117be21f818c896305140da84b1033502663218145013217bc6828695834a016402945ef836a17bc024806700b230f469682b31a4e0afc69982a70db234ac31a845304d21a1c14745ef828a17bc3698c3c8bdf02ac0da869503021b9c36a82b3057a0a9c35581a51a66349c6978d2b0db209a405e84530c6a33b434385ef01451b9e0da86ab034a34cc2838f7d0db305140b186d9040233b236ac1451a5a1b4e0d280528da309a4229865b0ff917be1a882908517009c0908201017a16bc7068f270556253417c8e088133190c0da80990092019c02c8d2d1a0a30f415f86dd1a661b6415986351a4e0a9c3438d2b08a609a414740998c8605140da80991a0a31d40d2819b0c7618fc5a885ef02c607e414586d10d5a02846cb428b9a0a0c0c3698d5e8133051401381b50daa30f40d2862b0336112c31d863f1ea62d442f7816303f21b9c27a8c5b024201b404c894d06a20a2c14c8cb08dcf30f428a86d318951b560da86d501b61a540c086e7034a1b7469984f50db207e43188f350baa191437481d28dd715f41c946e98a0e08a4696857d057a34ba373c6fd0d3a1c4a36dc6310baa089236ac6950db61b52371c31d0a451b660a286d88db7035c36e81a50db51b763568cec8db705140da819b0c7e17bc3568d4119da0064082803c8dab05140da818100a6069469986ad19da1b540e9864916a21b660b186d783f201c236accdb0a0e34b415e82b31a5e0d3c693833d0e0d1a560a2869500a6069468446d3803200f2368c0d30d811b1e18c85228d831ab46cb46bb898a166a35ac1250d670c144a646b188a605aa356c2010b5e3cac2c446ab828a014a352c1190202004c2d846a383363f1c7b646438c8637ec0318d0f02061a860d281b513ae000c029469d898e06c234dc01b02862c7234ac1a30d29190e0268d0f00b206940da86431ae6041400c89d68c87343c34d8c8b002201640d281b5039a190c324469b8d36386c0c08e4f01b601640d281b504ba014c00189d701fe04fc14a808b01120ea40ac8e4b0afa1d3a34dc059034a1a560a180528d1b16d476c46898b7215c41fb852c8cbf09742cd424d828607b40cd8153033b185431d404d809a07e40ce824d0cbd19d60828660849b09341304673836e016400d81a913ad0936026819d0cea3744689821100b207e41268c9b002219cc72f8d130422326c0db81f902c600240a08e1d0d1219b607f81051aee034433646898022016409180310bb617740cb814d0d0303e41ea803e849b01646e88e5f024606dc013802f01ae19e470e81811ce619f47348453013a18dc318830105f219c47388e6d049a105c2ce821a8cfb0a9c736850703a61914051861106d619ee1808e708cf301640db81410352058c79a8f388ceb06740db804d03f2051433a8cf9034a086610c819a8ceb05140db82190ce919de5a885ae8ceb067c0cd822f034a348a339cf270bc600c2336ceed0cd3028c2bc821285a7027416982288cc301ac123465f9cfe376472b81bf045e05140cf82198c762d440b14211842214e410c465d9cd209a4229809d0cb72e8c14746598a0e074c32486450c42184432b82f91cde0aac7344657818e) (ReplayFast.packedGroup 6 0x7a400d81a702a514560de814501b61454652822f0cea19640cf4515837a1a6c32681bd028a08bc0cf863b16a2064432b807081b706f40a280ff020a036c65285150c0b08bc0cf86050c79036e1e48d8301b61ab43b68da8832306442d746598c7a312c302c6710c09195e0fc85ae8c9b05f47154053805a06f40a280528c8b066c31d8b510c4707f42d7461b82460464701405380a2348a016c01d1b96014c6458d0f0c3619146fd81190c460154008802c8c8b007412c861a8c870154316c0111ed9188e08182591bf5186e0298c8b1a1e01540088e391b9638fc30d84770bb63db230dcdcb1c72014c6458d0f00aa00447b681031bf604146b98e3f0bb619ac302c24903f213d40c845ef8996166a2f5c1190b6111de11781bf032e304423b8009033d11de117812301ed0cf60df822f0405055612c8e3e80a7007471c80531bf6343c02b8dcb020604640be8e1b0306050c00d81a71c9e00f42f585ed0c2a174c0aa8131086a391415b82b31c921044725419d8286066c0ce8154861313ec27c82d3885e12f2148c397065a3c1a126c4110621080e08c847681d309a41464053803a0964029407d80320932029ce391b96007471f8d0f008205f470d4041824608bc0df81430036069c0cf863b16ae18540c181551c9e10d472282a10566391c724802900b60be47a5401d808238f46ec8e57004e06f400e80ab00a6328406480cf0172030c7008e871b4e35fc27a8d1b03f23d7c05180550b5e3a241b08f27024a1acc74140539c7a014c02483091cad014e0558e3d1cae05140de8d1b00a6380408c80cd016a3a1c6d38f5f01463a2416083611d163a0c22983050c71014e71e81bd0156009c1018da700a601f47418071014607e41a885af0c6a3c9c343894d02d603a422981811d1501f605581bd004e0aac74380c71afe13d40fc80a30b5e0dac7938e89024a2532029c1bd00a63a1415f82a71d163a0c22987fd0c6a028c343807c80a7014c0514203837a009c09080bd04023a1c2d782bd05563c9c7428f4f1d0500760208dd91c7a007465082031c02046420e8d1a8407395c10180551a35080e3568da7028a06f40138f910bb6177479a814d128a16bc3fe81f9040607ec27a8d7f00d6004c2d984291a36041434d807f007e389419a832705ba09cc2e58e8104de0a04229843f1d15007602082911c0238f472b801d00920194169401d9c7a376470081191a36040c0de869b1c4a0604745801d1d06114c79987fc803b0a9c15582a11d0a3a1c740841105d60074098803f029a1872148c0411cae38f414880490613346c02d82d39d0a0acc1698e80849b069c12642d3837a0afc1538e8b0da23a0a148c0411cae38f46ec86ad1b4e035c68d8291009e049474480e903023a2c03881f90b5e18d434380a306a20dac3588e8281d338f40a281bd004e38940c3801b034e1a6c15682b9033603a47418e810c7e09a4007429181ae05140de802700e207e42d7862d0c6a3c9c5ab8687129a066c0d38e2503023a2c051807d86a2014c74282b3054e3a04741826908a60a42029c2f905f63a0c1b58e88809b007c0f6807c808301343218027036e014c6e8804101560b4c64d805f019e02e47378da11a26028c7af801106c239c473481251f0d0b4e0558dd1036e0b4c6fe80630232033405a8e6f1b42028c0508f5f06c207e47388e69060a18dc22982c11ce50b4e19e8dd1036e344c169804f0242368436b86791c3a060473985ef061239b22f7c2b3054e19747324309836e141c0e986490c9a2d442f9809d0626114c175830885a7344c05581b7004e0b4c6d086d70cf238740c08e730bde19f473445ef97ae114c31b82f906020c1c7368e711cea105c2d6821a85a706dc01380bd1cde0adc1608e651ce60af41558e6d1cd20bac39f40418c86014c6e880411bfa04641698c9b1a26107600881030b610b4e6fe8dd10232018c0db8d13020604bc339861f0c4638745a886210c960b4c6e88dfd00c6107435a8da10232040c097861f0c0218740a685cd0206034c6bb806b003200fc1ef807e883b046403189790c3604bc0818d128083014c020833d80b2344a020c04d0c86014c6e881b70082326c0e38da11a2600447b685dd029a251420e804f024a39c430280d901a239bc6bb806b020a01f403f803d03d207b419e81a11c3a39942f7815e8c0b326c0088f6d0bb63cd479781b7038e36842e68163001a028c1a8836b051a39a220ecc9b00223db42ee89450bb6065c0db81c71b4218140688d7700d6041420e4605804e06dc64d80111eda176c3088f35038e36842e6809d0146181473882fb060a39b43a38e688c0b112c1b58e6905f20c1c2298e6d1cea39cc28986d28b9b07e4050445584de172a16cc42d09790106026864300a637440db8d130082013c09281211ce2368406b82d909ea07e410680a30cf20d441b58e1d1cd2060426f809d174605aa16cc0d7036e35dc16c81811ce601c40fc820d09be02743188f350baa19140e985070cae39b40f5c2bd1cdd01060298d130c863744026823f0082035c06d8da103d635da020c053009a190c6e881b700820af415382bf1cde39a4739857d08a611546d08071041a123c45a88b10b1310bc239445584021624795809c8083014c689804d0c8637440db8e6d08aa010427a81f9041a028c33c8e1d0302))) (q (q (ReplayFast.packedGroup 6 0x5f408ec259037a04ba029c1bd197236140be8e2d00fa34b2016c013005a322c02980c91bf5014e0168c8b00a601546874053802602ac0168c8b019e392c05c8d9d003a3d7c72680a306c2391c1828dcb024a0d440118155037e01047d5800d008f1a1c146403f837e3c82016c013005a00fc6fd80651c920af40668e4a805b007400980ab02fa386c0a18dcb005a00fc6fd8119019a02d47258d9d05560af47238e4900520be40208e3f0142028c10483971dd60232020c1bf045e047201fc01d02fa386c6e58d0f00820552016c01d002605f470d8d731b9601ac0a1817d1c36007c0c181ed018e393c72582b70556391472384350052003e13481570bd2003a009c013007e00b464d80551a2500b601f80130092011c016801d1a26016c736817d05660a9c15f8e1d1cca39a4739814108a609a432d8164807f004c01f805519f2004c01f805500ba011c016801d1a0a0f04026c2591a4500fe009802d003a00fc63681531bb633e402b8246808b10d40ce403f802600b400e803f008a013412c805301a602840be80f984123bac0898088808b0114026cc3d00ae096463a4045808a011c12c8303028e01ac0be814d00ae342402685fd128a065c30e80f907a204ca0a6cd0500fa37e20a4c14900ae019469641499a0a016c70540538dba015c360403f807e00b40a28013008e00740298049008e052470180651d32060c1598e9f054e3a543688e96829305140238050807f00fc00e802d028a004c0238053008e05f40c181491a4638ac74f805b0036069c0ce8e99086a0acc74a4149828a08bc0cf863b16a206442d781f909e9051e6af805719b500fe0168145003a004c023803f01b605f4097c3c11b06348c03e8e2a81b732943308c4a807f036c0a28051007d036e06d809b1a4503be0a2805380a2329201fcd830202380a009c03f003a014c0098dd11a2609646fe809d82321072009c053007e3744016801d1cbe070c0fe80ef1c3a004c0bf8e728027397c0e181fd01de38740e38da10246004c6bb8d1300223db42ed85dd032e3cd40a6816300121a040818dfd0cda13d2009c1c303fa03bc09181c900d6004c7b685db0bba065c79a814d128a058c04e8149028e1144689810501f200f403f83250356181c29440ef82823dbc5dc816280a700fc016801d00a6326c6e88d1301de36840be8e1d0282060c12c8dfd0232040c097861f0c022d440268d7701a602840fc820d09be059a077c17d1c3a05040c18e7304021ad43058f270be2059c2298e690556191c737409783c63baa029c03f1936007401f802d1ba2397c02981fd0246070c013814102c63c9c4a681fd038605040b186311dce025c6d085d5044a08a40c181ed1ce635dc2be80d31cde3d7c33d404d80d60132029c17d1c3900fe016801d00a600fc0778cf9002206f40a28f6d0bb63cd460885af0ffa067c0fc822d0402364c12b82591b8607ec08f8ded0b5a37c422d8de706d602a20fdc011021a16c2077c0ef024a04640de814504b20b446828e0f00223db42ed8f35182216bc3fe819f03f2112c11682570b5a384c22d86ef1c1103be12c8145037a129c0cf822d004e3e442ed85e11e6a18442e985af03f207ec12b80a101de005c00880131a4e341466d813501aa34bc273840b1a5a34c414d85ad1a560c1c69a40ef828a06f4253819b1f22176c79a85af03f2067c0fd80270c2202a41a880a10ffa158c2f085d70ba617744a2814d046203bc20e81a70432357c06a8e0d1bf205fc708857d07220f641c940ef837a3cd43fe80270c22051468286a5025e04d466d80ef01aa16cc6978287081634ac1b58d3083f706f436e841d038e365a01fc053007e00b46ed8cf900223db42ed8f350c4503ce2b885b907ee147a075c5e50be60c5201fc053005a06f40a28027040607ec091861b1a4600447b685db0bba3cd4608814d128a16bc3fe819f033607e42b1823101d603cc0d384f5007e16cc7158d8305ba10a403f8335064e09cc2e58e9504de0a04229843f1d3d097e12f859a8433065c10c41fb805a014c0fd82028657131425e41fb83f6026c691841d1c0507ee0de8145004e026c69180111eda176c2ee81971e6a18440a689450b5e1ff40fc856303f613d46c1821980d604142d980f9007e01fc2148287065609cc22a4203837a05141018da9045e067c31d8af71eda00446764203837a071a029c02d003a014c1018c6d0432364c0de817d03aa371c67c81a700fa1bf40698d4e848f09646e1421999f2080410c4203848e096463a81bd0d5a316c61e81030d3631fc0bf8cbf023206f4101812f045a187c5a886250b5e1ff40fc844f08a6095c0548cc1196216b41a88361197a32ec20586ea88ef145c65c4247837a11dc12c84ed0daa1a6c0be8df90232091c6fc44ed84b206f4276869b02fa1ab46cd44ed82061b0223bc6dd04b2341408c86d5048f00dc05081f9048d0cf627684ba85a304640908d9680a700b400e80531bb6054c6364247825e19dc30f4219848e06f40a281a70431091e0be8dc682a706f40a28cf902fa371c0d3864480a700b40de8145003a014c28a861b02a60cf46528c75045e091c23b82d10002179c09883db007d0cf60de869b0c9a06f434d817d067a37e20a9c1bd028a03fc081830318ea380c117819f0c763d4c30a80971b2e034c0be80891bf2) (ReplayFast.packedGroup 6 0x181220ec0a90be6173c05084f5083a095c2dd85e50c0a17f2305c3d70e5918161eb83d10e5917f63ba872b043e1d7404285e987c21eb22f2c3f7083510762f285970839179627a8264883b02a42f9841d0bca171c3e645e58b9e14ac2f485e50b8e1cb22f2c0f10b8a16ec2e387e306121f9c25d82430bca1f822f4c5c70eed179626d8de0883b028406984f50152173c29585e9010a10741ee871e883b10142f9841d0bca179c3958ddd1c0a040c69245f386620f3220ec0ab083a090c2f880f10b8a16ec3dd8309070a12ec6fa8deb1ba612bc40145f18b761ce220ec5f101ea03c439383851c0a349420e8ca68be310140178ddd1b82102c2dd821b1bbd17a6202802f0b9e14ac054808f065a0f342f487530eba1c7407885bb0ed6086c12183e91bbd17a605485cf011e0cb41e683d1043e1dd22f3c2430b761f6a2f2c7ad070a1f322e7c0a10b9704e4089452b8a561c842e584f50225172e050852b0e4216ce09c810e8b0718a4379452b81520f743c5801d07ae1e22294c56b074e3bda28bcd4d021633da28ac10102063352276c1051a0d139e20a840089bf156c2d144a78dda1b7a241c425087503e617182df19ad031628580bb8bb21b92057c0f9017602bc0628db7095e368a05dc483017634fc2578d46890735e42578d8c88d3337c05d8cc68333069401e89ab0331066e26284b8828706d40a181a30335119e183844d051d11560ca84db1cc11146127843f83ce08e221ac3b7083510a621184388783117c2fb86a6872705647754327810207d2192c08503e90c062de84e285b3136c2d142d184f6110a155c27d08850a9e1978f06851717042cd42878982166a139c4370c4e1afa137c5bd0b35091e2648522848315ac77a4237865e0d22118c1e5047908a6197834c843310b427e420384fa0cb41a541fb84fa0d3a0fbc15d03ed07ae2e38418838f170c11b4197806e039a0c9c32d0691064626581d90d8d059e1d4834682af15e404f821482ab171c0a9c54f0b35053601b82cc829317140ec8266828f17142cd4133865e0f3a07dc52b0b3503be13e834681b70ea420c40c785360d1a04dc1d704cd01f6216844480bb079411c4053875e160a028c1d504c5013614780fb0061011602f8030805b10bc25c40278a2e13da010c331079d007e21784f8803b0cc41f983ce8027130c16c400f803a004c0168e39001e326c05580cf017239bc6d080a31ebe0d441b08e711cd20c14689801100aa00c42ed8f2f02d60a3422982691ce60ad4732400f815605f470e8141001e37f406680b51cde36847af81831ce239cc15b82ab060239947348021086a114c134828f0cfe1a142e78f2702ae08740b3400f803e39b4007805b1a25007e0be8e1d02820acc732801f057a0afc1538e6f1ce639a405e857d086a114c6d0848309ea1adc0fc8f3502cd007e6bb80c703d5003e0be8e1d0282009c6e88e6d001e35dc6898183003639cc00f80451b4213d40fc804d04b2397a026c0270386048c7944045804e01b410080bd1cde0adc1558e651cd2114c134819302cd007e055830105f239c473482ab1cde02f406d8da0801f05f470e806b018e007c0f68e6f056e39940be8e1d030639cc1558435001e39a2016c01d005a0144022805d00aa341467c83c900990116022805100a601f463a8057187901f6028802d002600740be8183054e0af403e8057019a34ba029c04502920142022c05100a631b40228cf900b637a2029c02d003a096404d80ee80a3004c0288053026603246e1413380a601440168013037a0324374412f88ce11a42a3405380a200b4009801d00a606f401380ab04b2376c67c80cf017207f40088deb1b2616bc7938f5f014637b41208361129a0c146f34053803a0144016801300a606f40a280270156096430280cf01723a6c6d484f501463d7c0fc83611d3a16bc3738e96823b10c42a340f981f202bc0628db081f3350405d8d8680a709640de83c10186360a028c02d037a009c00980ab00a601446368c750232033405a8cbb0fa6316a06dc36b014501460168013003a014406d8dc3057a03346f540db82fa06f40c182a7057a01f4066811d020634ba03ecd051bf2384470481a70d45014600e802d037a051400980ab030601446e18de91bde033405a8deb1b260aac6f38f5f08a60be46f6811f0c71014600e8013015600b406d817d00a201f407c80a0823b34bc34d8e2e80fb06f403e811d016a33b434d8d9a823b01f405a810319d901f60de8e0b0516365a028c18302fa06f40a2805100f9036e06d8dc30182353a06dc17d037a0c0c06d869b1ade03046fc40db99b603046824053805a06f40a28013003a014c06d811d008b00b400e82b3057e05f40de809b19f2371c6f18def0036069c02240db81b631b412c80ee81b704bc6a782bd018e37aa029c01d005a06f40a2805301b6047608e8c6c81df06f4077411d84b2181465240db805a06f400e817d0306036c6e38def19f2006c0d3819d0c5610d42298de30542379a06dc01d005a026e0c1817d0136096403ec1bd1a4638ac74f801b034e0674315843508a63a541508e9680a700740168145004e004c055805300fa31b462580c71976047407f825901b504761418cbd04b2049417d8041194901f600e802d037a05f408e8d4f1b8e01f467c411d803a05f408e802c825f)) (q (ReplayFast.packedGroup 6 0x3ca063c3f70b720e5420c832d018e0db235ac5910b351ace2aa857e8d630cb4356c5790a8d1a9614c82c88d47109421b45158ae6094c28a469b8aa615fa120c42b048109ce212827309651a5626c8427096519f626981b08cf3098c0e4850a8ccf189c366465d8ad217f62e084e28bd307540ac81ac892f17041d98ef4801f003c2f4878b096e1c841eb83e1092d17a61ec83d1092f1e1c197878888ab00dc0c743ab8d2e0d62070c13d04c9003e22a800f0b8e12dc07084970bd20eac77a867f0bfa1d2a1d5c71b0756195e1f087408bfb12b406985690ace1d2427e82570ea213841218dad0402390a2f4c5c7092e12dc06985e90cba1ccc0ca83b51dea159c12b87390486199a2f4c5c7092e195c06985e9077e03c41da8ef50ace19fc12b84030cf217f40ca87c507da200a2fecdc903fa373a2f4c5c70bfa17a40ca867d0cbb197433fc5350ad2159c326467d8faa0cbc335c3e10f6917f62e382430bfa19ac2f383e10f7517f619783ab1db217f2335c23f0b8e17f42b3867f1dea105428f45e9892e034c33382570ace179c77a83ab0bd1199e71a82011b3d038600784b708aa03843a787370cce0c6c402866d0fb2179c31e8257101213e433588008cdb12dc1eb87368ccf034c3d3803b0cda065440080130cfa1f64078866719ce05bc0ff842f19ee12fc27882568cfb1fbc3d3832f0bce1ee41408257101209d41218d208cdb034c67a8ce901e207fc3ec8d110bce095a007c0e1001e1f94336867b865e19d61e887d88ce308743b4466d81c2003c296c7e5056b0f643dc42418916110a007c5c10482115400782b50a5a16163df83d90f5514b62e085850226045409c80870e1208743ad42b5801e170415a82410e510ad615a800f0b82125c22a80d30a5a09043de83fb0cf50ad615a852d8be619b2273c4a509c50ad62e0800f09ce15ac2b387bd0f7e0fa43e5400f8b82125c22a80d30ce219d41f286a307961a0433e85670a5a02542718ef5094a125415d82b509ee12b400786950cee1a6a351c5c10272099412b856707763bd234ac69519de0b7c675469b8f3a0f9c3cc469585c60b946d746758ce2170422a86750ace139a33ac3510b82125c06982570802099409c8674892f05bc24b856909c519d633c8695048608bc38c80951b4919c61a8845501a619d41fd86710ad2159c0b782570d0219e434a82430bfa03c439c46959b56080472046818d021f341f587da8d030f9c1f687e68cff1704132467d8e160f9c386467b81e219e66ca82011b99125e24b816e8cef0aec15a82f08ceb0d44336c66d0ce31704273466d8a6e159c20083ce88ab11543bb866d0eea0cbc32c466d87a21dda273c4ab09c509061d1824088ab03843c084550b82195c25b871f0e7a139c2b3865d876a3bd232bc39f0481139e3c180f1077e1dcc20183ed1baa33f40ca803b0efa18f43b744558b821dd400e85e707960f3412b85371dea139c13240e18cae1974070871f08aa0f843b84455865e0f5c3ba40e18cae034c32e84550cda0cbc10f822107ae1f343ae80e10e1519b6069872d043e088438e86fb01c30eb409e808501c1191e09e826688ab191c32b865d0cda19c41f087af07ae1eb42f382570f76090c22a83e306361e5a22ac7bb095a1edc27c84548ce704f404546718c8e195c32e866d0ce20f843d746718c8e195c32e866d0ce21ed431e83e30f2d19c632386570cba0f84336c72d0e4e0f7c392866d0e6618f6262863c8cdb0f7c392831b0e6a12b41e9872b0bce095c39c84f90cd7090c22a433d89820cf2333cce7040233ca32ec5cb096e19743bb46658992166a32ec2210e19195e1ee86570cba19942e583dd0cba0cbc1e8872a8ccb199411086fa8ccb045404382210cc3087c37f465d8cae19742e583d904421c1a32ec3d90e4d195e38f86570cb30f643b846578226045409c80870e02195611187528c9b12f425f84c109f5191e39e86470e8219341f0871a8c9b088410f86fd0e76020609c8081021d191e197874307ae0f4438d84b70e89191601b80e48637132c18d463d862e0bca31cc3e307ae1e62318c5fb0ca9180e0ad81ac83af075c301462b872a064a311c14f19e118766ac810319990c6e18d82f28c37109421c4615832a175a2f3c3f50795175e30a85d7020604146ad45d78c2a33440808d008a57162c12b802e896f04ec089441d883a12dc37f807b0e0d12de03b80750eb1107637d871d00f21c9a1d3c425032a0b3c25b432f865e0f321c8c1951b9d034e29585cf083a0e9c06982570152179405085290e6e08ae1eb87d881a7028405580a90a521cdc3c081e10bce373c67b82350cca194c1c8807309ea034c1308dc118d2015c0088f6d03aa17843a785d5034e07bc11545158b76147a1c8c0a1015602a41a885151a9a03640388ddd18d233dc02a80191eda17842ea85d7045601ec1c845e7815203c42f987d8874f14ac05480a1083a186c2f385cf07ae0e9a301c4cd036117c63018666874f1c7c39b8243074e17c4120461b8be602a22f3c7d90eea179c1d382408c2b33d46df810b1a95181617187a28bfb1f6c12187748bcb0cc41fc83ce8a2f07540d845158a2a145a20ec0a1083a0e94054441d815217cc2e7841d032617943d683e10e55145628a8d5d020a340a2f2c41d0142179409e81968a2f145c6e045e58b9e) (ReplayFast.packedGroup 6 0xf444ce4835906a0e044b3451f87f6147a1ccc3991703094411d4b7f8b7609441324b7987b60f444354b7187b60f444ed425583ce095411c451f8b76094428f4399865e0e6242bc21f0446215a5b3c4db0bb92d7e10f8b708e8f0cb43a3449f84461cf21ccc27d07322d9c5af849f0bfa14e411e4b75875e18fa1ccc39916ce0f441ed822310d62cbe04183b1069d297604185b292a315dc0b6842b091a11ba1ccc27d07322d9c53544898aee25421ccc39904fa1224572845113ea29741a783b30dd1297604186e9843a226a244c451165d0e6613e86e916ea2de45b38b7f09b60f545af839914ba0fb42ae83290b421bcc22889dd03ba18a4213848914dd2dfe1ea8a7296fb29142214b7584fa2d9c10f845116e52d9e26782f48dd32b843748b110b822dd45b34399865a0e641a34b7b89ba11fc2844b798a962dde2648474890f09f42434241899e09025bac54b099e1ad2428c22310a12dce4fa83d513b92dc6111885296db2dc41ec8b6c96e32a5c1ee891096df125432e4b6d87c224ba5b5cb6b15170f641e88a8a96d72ce454b46e9843e114450245f788461f4c35385fb1d8617dc37289770dd20d4c4c24b69849e09925b2cb6516ce2b8244fc21d113d2d9e1ea8a7096cb0f6c1e88a6496770f7459d4b6387ba0f6c4804b6194e20f8c49749d187d227425afcb5f07aa0f4453a4b5f95ca0f6c53445278a4e07ba576caed07a22c0a5aec3ed07d22b3a499cb5d15ca0f5c4994b5d87a20f744934b5b933e0f544db49b993720f444e04ac99592233c1eb89b695930f441ee88cc90ab088c42a4a6b95920f441ed8a6a96b3087c4fbca0107a227da5abc54d16ab132c23a4ac994ee0f54573465387da2b22313c6530c4e07bc5a3843a96a7088c4074783863a1e0a5a5c3db1259121e264842b090e110a5a4c5750a8d2d1e138807306992d165a2890507b624ca5a2c3e307ba29d25a1cb4307b60f7447e4b4394da0f8c4954b41968229dc1f1893496830f6c1ee8906934326844cf83e3119d26861ed83dd119123464d083e311a12cfe265826e946313845188f2509bd12962528300951f2a3c1e88a9a92b7278c1e889e49217256c1e8895c921324241e883d71215242654283dd121112ce2598f250bb92cf623c8586966f0f8459b48438442210a59dc3d112452ce61e983d915c12cde1e983d912392cd6270855b0b412cce1e983d915c92cc610f894a965f087c4fa4b29843e25223b6c24f02da1db258fc3d307b226da58ec3d307be0f6452f4b0987a60f64573484980ee212257cc3e312a52bd61f18a4e95e70f8c4cd4aef87be2402574c3e1117d2b5e1dd863e95a70fac2d04ac787b2238255ec1dd0ac61722556c5c503b2098a554c3dd134d29e61ee8a9c948f12742914a458a8608f2521c577042d28562bb8a1494830f644994a3f8ada138a273c56d09cd14662ba829706d9124618c84910a3128f63138439146b11e42fe4a33827a106a518c42709c212ca3b6c5770ed923d65188a3311ea0f6c4854a3387ba0f8c5264a3187be0f641f088fa945f24541f18a56943718c40f74a1582da11ca508cd571ace040c6724a0d8856121c22249d7874a0db24eac3d1113926564248221132927461f58abc939b1afc31386a2828f152c0a349ab862e07aa4c8c21f13f5261623f86b2848309ec120498389ba11fc78749818902142a4bfc06703723c6a4bdc1d502b606ca244c4890cb925de2ad84dd0b4125d655784dd154d25ae26d84e11611253e26d84e1155125161f483eb14f124f603d8079104d24ee2708f0e84df1524137493981520392145c549051523ce26c8aac8e7f136c240873e86b3024c1ac48d389b63c3a45ac4dd09bd22be588821f140921f60ea81b290f71264238485d86fe21ea000c1b9000100fe091803e8083048c02043c188f60f02374c55b0dd11a8602c86a08ffb131c0d7460d80d61832358c54d0d611b8e2e186e28137171404d40c78ae2031a3e9c47b08510a562df8294801316ec004404b8b6a012a295c5910a551ed622d800c8f4712a428e47838b2e036a3b9c3a9083d1db60f382128e9707241334747872e0d1a004c2530011059621684c30889003600681648ddb16b41ff4169828a05a2276c6ed09da3712384c7170e0e0dec38445618ac2155c2ae8b248e8321f41eb881486cb0d9420141c38282070c0b1473f8aa63b142d0473d90ba212410f88b88e5308f412b420f88e211b4107857501510f06211842909ba0f02390c1390b76099238dcc4d0172350a377c37d07020e0c54d419988b60662376c10b020233ea306c019020a01fa2fac5f50c191bae0a081628dd3137422e46e7837a1ff2025c56709c9001e02580068dbb10ac22246d9884610da23ac5c50d6911c623a853508e117762a985a0809b053c21e400d801a000c02645878ace161a2e8c4c9088509de13b85d10bb91b5e268859a8dab15ac2fe46d1812a36ca366c473003e11d231fc4ab0a7d18ce3198ea9089e3aaa319c45308b63afa30bc56d0bf917b6215847282cb18cc0b24199838a059207bc347011900f621784be801315cc29d4001845e069401e80f7000200240cc403d8c2e3d0431f85ed170e000c01e4199836a0662363c12100da0092360c0d1014505a60de81688a430a041a282ca8a3b14742cb85208d6f0da405440f384a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8e1c188868e972ad445b837d15b11cfe39f837b071220ba39fc959070620b2379ca7d0706221233ac4a9058518a618e87a2818b136c062869a8a3f04ec0a44495896e0292241c08d02290ee63a5850a873315a42df83b5092a139219cc5bf07723bd201ac31700690b4610f89c0814b08f40f381e50a8a029419c82d1079a2d644dc433b867621544c7433b843e210a052c339014a0b44379832f15d90ce6052823d03ca079c1cc8339115e270a19cc399047a076c2a2833906760ddc1a4834700e609c428f84830e890cee3148b8106760ce41cc823d03ce2e5c598814f043e282c5b9855316ae125c2408a068c532e0419d8339073208f40f289c9172e264228fc23d03ca0e643af433b814a0e643f243398a3e18a43798399047a079c0ed8675043e279419c833b090519d611e851f0de60e640f38b308c531bcc1cc823d03ce147c314821f0b922792314c51f0de62e041cc823d03ce14c42a283cf07ca087c4f28a0b07be1cfc4ee8b55140d147e1cc823d03ca269c5cb8b1e873308f428f8675107e0e640f38628907f147c05288008ceb147c11e81e50ec918a610f83d113f5147e11e81e70cea147c5cb883f113e18a2241c14f1436120a44fc21f05222dc2314c629107f08f40f281e70cea147c5cb883f1df60f445c6483f972e26ec11e451f8cea08f40f385390a8a0f3428f883f137a227c1e8896112de0dfc4a5489f87a2227c10f894506fe27ba4dec83f0c5308f42a283cd0cea079c314483f847a07942a283cd0a72147c0f38675014a0f444da89bd137e262c39f883e937707945cf4675814a08f42a283cd0ce9072e2658279039526c61bd8ad0932326c477d8990936326dc4d983ed0e7e27145ab8b5a932321041108451131925c61c188aa92d708844234967812608420c8c5c5032120fe4dd8221029204e441f494b9322154c5948945829e087c24b848113fa2d5c5b8494387b22a221d5c3ab0dbd227e2ab855913dd22761cb81928de71bcc05287e48923132c2484197874a065a446c5791e051bce1ec80a50f711ba658183d91545193e1e989688c53087c5d545ef939a2e922e4c3d313e9125e2bf8ecb0c350ece1c4837b111d03b62db85ee814b0b4407680a508a2280424b8a930766228c5be821d1381125e5cb80a501da0b44194c3d315b90c8e5b78b06814b029407687e0814b3be45cb80ed08a20294118832307aa267c4ee8a45076608744364323936e27d42e48a44814b2e5c5c78451084a03b42c88b3f0462223419180a5092e250a052c0ed172e11441188b8f111a0c8c1e980a513e226cc53d83b3043a223a052c0ed172e11442c88b3f046210945c7888d0646157419483ed014a053c32785a10de21bcc35486290c36281c23d8b6f1405193e5b78380814b03b45cb8451171e08c44468591167e0c8c1f683d307fa26344e289a709b60ecc0528841012a2dbc2798dba864726dc4b48abb13ea053c2ae81dd06462a142e4c3b30dd10c8e21283230b921a9c3278483067e07ba24bc9631296125c4b8488d9416272441883b3043a22aa418cb091539125e2ae832907da125a313c5670b6a045408980dd1de90e064b58b0d162d03b677c82d108a203b41188b9713722a1c1d983d113ee087444e40ed88a20e045cb83d101da2a2c4fd83b3113d03b6168838112ce2e5c1e88451128a0ecc4468451076616440768b3f16e208745bc40ed87d60f442288627129227f40a78ac10de21aa45b780ed0c35189e1d983d10c4e053c10e88308c4f0fac21283d10c4e1bcc5608b3516de2bc2313c1dd0c520c8431349458702259c5cb83d107b21644522890b128a2cfc0a78a8d15821bc43548b6f0fa62a22446c9ef043a22324b3c38108a22e045cb855f07660f444ff821d114118a60ee85650c511b461ec8ab287032e04168859104622e5c1fe89b507022cfc4b343818a9217045cf86b508a213541e88b9d014a0e022c1c3d9135d157e1e883d91521125e0ee85830abd0ece24b85370765197623c865c870326c44c5883f075e0e043684ac18abe2b02273c5bd09cd2eb60a58eea95832eb456089ef09b610fc11f85a6975b15740f985a1047e136c21f89fa95870fa41f58ac297570f644ad4ba987b2242a1d9c08307660d225d3c3e907d622325d2c42509692e86255818692fb13844be4a8d87b22a32543c3d907a22a1a5cfc3d907a226925cec279165d0dc61ff837085df09c4177497787d625da53bca9d07be29da5cdc3df14e52c3626c8b0c97330f641ed899a94eb172c42042d1972e0b4252bca7507b2295a2afc4db0abe168252bc3db14ad29d654d83df14e92e5e11e83998a8a0f32168c2d10732291205dcb7b017626125cac42b088d2e4e09c8148949715dc5254a0d8992283258ec4c90891292e14b8472948b2c7452283db07a2292a522ca4d07aa2a12168c4cf148a128c168436f89ea0dba546c3d115192e4675a8e17081a3ae21ccc27d073126f64de837f13612e3e2b3851e971b262c110883e971726341108840970f109c26c84b487330cbc1cc4b8589f211b25bec1e5010e07d24dacb7d137e0f9c4da4b7d87d60fa44d8475384421d4a1ccc39916fa2e1c0438b8497132e24420838313652e261c5837f10792e1e1a6854503ea0e645be8b8592ce2d6a5bec4cf09462df25c1c3e909c20b3c759496787b6) (q (ReplayFast.packedGroup 6 0x31c2c388010042094400781d7100a07540d884d30f4e079c2d683cb0fb20b3c059804a83cf1e9c23c80c7100215bc23689610fb20b3c65085031981079661b8c7b03523252063c56f085e0d0a059ccbd01660ea40638cbb06a61f22059c7a7100a1f9418f830f1971012e3dc87ef0f4e0a0413a82cf19590086025830d18d630ec23c833d016600840f281ff096e1f6439b832f020604146398673189107966358c3b047a079c0f287810ed212dc10e87370e2e040c09e8c7283ff1e4c07884b70e6d02ce635856f03fe0c643ec85ad01650cf66358c99194608ec1178792863332646588cb708da12bc217880083ff15bc2f283cb079a07fc2a085ad08d907fe6358c99194608bc3c9843f0f0202a40ff8c58861b31ac64c8cb1061a11e42b4858709c6165c2df85bd05a60c2410d8cb701660f2c227404b80960eec61d8cb108f21fbc23d880505da008419e88010b0232ac16382e506321e9a2c0c1910f4e0a042b5c2cf099b0cbc3ec42ed863a0c6c16582ed058d0086404830d0fca086c6358cb301660fac3ec80210f910eee6358c9919620c3423c85870776138c2cb85bf0b7a0c2410d83cb196e12ec059844f895e1f521ddc67f0ada13f40b783a3996e113c644404b88f21fe41d1804b0ff6123c2c0856b0fbe10043e183eb19650e8e23c83bb07461c4405187c318b2025430b877a88af1fb422b87ee84df1334137489b913623c41ec88ea91370f741f08a1e835f12042a9857f018a06bc372488f94822452364c3dd07b224322ccc599145a0f74477459987ae0f44478440f92520f745734407880e103c364440d87b60f8c4784135967624bc1eb8ae0823f103408f81348a6314c42cc823d0362003a442c1d7001d1ed610f884e82a3054421b4787843e26a23b9c13d02911bd654a838b110518b61c28389114918361c28389114d180644788851155116616c84590c3506be0e481ae8bd7085c35880a28b6316ec12980508b2315bc0b6858984a6084a275c1c913010e3e1ef887e868713c423641b389a206ca0adc15b060f134422242ed87520a0213bc32d0af2027c1b941c78a9a163c2cd413784860784119412d885e13aa08dc5371135045e18387b480ab005c13582e504ee0154018410d82da061a065c0cb1c8e113472840cb88a6113c75240c189f2162427d40bf8f0e01ec3aa40b799be354c0818d6280af1fbc3a7814f0ed1004637a8011068a006402b80b50192033462f4057880a043402b81370c3e2bdc00c812d0b8e00441a2841f0dea09f4158829b0c5a039419a8405026e187c31280b7025a071c25b881d1046120431f8824816f318c661838f196900660968011021a1bd41a183cd0b8e00642e38345083e15342cd82ed096e1cac1ea8724803316442c5802f1ffa001c13340118022030400c40b399660f1c658401980ae1bd40868011066a101400c80b3025a286c09b861f0c02183453b8c508167101402b8011021a02fc09b861f15ee18b2008c12d0b8e1dcc2e386f5021a045c0968a1b016e00444dd80b3082629dc6a18d3d019617aa059c11b016616c205bc62b025a26ec2098a77016e0a6c62440b7989a311405b8355102d29de31580a2839b06940da81cc949b00ec3a7438f86aa0e3a519c2530159286e1d680e694270b3c6a740ad865e100a03fc20b04c10066034811b015a042c00c807f02691a8625786a08deb171c09682b3056e107a28dc4c90a351af604f80e486270bdc189439f8b7e0e7a193c5390a86138c2cb844481b70c742e180da864b15cc0f183271dfa16ec1298325042a3b741324695810e3bf233cc58d098a0a2a286c4dd08522734354823f0d9619e2170c6f10dea1af42ec869505c21432506c16d141715dc5094a0782de0632484c23f1211199e26e87d30cce26024ffc16d042117de23f85f692ff12640c5412b85f604ac4bf49fd847e058410949fb8bfe1bd24fbc1611741146e2e281d9093a146a4f8c15d012d08660ec85c5141a127428d82190889273645a84590fa5270e09c8260835f10942fd81af08710ee626d855304ca08fc16c86f50bb20ee24dfc2010b5d26f617f826d051912c609484b080fb130c251807c8557130c21684a3055506260af818883330c1c0a08198846b077c11a494d8956185a0d7c14b035d24260e482628783156c1e0439f8ad60e7a275c4c109d5064625481908cb72cdc484462f898a0bd219cc56d0671070e0fe81c2837306e44a6864b0c5d066622d865b03310e7e1cf84e493770ea420d49b9875a28ca071c037013e0e9407144a7894e1a6a4c8c3d307be1e62000c0590001263e2a185350429045e09d8116915f15dc239484396ba22bc57245618ac2210a4b9c9a707a626da4b6c38b149906ae0ca81aa906b20d44b9407f92da01fa17ecf0b05f913ae27584b89143228453b46ad8d5a396468e81a71c4d1ab635681a303523452356cd0b034a387a198c3310d591c6e10d83ca81871c6c06180b118bd25be051821692c315041e6495983c61ab2334c669042120c62fc84b486c7157c418435b86c60d6c2a3459f9d7a3a842cf8eb8929713f428e49459cf23a841178df2915f0fac56248a187b20f6c52c489f813e084244dc5450425223e5d3889b07da223a442c8a107ce226242ac1df03ba274a421c55515a920fe14082c88de71bcc1bd83891125) (ReplayFast.packedGroup 6 0x124050c4d112f501260be8048809708c4007404988f2072400980c701a60764007823f047a150c1938445100220243fc8805099e138445a82e10f4d00fe00c801308f2012411f80cb0096094439484fd0a8a076c29c851b0bfa20143c0880110121fe445a8563084e28c43788f7b0786028201cc0390a7200fa065c0490032004c2a584790856180c00780cb0e5214e45bb8b8480df07940378c33034630e2037c1a5034e31f2024c06f003100e600c801309fa05bc1d1804908a600e2066c2b7089101be11d804b8c06003a00cc019009600dc03780c70e2e1e040668257046219c2069c25103aa003a066c7170f02094400785e90ce1032e128800e81430f343ec406f88f2161c51a853900a71ca4063404b8032014c02584e70ada11e451f85970b2616fc2478309043612ec1e5806d00de024c050879f08f61e92050c0a1100e1f8c3ff8b830fad028623d87dd07a21f3a049c7df07a21f42037c2bd05e5012e02984790fde012c402847b0ff215dc036c16d0d99012e00c84790096163426084bd0a8201b401b871703b2075c2e286e30e9e057c29187e5057a0acc07b86ad06960e1c3dc406d8b8a054a035c4cd0f71012e4008053101211e422881d903ae1e4c3a781950096015c0af810d0ff213f42708e22809711443c981d70e9e065400c84ff03f207a404b817303221e9c02584850d721754113405384a611e42c38053155a2012029c25308f2161c3f7857308f602cc3fc404b80a615ac02540539cd2114c71c404b85ba1fbc3dc828104ea398c2298e36804316740fc8c9b192e327c17f820b0b5a315464e806d02420d5c1e383f10bea12c200cc021003211e402586170ff1012e0108479009611ec30b880505da1f94027c19107b61e9a025c6170fdd008600c802108f2012c029803908a600fe2fe87f8807300e427d84fd0c9a150c39481fe807305bc64582ff186a3194641802908f2013c649844d0ff21fd425d84bf0b2e131c262854309ca1d243d0872900d600ec01c803f190d014e0b7859d00a601bc6418c8b009e324c17f826d089a0704274830d0d8901be2298b3d0ff1014e23c805308a6161c3fc406b98ca01ac0368c4718a60354050405382de31940378c5301a6014c0358c4709ea2dfa029c16f00de314c054835101a608b46328c8b012616b464883c7024a014a049c16f00de314c11d80d280df05bc645826d05fe30d46328c830b3a00a40368121012632442d68c87037e08bc065835106aa323c06683fb077e03f430c8f41048a01bc16d805900b612b46428027191903362098415191a31c402d8103007d032e6418c65190e08bc0df81211916167412589bc80a7322c13682ff18ca03f40298612812731940908c8b04da0bfc1ab83c707e21a7c029cbb30519012e0b780490ace15c43fc80a90f92114c2268c5319260d5c2d58c90809314d429c816f0e5208e4024864d0efa1fd4401878f08a6090c643404981a605bc25684fd0092012c02784530ef61fec121878c809f320c2578c928097325c2578ca8809305bc6528c5b1916032c102877a8033012c0f380190a7215dc394401983ce012c23c80cd0d9a00642368543009d006623c804b019a1b3402980490032024c0f38021061213e4263804f0a8a081c1ba813104ad033602980490032024c0108479019a15041ba83010fb21f241ab8cbd078a31ba066c0530092006404981e70096008423c8473019a1514103837504ae075c098c23116de015c0af87c906ae3202066c47908e6079c025804e80a7012c0f38479079a14dc2a0854508e6013e0b687288033012c225802108f2014c00c8c2f18b601241df832f0be610041e685370a8211b40278c5705020bb431e84f8809f09b417f82e505a9012600c804b07fe100c2ba8049073a0a4c1074049865a0e541b9401983ce012c225802108f205a41a8836706be0f341ff84050526083c19a8347032614847688049187e006463b4049871a1a643128f2f0c3e05ac4de804f009231b461e8c75019a040c098429388f20c5c165420f88f220fa0b4c0a90806082c4b088ae80a7079c025847900a6319c64d8c55193a0f1c107405383ce012c23c8053041e05a461e8c31078e31020b4c4790096079c107802102d231b465e8305024a0a4c39480a1015214a42a2853910120db41f483a10fc90a4e225847903f215dc10584710182322c0de863700b2016c23b8ca082d311e402581e7041e008417182cf02d202a42bb820b08e222bc060842f060220020b4c20f0aea05a421782d308e6131c10585cf16de293439b420f841e1ca405080a90a5215141e787d8841f15dc1058471115e03042a083cf06021f620b4c26d05fe112c1a8857505261a1479381690e5202842a2854306da083c06c814909f10b8e010826d05fe079c025844b05c60a3c3428f2702d21ca405080a90a8a14e44eb416983f2082c0b48c65078e3242171c26d05fe0b52029c44b004231446308c5b078e0c14136805305ab0c6416a405398c2316c62883c7185e0b8c62e805307961f6218cc30d0d15014e2b48c5b185e0b741728c5705020e64029831e861b2ecc14741ff847622120f3c479018e15dc05940c78476003c0ea80510b2e06c2025c4790ade012c05985bb00a208ec00740b382da11cc2a18212809711e42c3804b04a61e02025c1f908f2))) (q (q (ReplayFast.packedGroup 6 0x81c3cb87af01670c5c0594207865e0ea43e641e58e62090439283d507be1cac197872681ef15f400c406f84fe0bd2003c019000e03dc037813b03ca001c07b806f0276006424080390e1e07fe1118018827700643b3848108fe1d84120876280df03dc003806f003211e40ff82070ece1d743ab848108fe1d843b1801308561d940ad82cf0e7604ec044871d03f600ec20e8cda845700643eb84810f9d089e00c87a509021e7a107c27d0e8d081e0ff800700de006409d8089040e004c107816b0446114437d87030e161c1438980f11425083e0038089083a07ee1d481fa840f03dc0a9c01903ca0064240815283ff01bc0ed41e780320796111871481ef001c03780f7027e076c0e5848283b7076c3ce83d10f31076e1ea83db0f9903de003801901ee11440b5c16b0dfe06fe10f870082d7088c3a940f783ae003c07b8479000e057c0ec816b098204345568253063a252a0b5c1d908f21b8a0a9c2230e1d03de23c81d909921b8a005c9910f5a0f543cb40078182078c0608efd00de03dc09f8087000e002c2658a448017030477e80f7027e021c098806f003205ac24087d707a61eda003c0c11dfa03dc09f8087012e04c42a7806f003211e4003800b02a6197c2e2866902da05ac0dcc47d09021fda0b5c7cf07a61ec2005c593005e0bf402181731e623d0c005400784be05c40be8006826327c406040f781823bf42f48097046211e409d808b01ee05ac4f8814b026105ae12c81710cd104c62e3813b00de006423c826304a604c426584c10b2a1e0c18e83e5015a1474358874709ae1084138816b08761a9c76185f90bba1e543ed875110060e9c3d4416b8f9e1fc43f5879f059e12ca098c019026212043e783d70e5d04c63eb80fd87ae1cd207bc5c702a600bc12c82fd02e6010c371800a80df0cbc07b808b079a15140fa80f7027e0f342a2823d0a8214dc29783cb0506007405185e7065e163c23c806f1da6075c26384d309a20a040ea81ad015e283410b8299018705cc16440af84ae031a037c0f7027e0f342a2823d0a6e14bc1e58417003a028c2f3858f001e03f403784c10992057c0578259042902be00784790a3a043427e406f8b1e03dc09f83cb003a028c1e6852f0a6e151411e800f01fa0cbc2a084170506179c0458019042a085c11f825900de133c0af816d015d01be00c847900de05b4326406f847e13e426a806f088205cc166406f888e01bc150806d015f02bc061838307121eaa061c6ad04461cea057c57b0e221c5438c8709130501be037870707be1c12037c0a301861cfc37980af00dd03f632f821481ef04ec1e685450a6e17cc051832f00aa120c11885e9001e094c10a406b865e00ae089808a803300ac00c87e50cf601aa059c27b05e101ae01580190a5901562c7871a8033006423c865d0daa0a62029c1a7034a35aa015c01908f200ac1cf8399053100ae015831b0f4e0f7c1ea806a805700ac3a784b70e6e145c2698054809f131c169402b805611443c985c7009e0064029823f016603dc400803d08d608441328297027a028a07bc809096e1cdc40284ad032a136c27c8dd71a3203c408281030fb235f46ff832f0ce502ce25b87370bce08aa029c4b70e6e00ac2288793009e014c00485e704a613c43ec880101e20e42029c4b70e6e00ac2288793009e014c40082d3098a01561f187a680a7201440484ad032a136c27c8dd702123462015c02b0bce0f342a28052809f006414c801d005719b43ec401980aa03dc07e802b13e20062015c05501ee02cc3fc87e513e21fbc23d804f1009006605987f9003200ac23c87ef08f60bb440240f781820152059c47901ee11e400c802b00aa02cc060c2310bd2003a059c2310f26078c0b6839308e222bc0c6818b0e9e135c210842f0392052c40081ab032a20c43204055803200ac23c8131037201542bb816d02d602cc23881d904a6030202ac019037204c4015847900aa07640c7815f0026146c27e82531559015600c80fd0ff206e43a7813108a21e4c402847b0fde004c40084f709b2065473a8d1900aa399c13d82e70f4d06e6098801901fa00ac23c81d503ae180c0c688050fde05b423d87f8831305b40c6416b8aee05b42f68188826304c407e85cb0e6e0f843dc816987ae1332098c0fd0ed21e0410e871681fb11e407bc6170bfa031c29c85670e51032e30e8d48814333fc6de81051ab101263fd87c307d61f7a01cc4cf0091006601c84790c2e0062024c27b05e900863c481950fa9006600c80f70c061d3c05087f90026200437c803908a21e4c0ca80cb0092319c61b8c9b1932325402c844d05fe327c27e84f7004213fc09181b88197006407b86030e9e004c400803908a21e4c0ca80a10ff211e4065817301fa13dc40284d91cba34640d48e2281fb13242e284490566148a065c01901ee180c3a78013100200e42288793032a028406585c50a3613f41298262819702843fc80190026200427b880509b2032c73540f7814200e400c801308f2185c22881d903aa20043fc879309ee20143a7819509b2327c73581770197114c71d40a18072006423c842b142900fe2e282468073006423c803f00720284215801304760944394853903b22e12050c42b02b6003a024cc9908a6320a01cc479003200fc0508049018e003c06980390479028605080188093) (ReplayFast.packedGroup 6 0xa640fc83510d8d00960128683137901860928cc88083008c20482fb00c2184434780610616336c09d82f7062100a60148179199d00a622582f900c200a422d8ce509ee1b4c2568cd519a205140208cc880cb01c40f38cca80c30184032822680c70a9466c405f80c6017c113cccb00e230b20bdc1bb02f5074e0ba8ccc82f7140c0e9411f80c2047a06bc17b02f205d42318c2d199a00540f285db1822035a08fc0c9023d035e66984f7095a035a100c01508c613dc25681e50307176c60880d782863342038c1f7055a336410081830302333c666807119a606dc37586350d0e072c06b80e90572335a100c17b03ed01c60fc8ccf040201c466341e7800e336c67182bf19ba0ab40f38cd8840f0bdc66d41ff81b23d7a0fbc00719c5079e0c18cd303ce046466441e783ce00a417b80650c221a3c160806505ee337c0fb824c83cf06dc0f341f7857203e20f3c17b199d035e1a881e701ae331a0f3c35503cd035e06b80a283cf0b0466f41e580c200c20e2c25919a9019e03385070629045e03381c5022d072e17f8cda8133334c0dd850500ce072c67180990d0a178c7f88466839706ec0338117199e14140ba8ccd002a177c01841b981163bf20cbc38907162a4a0c6c3a50c8905ae088888a82b7056c0b588c100f222ea0b5c07500ee25020adc82d101601ec414415782e2098209dc13b1b0a0b9466e413b85d60b7c66d413185be04c42578691184a0b5a098c2df0625044649e884911b1020e02a83fe80d70f841f18a5080430cb45a440198536110a003c01900d613242a585c5000e14ac2cd400788f201ac00c81d90b8a091c00384c900420efc041851504a6098409e8289013e055c2a2854308860a6c1578ee281070064035851b08f20764041800681fb04f413040838026037c27e4081810e0452035c06b0032001c23c81d703b2057c22a406b8032001c122808501050066003806b006e06e423c801902da062c0c6810f00d606e400c816d01fa091200cc019010212040358779043e03043b040fd800e01ac01b847903160634087806b0042001c04283d304bd0206010800702221d9c04080fc822307a4003806b006e06e400c8479043e1dfc0b6818b031a043e0ea815e81bf00dc0c4406b80d600841df8039001501ae037800708f20ec413e8037029a0b2418f813d0b8e059c0728747086a1adc51982648043001c010806b017f0214122406b804201ac003808381823bfc0b5406b80d60084098825f07be089a035c1910042001c060832503c601ac789822a80d7001c02a813d0b8e00d4003402b80d61d62010c02b0042020c089808e810700ac0108007065e020c3958149065e08ac037863880570084003801901ba034401580bf011e0cbc3ae822b0fae11fc3e8827d1de2087c7638774817f04e4003402b800e04e4010808f065e072c31c872a80430084015832f017e037c08787af07b61e5a087c3d907be1e7207bc0f706f60e143df40f78f560dfc3d740df865e00640c880df05e60bd418b827b04be0f643f184810fb9037e0c883cd000e133c26981b9027a151411e8055001e094c0b6811a805700ac0c880070c7216cc39540bf827a001a015c007003211e411587d708fe1f4401b824100160ec413e81fb063e0b32010c01908f2043c015875d0e56175c0a4822b0fae004c23f87d10856056c3a18021043e1dd412a84f912a1026e0b6889e80db0fec28a406b86f61d6a015c149065e043c00c802b04be01ac24083e10e5d01ae08783e10e6900ae197810f00561cd41f087b68057004c197810f003211fc01584f70e621fd43d987630bae081c257807b142100ae00c810f08fe00ac0f28007065e00dc120819701be039c05483b708a20c7c05f878b0f0a0c3c0f3402b803211fc08781e50856175c009832f08f2056c01581950cd500ae1978656800f006423c8007013608e40368013005603dc0fb875d0ece1d94035847f021e1d8c38e842b0bae056c0ca873a81ef00ac00380f70462092c3c440f7805601b400982390136001c3ae87550eca0cbc0358111083a1c7407b85d7095e284411d825109f100ae1df802b03ee001c087806d002608e404d813b03fd07de01581f700d900ae11c800704fe00ac0898734805709fc036809b000e006423c847f00560a0c089871c8507021c398815d04fa2e5213fc06d01fe04c4044406f899e01ba036c23908f206e413f80c103c615dc0b682170cd2028c129829700d909fe11c809b00321d9c240876084bf00643db84810f6106e600c81b90fda11fc3f441b983720062125c06b048b3bf40604239800e05220ffc75d0e3a1d5c3b282cf040d02de05b872b02d60f540e5872482d705ac1f083e307ba1e5c18d87ae82d71c9c1ef83d90e4a0c6c396412d8f3e0f543e740b787ba0f5c31c831b0f99026e05b81e9000e026c197816b01fe022410381ff039600643858705059e1c4c009812c840f0c0c07b8dc3021633e20b5c0070032088c08986fa813707a4046816b016e001c00c8223013604b6387812d08fa1c420f3cd611aa2040c66e416b83d2001c04680b70032004c04d415387121c4a04dc10f03d205ac111809b08a21bec38986fd0c2a1c0a07bc3031a9d02de003801903ce11fc07b815303d2044c0f280b707ae0f742768207083902de04481e507c20f5c1f183dd016e)) (q (ReplayFast.packedGroup 6 0x9ee13d8a2e850718cc72a407b80e2208c03d884684ff0f7c481427b87c20f7c4824277902a0f8c433426d84da09dc42d837b109d09de1be838913e509b642689e1070627b2029c0530005067e55c8387163106660cf819884d314e42a1846e831b12a4371416b876200c2088c09f03190416088816b122e01d44d74019854a0062000c1050001097e196834684ab28641ee88e8849b0f6c1f18930849729e448b423d87b2233a11ccec309bd08c61c4896c84572c541c38ab482f305e40d6422790862bf210cc4c9148d07362ae8ad280431534010405980b20732103c13d1435048e26482188003048c00042058b8e26e207cc58d01f103a617c80e880ef101403b4203873609da100c397040507de2bd81f683ff153c4ac41fd8b1e0cc20fbc5530ac1079e2028ba883cb13ac13041d38a9619920e8c4ef0011072e1908359006507162158b84837b12ac14a41b7875615fa0dac2970aea0cb41b641a989a61ad20d2c54b0dad05ee0bd834682c710e4318816283472bec078893e833f067c59184e1164d067e26d84dd164106665928b2d09b22caa0c1ca83071222620bdc41906de106a0b7c4dd116a27ec22f416383be07ba0a2c16f0309034e12980d28287131435a414187ba230209dc14f0d5219442938438824f258419541258d9e169a07ac5ad0da603d427e4121885a0caa08fc4db174904660ca8b86822f12d42f8823281f3131c14540f58b86035a075c8431631035e2c68286812b0a5c06b4077812a01dc2ab85590aa216e4344853b04a627ba06bc16d10f5026e0f1888c80ef01dc04a4099852e17b204ac5530fb501de03b80950ab227d42ab8abb0aa2026437685a901a6026c4db40d383c63d6c04b409b8446026c3864099812a156428a89f4812b155c3de855907ee14543ba40778aae15542ac89f915be03cc55f407180e201dc03c88d480e3244c03a89ac80c71bbc0318389071629ea033c62d0de900360068d1f1a1a068c68b40658b2e098a031c6ef159e1bbc1c38a8080c3018475b85031d19018628085051d25017e1f38ada808f2b8c5618afa808b0114454888906f2225a022c045076621fa022c38510b90106433886d070a21da019c5370a8a0852018c279069d00b60ca813680530f7c4cf4027911e0f841ee8a9a8047131426980a4802f2ccc54740158a8614d4109400d801a396c0d38e28801b06a40d28e20800b13140164003802e00140018015199e02a405181f9015600342ed8f35006500360328c2d03ce00a2001c0170006001666381211991000e0138cdd001a001466c8015199e00a402f8065185a0d841b58cdf19c210240018cdb0d260c4403380f8802f00340148015199e06dc0328c2d00be008c6028065185a00a400a8ccf004e337457b801719ae001466c829d0005005e00b81e4804f00c40038026806333940028cd9005200546678065185a017c15282a30006338c324817a801b081c1138cdc800b072c00a8ccf000a33740188029036e0194616805f001900c622d8453004e3392002ccd1002a333c0328c2d005206dc17c805f001a114c671844b022e33940a2800519aa00c40208cc71992336c092811904da338466585ad03fe13f400184ad0c761a2c0cf80f505b501065a78b4d0252338436985110a1d00c600a8ccf028a0be40328c2d005206dc02f80230c2230147b085db16a20d447c88163015602540184005802a333c0a282f900ca30b401481b700be008c0028611180a3d842ed8b5106a23e440b180ab040a00c60518cc6800b0be40328c2d0052005466781b700be049c663803102c618d479a85db008a3e4400280ab01460d440234031802a07f4667401599b6005466e802900ca30b4668800719c6009c67284af0062074a00ac1f70082336401481c902ea33340328c2d002a07942f1864b0132339402f80d709fe33440da813a808300a402f8065185a11940ba8071199a338400a82fb0082339428280610552337a020c02900ca30b40ba8ccd09520802014c06319ba334c020802880c7334c1158029800e338c66c8029004e33940698ccf0562335c134819902fe3332014ccd119b200a40328c2d19ba336c4b286851e4e034c3738cce8053018c0148cd880c701041158cdc80830194616800719c605fc666801501a6333c0a08cd1037a07942ed8f3502c626fc0fc8cc701520dac0208ce08053001c0698ccf00c633740ec8065185a338c0bf8ccd002a00a40f28ce10bb6178479a85d30386047c0e24061881203ac0f24041853e335c1548cdf00ca30b4030804080c7338c0138ce508b6018a09dc1a303a101c603880d382f207da038c0d319a60a641b58cc708d2079c2ed897900e23322069c35d0531000e0db805f15ee2d447c8800301561734234406780ce04ea018c01500be060c0184027804e334c02f8ce30a260afc15282bb056230b466c8cdf19ae033c7c882690bb630447978f3501a6333c66885af137e07e466380a906a2089c14640d388c605d427b8cd1199a12b40a140338b5e3342013cce3004e118466c82bf185a112c15d82b119be335c00b8269019e00cc2ed8f2f044e0a3a013cce30a2613ec01384ad19a233240bc8ccf079233542d6851501a508ae15281f6844f001c66d8ce305fe018a0e2c1c51995079e02f8f9082770a7c6714003808a000c0b1407182de) (ReplayFast.packedGroup 6 0x17c023408b811607d2233cb0f07b22aba232ca5b07ae23da1aac35514c60f44537436587b60f541f1891c868f2be446042a9868e036c1b282a8889323b41eb8a2883a311241f181d088c7118c1f183d51185118e45f83d712a901de2ab807707ae0f5447b446188c223341e988ca88c30f841eb89a485df1aa417786a288b70f5c1ea88fa88a724b41eb8ade881323841eb89f480f701ec1ef83d914e108a6039822886531024543832883b70cbc0ed444f95ba0f5c495444d87be255a225c3db142d112646483d51199111e48d83db11ed0d4e4cb83d913310c5e1a98936845309c411442f184f20c5c178444587ae21aa221c81907aa204a220c3dd07c221fa21fc83b070a21021e4c94707a62522095c4db018a234c5b3812b0a1101ee52983db152d01c603d8071110d0eee1f083ba86970d2c46d83d511bd0c3618688f885bb126416e43958b1e1aea17bc49b0729026624580988573163415c42f38b820142054c209015104c617b813083a30f5c4ce40d1891a2e5205bc87307c6208204ac0070792124c060857703c605b41098217047e074477e81490d82034417980950322135c05b81b9096e17cc1ff851906ee3c3c3d483df0f7502de1e480c10d2a0cbc05b443b91a6242406244358da22c4a213caa507b22c12207c40f07a20f5c49a441987a20f7448f441188220f841e988de8823278c1eb88dc87ef279c1ec8a00879307a40038499079203040fc857703c605b410b83f70822104c0558a0b1dfa150406a841901ee107e73c86db1ca5106601a8417879a002a209c1e30aee05b44b7441189f202521fbc0c103c6164217cc1e707ee2ce40ca82f887ef0fdc0ca8a1d07a2287a205c95b07b21722204ca8715250fde5458a9687e310842a18bad08710fa647283e113d50f9e4a383e111790f2605f80c10aee078c0b68213042e094c27c809501450f1e1e3892307aa24021e3c3d707c629921e2cb6316c10f0e111884a877f136c0e642d18f0e0f641684343876e04f401b8938836b0e5c0da42e785ce235219ec34307c60cf21ddc3df102500d62e3813d00690a3e1478a7f0712225217ec2fd070a0e2c426414d876205321d9c21f06bd0e4e1c983d907c224b21c9ca9507ba243a186c3d111f501ae1c9806b06190eae1d588cb07be23221d5c3e115e50c6618c8aef12210c661f083e314a509fe13f8318874f087c1d1ca0107ba238a1d0c3a112260f7454c43a187b20f84498439f89b62c6a1ccc81d07c621ba18cc31914a90e5613e8b1c85132744144430f861e0e144d8436786ce0e5217ec8530712279216fc2df05fa29b21cacaf512190e4e035890e86030d7c10f89a0832f065c1804391806e0e360ec8a0686fb087c01441478992051a014cb990052269a1b9c37313ba0f7c4f24375940a0f644f5437387b60f644ec435f86be0f741f189dc86df0dbc48b83df120d0dbe1f083e314b10dae42683e1101d0cae19589e507ba23721b3c3e107be23f21b0ca2b070621921afc8db07b623821acc21f06b10d761ac835d06be087c465435f87c6087c4cd435d87c20f7c10f88c886b30d644ec83e311b90d661f083df11b502662ba809885b71b2416d8a9286af0f8c5a5417b87e605ea1aac3d507b62b7a1a9c3d715d50d461a8890307aa24921a8c3e307ae299a0d1c1a314910d3e1a7821f12d50d3e4c9822310b10d2e1f183d713b50d0e48f83d511f90cf61eb8a60866b154c2d1427f87c209fa198c3e107b224d2195c3e1158d079e0f3864f121508f611e8aa911950c9e1f18870864b09f401b83b10d490c661f18912862b075415b4313935a0f644e242e585ca229a181c30314de0f7c54a42af855e2a641ed8a54855f0f645cd429d8c1a2a641c58886838b04f40734165972a071415786dd0b2e2e540b2829d083d071636e8597172a059420f829b03890c462238541068d0a7614e81c4861f2a741bf8a82861b0f7c47f430587a2250a181c3d907b62942180c8a3070a220217fc9cb044622ca144c28915b90bf61ef8a9285f71b04108428d8c02088c14642f987a60f6451642f38a820da445742ed85da20ec1c189a285db0dec1c4883c8307060c1bd838311150bae1758ad107162262175c37f12e108f61f0823c85cf0f844d642e587b2221a171c39d006e04f435e41a9875206a2170c3d915410b7e1ed83d9149d0b760b68a4a85b71b241f0892a82f70cb40bd425f872a097a0bdc62b072a05ea16bc195023d0b560ea82d38b8e191a167c4f70a750b3635385f9174906a60448236825315142f540b9817202c46274069998602e46da4025825201a401241438352050c24a42cb829e058a139c4d3051508d611f8234835706ac30d40d38ae6034a0d5c1ab0d5d03c61678272807700ec07886228583094c39042bf88f6143215dcc630192366205ac0b9016a31e2070c5c701c10ae62628154856f171c3f942b380e6058a085c0890a8a0d22080c4d90a11032e0cd8541079d028606580a102160404678428d936a0a344db41ab8c0e06aa156ce1908223ada13ac7ef0f4e09d43dc40638e661cd426d8738804b0d5c012404580c60112154c31d0ce90a962508a3e85470f6c1f1872c8543131c43e429387022c3a147c37b0f450936126890307ba29ca146c9c907da26ca144c65316090a1e1438e1508122e42143c40b1721)))) (q (q (ReplayFast.packedGroup 6 0xf4c54c40b580d6137413f409d87ca135c065409b90f20f7c4454095851e1d2a01fc05d07b20a4c1c0803f0869022e55881f5144d017602e894f12e9017655b88f31565010e1ec8814807b130425d4011802216ec06980c0804310a41aa4011802202fc01084b7006a2b5c13d803d002200841db8037027a038406086bd05a611bc0bf815d006a02fc04a82810d4900f60108011076e12dc07080c1006e04f435e8773006a0b4c237815d038a07c40bf81c9047e2b5c05f80ab0a9e1634003828107da0aec35282c9007a04bc26b833307960f9413a80070086049413f40438f760dec3e54021802202fc0608eff129a009c02180110182025c0a58021129a3bfc4f880bf000e02540fb8045091d010e00880bf018227c40f18eff0042153c04d816d086207f432d403f89ba2c1a010c54f0042171406b40218022030477e8097129a078c05f80370042010c003804507da12640bf8175007e11ac36081ce808b03dc3dc87e506f21f22021c01101823bf404b81e301ba035401f817102da099c2cb846a807f085c52185350c99008600880c10af20e9404f801f0c9a15044b0837080230114008851f018206e40228011155a12a40ec831d0a3a135c2e38473052a00fc0c884ff0a9e0ea406d832f000e03d4154809508ae09c440087d901e21e9a008c245008a12dc06081b9008a0174008815d02b20084003802f02aa0bc426a402f808600ba008c0c10372022c02282b900ba171c060894d03e205740f4801104c608fc010832f02960d4409686390e72273439840218182007c2094011865e001c0fc814b0b8e07240b8817f02fa19a412c80c90836100c12f80210022033c38c870f0e2a1c4433387168117017402281f10752022a034c3d714d1019e11f836704fe01ac4e6836e80bb025c1f780ae80970f8444440498e820f841e98818808b089c0ac80451dfa012a023c31f0185011611381e9018207e44a68047095207640a4813f010e01241de8045000e11a473c80690c9101260238191029204fc04385f31489011e0608047049e0172023c0070182253405a808700ce01141de8413044e05740b080a3026a13cc11f80ff029610041e5809d09621a0402480470f8227343e5416183f207a40ab8ea11cf201a433782491be501a65a886210b5e0894729817300d1055e0bf817505f60982033c007044e030400f815d038e10c403340c3858606041624067838e089c06180c1016a007c11f8087129a05740a5815700ce08ac1c3819f10021fbc2ad845880cf0a74033819702c227343f34157803e021c4a681f102ba052c0ab41c7818202d400f8087026905861c583850e0d055e11f854f03fa1934089825d0966005c2af8a8d11a62daa09ac055090a11aa021c58d09e6010c0bf817d0509007e14b82dd02da126400f8470818703042bc80b5010e253411381f102ba056410a821302ea05c40b9816d04c601942c980c30be613ec04184bb086207fc1b482c904e204d400b800706c60a7209ac007128a167c3ca40c3844e03042bc81f1042605c4131859300ca05b410a815d0a9e0d6c2358430816b03040dc80c1038e104c11381f1016a076c13c8f070a6e25bc14c8175018502d606081c70826089c0ae8377075e0d0405a81570a6a154419780070296058411f8477126615fc37086df0d523b0c09a840f0c360a242d2416187fa058407580a3042205d40b8806509f611b412d4161829615fc37086df0d523b0c051821102e201942368135081e186c14485a1073e0c5a0abc0c1038e104c11381f102ae08fc05183cd042e05d40b98007044e05742a782850a8e24cc0fb857f0dc21aa41f8840f089e274425340b5875e0d041a283770182071c209822702ba02d429a8161041a0f34003823f02960274143825d049a2d045a182bf06a90a1e133859708da2d141268b4111a62d9204ec17f02fa096404e41618296028c1088161026609345a08b4307820d5212dc1991d7d02d611380c1038e104c0f880a3042e05d40b98299063e0b1a04ec3fd016a180469d8cc51c3202746fb415782ae1b0410a41c7818206e40608227027e0cb40f8815d038e099c2cb859303fe086c18481b5097610c20e3c57902ae05740ac8291072e052c0bf825b083e0ab426a81c7050e001c18f83ff09f23ac402f8eb70c0a34ea143c291072e0f940da800709660c7c14342ad85220e5c2c68021000e086c18f84b3050e0ab2259c7df0fce1f7415f87e2883f05f40bf817103f207a400380c99c2e330c064841e89633a3c7568d371d761a8473b44ad8d521f4a24acadf07a62a521cfc4d9073d04ce2008132870f22c455583871615067e0cf88b8845708ac45b448f85b6125c5b64485898a2912113c097018103ae07583d1044d12064f683d9141111fe58a83d9156911f61e2824d168a03145a04477898a11b2170c2e116010d8e19482f906c62dac26d85ee82af055c10940019d2237cc73c8ea11b16000469c44738982148a010c58d085e0082237c09707de095a034ccc3019201a43608e168207040c031446d89f612e2235c4fb09750aee7038de51a52027465740b5816a0aea1f6c0ab03d207e411285d50bc20fb2234cd391cf2016474843ed9986190c69c405f9d7e39ec2578eb0802331e40088c42808f017c02341f5832a257a023cacd162e0fb4023405f9586) (q (ReplayFast.packedGroup 6 0xecc06740e183aa00dc0a2403b800e007c005803b019e23d41ed83dd021a0384370821f0afe0d7c2ab81f5088d00ee073800b019e00ec04b83b28077033c005803b024629cc53789850dc2043447a41238076033c0058357049a0f8c35988c50dc2053c256410b85ba069a073c0cf0016039c1ed810a803f002c0068b43003e15f4091800b1681039e15180e68247033c01d800b003e087c0948123025604c405b816d06bd04c62a9824d080e0f740c0412b8016042a094c00b0f3a048e00582a2822300444d0401f800e002c5a080cf003e002c34d86e10dca1b7c2ec8ec300760a8c126810d034204441ee872302560a845b1411183aa0684005824d0d361b7c76186e50bb21e6c09587fd0789043606886a902220f74070810d117d0446354895714be043609d8229009900ee067800b05460764005803b0217039c1ee82231025039e111886c819f004400589a0812f05b405b403b8952115200fc8f50017007c09e80e70b8e2da40038097001a0b5408880cf04a614541fa800901fa135c0e4800b006e081c03981d1067a00ec285846302761b2a01dc74d0f4a1e4439a803b0fad033e00f80e705c607fc09e8097006e0edc00d40b7806e25fa00fc01f00d707540d6401f81ce025c00f851507ea07441118130803f056c111801f104e0f8c43c401f82b6088c006839902b6088c035801f0222039c003809702f2053c0948377030e048c2bb816d0eda043424c81a903922edc06781ab016e10bc08585ea830f061c1f188690bee21d20c3c8230bee205a094c14f000e1a6c37086a90852048c2bb816d025105e640583e3105504a6003869b0dc21aa42a9814f009a04ec24b843904e201cc05b8421069a1634094415b81ce025c035832f03a101ae07380970756088c0ad401f801a039c04b816506ce039c04b816502220eac00f836f0b8e09fc0bc806b02f7053c15f415b877609da088c0e702b6039c08881d90b8e0c74254862908e613f20b2c3a90112064a086c4990219056e0ec825300ca0632088c1d909260432073c5c701ce044409e83ad006e24e40bd815b00220742088c011030e044410f8164830f0044088883907c620320bfc011069d05e61a383df15d1059642583e3101d056e10f834a8263110c1f1844482470c9c40f41118442088c46383e3130d03d62bd82ed043e09b2073c01106b903861b2830c81a30f4422d40cd84d604c2062c4a3064902f60ba8178816b12a41c840958272099a006c00d0322076a03ec2af1142260c181400d801a0044241800d00fa065c00384b7058204e404a84a3022211540e480f7018902565c9800d801a0254068827d11e902560cb80b504a608fc006807d000e025419780f506ee081205ac095033e025413e80d105ee01f40cb80b5012a0bdc006807d000e15ec07a80cd039211f205ac5730b760b3a04ac00d11e9006e04780e6801b063c1bb80f5031e065c05a82530246001c00d842b091615dc0b2830704b204f400680990e7d006e0cb80b5049e01f4129818f0246171c0088007086615ec00d8259017a128c0ea809502fe0074005409589e6025400e81a2817b02d400d8197031e0ddc12c84a3006e0394105818a803706cc008819700fa063c05a825305a6024409184f3049e001c21984a3030e00347fe815b1a8a36440018d7b1ae2360405e81bb003606744be8836816b063c1bb80f5032e02d40708099034f028c4ff40b58b8e01f40cb81590426004403e815909e60384048800709460eac1b780b51b2207b471941a3812201c40db8d7b1aaa35c46c881a7003607040ce897d034505660ec8158831f06440f181d5031d078e0c7819703c6094c0ec821483c7078c2e381970422085428a841504c908560c7807d000e072410b421183b2063a0f1c18f039201f40cb800703c6094c091821683c7004400380e10429063e0d98225032e063c1298515082a09820c7c159044a0edc0cb821100fa0044048800709e6128c006815b03c63642066c4a3031e019406642258366004400382d3042b128c10a409982da0262062c2af00f603144504217863209fc062836e842b024473c8e311a72362c0d3815a842715cc1674211891a0432102cb6514d624ec1aa41ff815a08120fec32d073615e404f837083eb0fe428a41e3816a0dba0e7c69b0d660bfa0e3c1390d79065e0cb8011038e073c0f181f5044607f41ed8a5d109507f652e885283eb261c1ed898c83c7071c1b981cf832e071c00881cf043e08840f1821f03e3088453a41e387b6297441c41cf80220df40e3c4b7032d05962458164837308fc35541b7812201c40014197836e065c1ac41b7832e00441d5419f86ee03d20cbc19100220c020c8c4a304fa0ea418841838af6127c4ca418189ba23fa0bfc6f30772060a0b8c40d04a905862ab81b682bb15cc2c44125824a20d20acc4c909361b8a076c58b01d90556166861a826b0f6c1ec895280d301a449383d5120901a61f18068825b04b41b0412f879a0f2c2a085a9033504b61c5837f10c10496092838b06fe20ba092c8330706258a080c419089d03d613e84a3062103c62b980a3042903763e383830e29036e4e689fd0781035e78a810081ab0cc412540d38a120c2c17740cf88920e0c43183d71021032e1ec8a36819328e41ec8a2481870f7c50f40c1860a125205fca8d15c6) (ReplayFast.packedGroup 6 0x4ec21483210a8a00ec3968453020e08d4244403b800e1a6c36f8ec307ba0f4448c803b1241013e09a844d12b900ee0b6803a809b1aa409d8b470099011e2c189c88077001c0f983eb047e259c0b04021802200ec2e380470042075c00381d50b62014415b823f0a2e134c263800b0296013c048805900e204142a98459108901660fc8d811af6000c02c864915ee2d442d78d7502e6082c6278d450172190a027c03b03aa0adc28b84d30016052c26385c700a208fc02381d70b62001c0b2832f00d601fc03b403b83aa026c01d80470042120c0b685b10aee075c027808309f206d4134896e807707540d681d50cfa011c0eb85b1000e10cc01d854d036216542638065047e02b42bc832d072e0cbc1b88209023902b60a58077065e01fc14684a68137011c0d88597027e099a023c2d50042075406f81d70136011c03ec0e30152023a023c1d50cfa075c0ea809b0b62011c09c807d1385026e52e832f015e031a03fc55301ba11643e283830e2501de38c82230ed501ae005814b00ee125c1e34021800e12a424c802100d601fc0ea85b1056e02a433e803b802200ec0e786e10dbe3b0c01486a9013500ee008803b01ea088c1ed838e815300dc1d281c680ff01ac010801100fe120a04dc22301360b9411183030db202b405d82e910d901fe0358021093212a40ea85b1056e270c09c867d00fb08fc03e803706ee3b0418780e500fe083405481850296036c1814043847a088c2208043103501ae00880e700d6008406785c700923b241e640498092088c23040cf8b62033a073c5b100d600d401080cf80aa196a056c97701d101ae01084990952011a033c2230e3a0f5c3ae40478b62002c0a5843311ea171c0338050805f023c0714021815e02b424c81d50b6200841bb839703ee06b42d881d5000e052c24b80550d3a1f541e887e0804312a424c80ad0b62001c01085790e8e0cb414f836d00d600bc10d402183aa06b424c84a9015a00842d881f714ba0044003804700aa0454138828d0126055c36c823f019d0086057802081a702240184021865e02b424c84a90022031c0108089113900862548499015a002c063814b0b62004400381f7051a034c1bb857f0dc21aa401040d38b62002c24c81f70952031c0ba814b000e011c138843d019e08fc08d81570691033e35385fb1d861b942d282eb0afd031e2d881fd0016052c1aa8b410546033c2fb8464808f0a6402340af89a609e417a40ad80220ea405784b705aa16c40f58165015902f62128162815f0ac40b385370a7a15042a282d5017a17aa039c0af098a16340978ecd079901060088007002a010418a8145018e0384020c04100e5031e069812280e7031c091807301a704341ed88390442261a063c015096e005452e80730052027610f837280e7005404e80c7096e01ca063c54d16ae03b412b8aac80e701cc262858d013a1534069865f018d034e089801480e704440948183069e027400a857b014a039c21280d306ee0a44018812d024a2e2403982ca825302745ce8014822302742a680150b76050c007409d802a12dc00a809d0272120a074c69b0dca17642ff86e10d52154c21184290db22dec4c184dd08be11740e18ba301d1034e34d843b09b61b8437285970bb2034a04ec149025604cc0988271028a060c1a781110d361b843548437084204a434d86e50bb202740cd823f09ae0792094c69b0dc21aa421e812903da056a094c12902b72e7c4b941458b960052099cb7f001d04c6317812b802a02940074129843e04ec1e4411185fa087c07a40fb8a6603ea07ac43f07120e2c4d340af8b1a1c6a020c4b7002900ee2bd82310081005600380110076087c057801517021daa00ac015001e0386269851680770384095803a81c303d400a803501c2044207ac32f01ea0dac11188c707c2262207ac035002902be00880af01ea04a410f8ac8825303d4057803a81c30f5c5a980e0822321444c540f581ea0bc400a410b8656087c09940f5802202bc208821f08c102be19780110262056c00a80af028a00442e3810b043e1d940888129077204f400e80f4825300d41a7411188760b9a085c015015e056c0a2801102160ddc09481108217004400a810b07d2134c16a81af069d056e00a80110c7a04c6098832a828b132c0ec853108e904ce008823c815f16740574131843e08f2095c32f0655042e34d86e10aa60fa41f384970216053c4c4412987e626aa088c03501e9042e35483e1118e013419f813a81cf215c3b2409d9e1e027425340d1854e0ea406840e1918e0f5c4c5403b88120f7401d40d1852204ca067c0cf07a20f5c49840cf95c60f7449240b7816e0f441eb88c4816f25a41ee88c280770f4446f40158022005200fc42904721a9a00ac01f002a087c3b7401f8eae00561f1871d043e1c7a006c0110675002e005800d1686007c01d80e702da02dc129816d002a042a01dc00b003e00ec06885b101c2033c5af838b022217945bc411186fe0e2c3da40d1800e007c01d811106fe002c09480d107ba111c2f288f882530f6c088c03b06ee007c0058111170204a44ab8a6f1432053c211816300e6034447a823714bd04a600581110e8a007c5c0803b06ee002c0a788f506ae0d940b88423056608da086c3db0219048e5af8b8a821b087c1e1403b8076007c2d880e78016))) (q (q (ReplayFast.packedGroup 6 0xba001c019029e000c33c84c1055e00ac11d823f04a222844e68b6f060500ae00c81a10055000e00c814f03420054052800300f60074019c61b032a06ac35381c9141e06e40324003802a00640d080a5029e000c0008033084a186c3578609007e011410e8b6f13d101162cb8b6f1446220c0d581c9012900fe1ec885503de0cfc03c833702a22dbc4528a030a521594565403380660f64191403396de2a9a001c019029e132c00a81a1014a165c0018467057e10d42c386770d19000e00c814f08521a9c50780330192077c0ca81ab046607240014033802a165c00c814f08521aa436586af0c121a9c2fc842309b2046428581c9012a000401181dd157a08740f7833710bd008e4e783d913a5005e00c81a1002a2914008815b007e131426584cf00462dac17c80bf0652053c019801716de030423d8066807f00440ad803f0066005a01fc01102b6291400a8019034219e42e0828b16de2dac05282f901f6162c2fe84a508f2128401f8049065100ce10f80010815006600c80e1006500f61ec8b148077032c510403980220b42019c019002a079c012802b8002003a00cc04f00563c144508a450b1e00ac13782af01f201ec2e081a505be10945b782f303aa0c0c11f847b003201c40a589f68057295c000837300220df2013ca2707b228ea012c073014900860008372803b00740618a18803b0f64225401591ea196c2c78001004a0b6c00a8027003a035413980210516132c1d085c100222dbc11e817b0725009647a84cf004a009c32d858f05150096000810a803b196c2c788f5004a0b6c2a5801c804b0004008823d004a0e8432d858f11ea005401385490b6a159c1ca859b16da134c2128021029e2dbc51e839317021afc08c889a804b196c2c785b7004a074c16d402591ea196c000858f002a2cfc013401f8a96162c00ec5bb014d0066270801e80270004020400b85320b1a004c54b014d000e11f8064800300440018009000205b44a88013001612dc01b83b7003a07140ec808f09f203bc2a2815c801700040048099001200040b6801312a200dc00e81d909f2094c036811b0799002601580018002002c009800905c60062004c00904a613dc0ec80fc803300040ff80568017000416a84b7129a002c3f7815f00d5000600c80130002027c01285bb0012094c16085e509ee263c24e81d90432174414d82030cb50096012807c80030064009854b129a001c01c800904a60b0403684f7065e12740ec84c9008a023c130800101b200cc1e64039818a015401c8a448033253400587e90fde006401d82c10bca040201dc00b0fba00941ec87b0804b0cbc0fe401980161f7400387c106fe1acc36f8ec300321fc4160806d0e5e0cbc1f087b080330734270897709ae1fac01e87ec8007000c03b809902da15dc24685ed12a210ac00980a313fe094c27c81d90992171400c82188007004403b8013000e016402d84fd004a146c00184b70076022420e84a3073a36446bd8d891b16066402e84af02a5000e03b8003041e0232001c05b00ee004c27e851b0946080408a8007027e10746b280031b22040c6aa405b80ee004c0048253155a13da012c29900ee0164009800709fa146c02d8077002613f4012854500b2017a012c29900ee0164009800700c213f4012851b00b70234044832f096e024c03a83fd0946016c141406184a603c2012c07700b2004c27e80250a6e017e251805f03f602cc20b405f8146001c20083cf00ea36e46c7805f01621c4a012c077002613f428d829900b2001c0fc896f094600940fd84b7083a36440018d550212018a012c4a30146001c200805b008a0ef46c58ea71d5e36d40128eb880b7128c003806f065e09f418f8075058e34ec75f8eb11d6e39ec751817700b6018406640778022002c3878761044625343f74075851a03aa038c55b02dd01662e082a480af12dc1db803700b100ce29e865f0065014e2bf86e50bb2035a028c4d7007e10b40cd402f95620f64588402180a225741f088c48017002c2198011005e001c4a687170ed211443c98021096e1cdc044807500a607540d6869d029602f4400405380ae1d3c0af80a11ad23524029822f04b235b2010c00b129a0082033c4d902a901360458ab9156a047c5584049829e0552021cb1907b22ae201dc4b702c900be008800b086600ec19c84b705aa04f439b805702be00bc050403b95ae002c010402f82d2023a015c011006e0074087809680431f941e887d9065e0ad200ec4990311002e0178021086600440af803b0b8e12dc005831b0c7a00742b980f304a6069c167401d809a00ec008802f096e00ac00e8048805701dc2bd84b7000e028c02183cd079600cc1f2823f094e00ac1118708809b00ec008802f096e0cbc021c0670e160f5c37d403b805e004401d808d022a010a01dc02f00220cbc01d82230e160f44386403b8ebe0f443ae402f805e10cc010801102be12dc035402f802200ec02680f7005e02a407b404d807600442e5808f01c6161400385570afe1b7c34b865b079a0f2c02a83e504a6072a01dc021002210cc0af832f14ba002c148803b00e201343df407186fe182c3e6403b88a20cbc52e83fb0a2a0044564803b081d01ae01a800a80b3023c0e2405187b20502026c3dd07a20dfc48c403b800e1a6c37086630d5202dc2cc814f009a) (ReplayFast.packedGroup 5 0x3c1d88007065e2de2003c3b1075e001c0088001001a007c39e400787620ddc2a983db000e15fc36f8ec30032008401183bf12ee21cc12088ac804709f41cb83b106ee21a444984cf0482014c448402185560066009859d07b60ec443780d113a900560088768801f00044548b5f00222102005c00f0002005400580190042282200cc00104460062010c00f0a7e00761d78002803300444c640178022003600080410675002e007800307b60f740058045075e14fa005c015000215ec111800b00820034000808100de261a00ac0010e01003e00a800f096e005c14a8824802f0a54007801507c621dc1788015001e012a00ac0110002003c0df86ff001f000400780110caa0a540008781001f0044110821d052a1da2005c00b043a088400888d68017000447382230022231a004c00107190016123817d0015000e0008005002200a404e8002800b000401082410042002400284d70006010400780168013000c020800f0012005400bc3f7003a109a00ac2410041002600180090b8a010400780210482109c17084db006500260018041001e008400b858f00120fdc213801d09ae001401984db09220b82007c015002e00640d080250022003c1608482804300840908001002a005c00c81a1004a0084013802306ea0654003801f0b1e051c2798051094639f2013c0170006004400f858f028e087c00a801903420094189804706a6090c09381e10eca065401e402180060004020803907ed007600a801700320684012803b0486000c19a81270de200cc331802c800714b44a68003045a00640d0800e8007000c00b80150032068400e802500220d4a00ec0110051000e00b858f002a00640d080030a96008401385c10516029c26180a50039009e00c81a1002a295c01280268043005c2c78003028e00ac0108a5708fe00fc093802e807f00640ca802b0006008402181df009e00f2010c1df002e163c0a3854b0032170414580a709860abc450807b032a00f412180208057005400181e9003e00ac52b400383d2005c00a80190342000c16f86e9004a00ec0ef802b002a005c00c81a105be009401d8679006606542c78b3f05c2109c01e824300020fda01ec4db0466045c30785250dee0b62019caff07b22a7a015c6270905000e00b858f002a00640d080030516295c0128033007e00f42dd802a807b009c00c802f032a010c01e86c30c1e04dc024403d808600bc013801903420b5c01e804c809f090c024c001090100fe001803e808b00043c0403f802e163c145812714ad00ce00b80030b8a00ae76783cc8007001c00c814f002e068400a800314ae009426280270066)) (q (ReplayFast.packedGroup 4 0x54000c011001a03fc007800b043e004c468800b043e003407f80090dfe000400b8007076e04f401b8343041e006a00bc3dd0019003e005821f00121bfc01a800e80170004005800d01fe004c1d180010026002c00b800d006a0f8c4ef400b800215ec251800b00320074002827d029a0c7c1078342803b00043b883e100190066000857b0946002c05a8159090e19643bb400d8002003438f80190b96005a00cc57b0946172c005400d801a002410f85cb0dfd003e0028002801b087c38e400596ea0044002800f001a034a007c00f00020bc400c8013001a01bc1d3400f82d60214178800f001a2b2200cc00d05e20082006c081001a002400c400d80de021c13c8b2f001a0072010c933001f003c153401f8c7e0ebc1da8002802b005438b400b8012002a007c011000b0024002400b8016003c38b401d80121c5a00cc005006100560088009801208741108015003218fc202801c8033002410e8221002a06f40034009801202ac255800a801300241118044801302ac00584ab0156002c00a84a30019001e00389c7003a18fa003c007000207c44c64007800e004c4e04007800601bc4d04005800a0ec41d78716800b0ec40038005000205fa002c5c5072e0ec400b849b05ee121c13e8005057a0022007c0110cc1001e1d483af0762) (ReplayFast.packedGroup 1 0x1f000e000c52e80008007000425b800280030014000832f001600160038035000600140044001800201a2005c00104f500260008b44800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26829 : (runProg 6 (evenMask 217) (s26829,get4 s26829 0) p26829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h69 h79 h84 h94 h96 h100
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have good : Claims4 f s26829 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u69 Z4716 69),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z1349 28),Z5488,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2452 u79 79) u103 103),Z6612,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3415,(R Z7438 u101 101),Z3415,Z3415⟩⟩,⟨⟨Z478,Z4862,Z478,Z478⟩,⟨(R (R Z1763 u66 66) u97 97),Z5759,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2677,Z6803,Z2677,Z2677⟩,⟨Z3645,(R Z7706 u101 101),Z3645,Z3645⟩⟩,⟨⟨Z653,Z5008,Z653,Z653⟩,⟨(R u7 Z1992 7),Z5840,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2884,(R (R Z6934 u70 70) u85 85),Z2884,Z2884⟩,(R u69 Z3992 69)⟩,⟨⟨(R u84 Z1012 84),Z5308,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2249,Z6224,Z2249,Z2249⟩,⟨Z3118,Z7126,Z3118,Z3118⟩,(R u69 Z4364 69)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4747,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z1404 28),Z5545,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2507,Z6688,Z2507,Z2507⟩,⟨Z3472,(R Z7510 u85 85),Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),Z4882,(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,⟨(R u100 Z1848 100),Z5776,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u84 Z2707 84),(R Z6833 u101 101),(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3754,Z7792,Z3754,Z3754⟩⟩,⟨⟨(R u7 Z716 7),Z5031,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2083,Z5864,Z2083,Z2083⟩,⟨Z2929,(R Z7001 u70 70),Z2929,Z2929⟩,(R u69 Z4068 69)⟩,⟨⟨Z1076,Z5367,Z1076,Z1076⟩,⟨Z2275,(R Z6304 u85 85),Z2275,Z2275⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7232 u85 85) u101 101),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R u69 Z4536 69)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4792,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1565,Z5578,Z1565,Z1565⟩,⟨Z2605,(R Z6728 u70 70),Z2605,Z2605⟩,⟨Z3527,Z7602,Z3527,Z3527⟩⟩,⟨⟨(R u28 Z558 28),Z4927,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u100 Z1864 100),Z5792,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u126 Z2800 126),(R Z6873 u101 101),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3806⟩,⟨⟨(R u1 Z814 1),Z5198,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2166,(R Z6008 u101 101),Z2166,Z2166⟩,⟨(R u121 Z2961 121),(R Z7047 u101 101),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R u69 Z4216 69)⟩,⟨⟨(R u7 Z1145 7),Z5397,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2299 46),Z6424,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z7298 u77 77),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩,(R u69 Z4600 69)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4817,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5726,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2645,Z6761,Z2645,Z2645⟩,⟨Z3589,(R Z7659 u85 85),Z3589,Z3589⟩⟩,⟨⟨(R Z595 u92 92),Z4959,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u46 Z1926 46),Z5819,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2836,(R Z6898 u70 70),Z2836,Z2836⟩,Z3859⟩,⟨⟨Z917,Z5277,Z917,Z917⟩,⟨Z2224,(R Z6076 u70 70),Z2224,Z2224⟩,⟨(R u57 Z3032 57),Z7077,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R u69 Z4292 69)⟩,⟨⟨(R u57 Z1248 57),Z5464,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6492 u85 85),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3355,(R Z7369 u77 77),Z3355,Z3355⟩,(R u69 Z4660 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u69 Z4732 69),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1379,Z5492,Z1379,Z1379⟩,⟨Z2459,(R Z6632 u101 101),Z2459,Z2459⟩,⟨Z3427,(R Z7468 u101 101),Z3427,Z3427⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4866,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨Z1779,Z5763,Z1779,Z1779⟩,⟨Z2694,Z6811,Z2694,Z2694⟩,⟨Z3663,(R Z7720 u101 101),Z3663,Z3663⟩⟩,⟨⟨(R u46 Z661 46),Z5013,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u7 Z1997 7),Z5844,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z6953 u70 70) u101 101),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R u69 Z4016 69)⟩,⟨⟨(R u84 Z1019 84),Z5317,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2258,(R Z6244 u77 77),Z2258,Z2258⟩,⟨(R Z3123 u92 92),(R Z7161 u101 101),(R Z3123 u92 92),(R Z3123 u92 92)⟩,(R u69 Z4392 69)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4768,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z5551,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R u57 Z2521 57),Z6708,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3495,Z7520,Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),Z4887,(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨(R u100 Z1852 100),Z5780,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 (R u84 Z2711 84) 100),Z6855,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩,⟨Z3776,Z7830,Z3776,Z3776⟩⟩,⟨⟨(R u7 Z723 7),Z5035,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u57 Z2095 57),Z5870,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7014 u70 70),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R u69 Z4088 69)⟩,⟨⟨Z1088,Z5376,Z1088,Z1088⟩,⟨(R u100 Z2279 100),(R Z6328 u101 101),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3245,(R Z7259 u101 101),Z3245,Z3245⟩,(R u69 Z4552 69)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4798,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1574 u32 32),Z5585,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2612,Z6741,Z2612,Z2612⟩,⟨Z3547,(R Z7618 u101 101),Z3547,Z3547⟩⟩,⟨⟨(R u28 Z563 28),Z4941,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u100 Z1868 100),Z5796,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u126 Z2809 126),(R (R Z6885 u70 70) u77 77),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3826⟩,⟨⟨(R u1 Z827 1),Z5214,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z2185 u110 110),Z6024,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7054 u77 77),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R u69 Z4236 69)⟩,⟨⟨Z1182,Z5402,Z1182,Z1182⟩,⟨Z2313,Z6440,Z2313,Z2313⟩,⟨Z3317,(R (R Z7320 u77 77) u85 85),Z3317,Z3317⟩,(R u69 Z4616 69)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4850,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1663 1),Z5730,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2656,(R Z6770 u77 77),Z2656,Z2656⟩,⟨Z3596,(R (R Z7667 u85 85) u101 101),Z3596,Z3596⟩⟩,⟨⟨Z600,Z4968,Z600,Z600⟩,⟨(R u46 Z1935 46),Z5824,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2851,(R (R Z6905 u70 70) u85 85),Z2851,Z2851⟩,Z3868⟩,⟨⟨(R Z942 u20 20),Z5285,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2230,(R Z6100 u70 70),Z2230,Z2230⟩,⟨(R u121 Z3046 121),(R Z7083 u85 85),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R u69 Z4308 69)⟩,⟨⟨Z1288,Z5468,Z1288,Z1288⟩,⟨Z2404,(R Z6512 u101 101),Z2404,Z2404⟩,⟨Z3373,(R (R Z7383 u77 77) u101 101),Z3373,Z3373⟩,(R u69 Z4676 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4737,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1388 u92 92),Z5503,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2472,Z6648,Z2472,Z2472⟩,⟨Z3443,(R Z7477 u101 101),Z3443,Z3443⟩⟩,⟨⟨(R Z492 u66 66),Z4871,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R Z1789 u36 36),Z5767,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2698 100),Z6815,(R u100 Z2698 100),(R u100 Z2698 100)⟩,⟨Z3690,Z7728,Z3690,Z3690⟩⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),Z5017,(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨(R Z2052 u36 36),Z5848,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2909,(R (R Z6973 u70 70) u85 85),Z2909,Z2909⟩,(R u69 Z4032 69)⟩,⟨⟨Z1025,Z5323,Z1025,Z1025⟩,⟨(R Z2266 u36 36),(R Z6268 u77 77),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7172,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R u69 Z4412 69)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4776,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1464,Z5562,Z1464,Z1464⟩,⟨(R (R Z2556 u81 81) u97 97),(R (R Z6715 u70 70) u77 77),(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,⟨Z3503,Z7562,Z3503,Z3503⟩⟩,⟨⟨(R u28 Z549 28),Z4896,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u100 Z1856 100),Z5784,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2738,(R Z6863 u101 101),Z2738,Z2738⟩,⟨Z3784,(R Z7840 u101 101),Z3784,Z3784⟩⟩,⟨⟨Z780,Z5039,Z780,Z780⟩,⟨(R u121 Z2121 121),Z5964,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2953 121),(R (R Z7024 u70 70) u101 101),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R u69 Z4104 69)⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u94 94),Z5382,(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z1126 u70 70) u85 85) u94 94)⟩,⟨(R u100 Z2283 100),(R Z6356 u85 85),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3259,(R Z7279 u101 101),Z3259,Z3259⟩,(R u69 Z4568 69)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4805,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u96 Z1583 96),Z5712,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2622,(R Z6748 u77 77),Z2622,Z2622⟩,⟨Z3564,(R Z7622 u101 101),Z3564,Z3564⟩⟩,⟨⟨Z573,Z4946,Z573,Z573⟩,⟨Z1885,Z5801,Z1885,Z1885⟩,⟨(R u126 Z2816 126),(R (R Z6889 u70 70) u85 85),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3830⟩,⟨⟨Z884,Z5231,Z884,Z884⟩,⟨Z2189,(R Z6036 u70 70),Z2189,Z2189⟩,⟨Z3018,(R Z7063 u77 77),Z3018,Z3018⟩,(R u69 Z4252 69)⟩,⟨⟨(R Z1205 u20 20),Z5423,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6460 u85 85),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3322,(R (R (R Z7337 u77 77) u85 85) u101 101),Z3322,Z3322⟩,(R u69 Z4632 69)⟩⟩,⟨⟨⟨(R u1 Z405 1),Z4854,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1712,Z5734,Z1712,Z1712⟩,⟨Z2662,Z6780,Z2662,Z2662⟩,⟨Z3610,(R (R Z7675 u85 85) u101 101),Z3610,Z3610⟩⟩,⟨⟨Z609,Z4972,Z609,Z609⟩,⟨(R (R (R Z1972 u70 70) u101 101) u110 110),Z5829,(R (R (R Z1972 u70 70) u101 101) u110 110),(R (R (R Z1972 u70 70) u101 101) u110 110)⟩,⟨Z2862,(R (R Z6918 u70 70) u77 77),Z2862,Z2862⟩,Z3882⟩,⟨⟨(R u84 Z997 84),Z5295,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2238,Z6184,Z2238,Z2238⟩,⟨(R u121 Z3056 121),Z7093,(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R u69 Z4332 69)⟩,⟨⟨Z1322,Z5474,Z1322,Z1322⟩,⟨Z2427,Z6532,Z2427,Z2427⟩,⟨Z3382,(R (R Z7387 u77 77) u101 101),Z3382,Z3382⟩,(R u69 Z4692 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4743,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1392 u92 92),Z5535,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2501 u110 110),(R Z6664 u101 101),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3449,Z7486,Z3449,Z3449⟩⟩,⟨⟨Z515,Z4875,Z515,Z515⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z5771,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨(R u100 (R u84 Z2702 84) 100),(R Z6822 u85 85),(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,⟨Z3725,(R Z7782 u101 101),Z3725,Z3725⟩⟩,⟨⟨(R u7 Z707 7),Z5021,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z2068 100),Z5852,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2925,(R (R Z6981 u70 70) u85 85),Z2925,Z2925⟩,(R u69 Z4048 69)⟩,⟨⟨(R Z1044 u5 5),Z5333,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2271,(R Z6284 u77 77),Z2271,Z2271⟩,⟨(R u126 Z3204 126),Z7200,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R u69 Z4524 69)⟩⟩,⟨⟨⟨Z263,Z4788,Z263,Z263⟩,⟨(R (R Z1495 u85 85) u94 94),Z5569,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6720 u70 70),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3519,(R (R Z7572 u85 85) u101 101),Z3519,Z3519⟩⟩,⟨⟨(R u28 Z554 28),Z4903,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u100 Z1860 100),Z5788,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2766 u101 101),(R Z6869 u101 101),(R Z2766 u101 101),(R Z2766 u101 101)⟩,⟨Z3797,Z7849,Z3797,Z3797⟩⟩,⟨⟨(R u96 Z796 96),Z5047,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u46 Z2147 46),(R Z5984 u85 85),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2957 121),(R Z7032 u70 70),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R u69 Z4120 69)⟩,⟨⟨(R u7 Z1137 7),Z5391,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2287,Z6400,Z2287,Z2287⟩,⟨(R u126 Z3293 126),Z7290,(R u126 Z3293 126),(R u126 Z3293 126)⟩,(R u69 Z4584 69)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4810,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 Z1640 96),Z5716,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2631,Z6757,Z2631,Z2631⟩,⟨Z3581,(R Z7639 u85 85),Z3581,Z3581⟩⟩,⟨⟨Z579,Z4951,Z579,Z579⟩,⟨(R Z1895 u5 5),Z5814,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨Z2826,(R Z6894 u70 70),Z2826,Z2826⟩,Z3839⟩,⟨⟨(R u84 Z901 84),Z5268,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2212,(R Z6052 u70 70),Z2212,Z2212⟩,⟨(R u57 Z3022 57),Z7068,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R u69 Z4276 69)⟩,⟨⟨(R u96 (R u84 Z1226 84) 96),Z5454,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6476 u85 85),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3335,(R (R Z7347 u77 77) u101 101),Z3335,Z3335⟩,(R u69 Z4644 69)⟩⟩,⟨⟨⟨Z456,Z4858,Z456,Z456⟩,⟨(R u100 Z1749 100),Z5753,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2666,Z6791,Z2666,Z2666⟩,⟨Z3627,(R Z7683 u85 85),Z3627,Z3627⟩⟩,⟨⟨(R Z621 u5 5),Z5004,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u7 Z1984 7),Z5834,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2875 u87 87) u103 103),(R (R (R Z6926 u70 70) u77 77) u101 101),(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩,(R u69 Z3966 69)⟩,⟨⟨(R u84 Z1003 84),Z5302,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2243,Z6208,Z2243,Z2243⟩,⟨(R u121 Z3060 121),(R Z7114 u85 85),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R u69 Z4348 69)⟩,⟨⟨Z1341,Z5483,Z1341,Z1341⟩,⟨Z2439,Z6588,Z2439,Z2439⟩,⟨Z3388,(R Z7405 u101 101),Z3388,Z3388⟩,(R u69 Z4704 69)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u69 Z4720 69),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z1350 28),Z5489,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6616,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3422,(R Z7455 u101 101),Z3422,Z3422⟩⟩,⟨⟨Z479,Z4863,Z479,Z479⟩,⟨Z1765,Z5760,Z1765,Z1765⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z6806 u85 85),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨Z3647,(R Z7712 u101 101),Z3647,Z3647⟩⟩,⟨⟨Z654,Z5009,Z654,Z654⟩,⟨(R u7 Z1993 7),Z5841,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2885,(R Z6937 u70 70),Z2885,Z2885⟩,(R u69 Z3996 69)⟩,⟨⟨(R u84 Z1015 84),Z5309,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2252,Z6232,Z2252,Z2252⟩,⟨(R Z3119 u92 92),(R Z7139 u101 101),(R Z3119 u92 92),(R Z3119 u92 92)⟩,(R u69 Z4368 69)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4748,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z1410 28),Z5546,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u57 Z2509 57),Z6692,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3473,(R Z7511 u85 85),Z3473,Z3473⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),Z4883,(R (R (R Z541 u67 67) u73 73) u79 79),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨(R u100 Z1849 100),Z5777,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6849,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩,⟨Z3756,Z7815,Z3756,Z3756⟩⟩,⟨⟨(R u7 Z719 7),Z5032,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u57 Z2086 57),Z5866,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2930,(R (R Z7003 u70 70) u101 101),Z2930,Z2930⟩,Z4077⟩,⟨⟨Z1077,Z5373,Z1077,Z1077⟩,⟨(R u100 Z2276 100),Z6308,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7234 u85 85),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R u69 Z4540 69)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4793,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1566,Z5580,Z1566,Z1566⟩,⟨Z2607,(R Z6729 u70 70),Z2607,Z2607⟩,⟨Z3534,Z7604,Z3534,Z3534⟩⟩,⟨⟨(R u28 Z560 28),Z4929,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u100 Z1865 100),Z5793,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u126 Z2803 126),Z6879,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3809⟩,⟨⟨(R u1 Z817 1),Z5201,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2171,Z6012,Z2171,Z2171⟩,⟨(R u121 Z2962 121),Z7049,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R u69 Z4224 69)⟩,⟨⟨(R u7 Z1146 7),Z5399,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z2300 46),(R Z6428 u101 101),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u126 Z3304 126),(R (R Z7301 u77 77) u101 101),(R u126 Z3304 126),(R u126 Z3304 126)⟩,(R u69 Z4604 69)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4818,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5727,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨Z2646,Z6762,Z2646,Z2646⟩,⟨Z3591,(R Z7660 u85 85),Z3591,Z3591⟩⟩,⟨⟨(R Z596 u92 92),Z4960,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1928,Z5820,Z1928,Z1928⟩,⟨Z2839,(R Z6899 u70 70),Z2839,Z2839⟩,Z3861⟩,⟨⟨(R Z938 u20 20),Z5278,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2225,(R (R Z6080 u70 70) u101 101),Z2225,Z2225⟩,⟨(R u57 Z3033 57),Z7078,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R u69 Z4296 69)⟩,⟨⟨(R u121 Z1265 121),Z5465,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6500,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3357,(R (R Z7371 u77 77) u101 101),Z3357,Z3357⟩,(R u69 Z4664 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4734,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1384,Z5493,Z1384,Z1384⟩,⟨Z2461,Z6636,Z2461,Z2461⟩,⟨Z3428,(R Z7474 u101 101),Z3428,Z3428⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4867,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨Z1782,Z5764,Z1782,Z1782⟩,⟨(R u100 Z2695 100),(R Z6812 u101 101),(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3665,(R Z7721 u101 101),Z3665,Z3665⟩⟩,⟨⟨Z663,Z5014,Z663,Z663⟩,⟨Z2030,Z5845,Z2030,Z2030⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6955 u70 70),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R u69 Z4020 69)⟩,⟨⟨(R (R u84 Z1020 84) u92 92),Z5319,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2261,(R (R Z6248 u77 77) u85 85),Z2261,Z2261⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7168,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R u69 Z4396 69)⟩⟩,⟨⟨⟨Z141,Z4773,Z141,Z141⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),Z5552,(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨(R u121 Z2535 121),Z6712,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3498,(R Z7533 u101 101),Z3498,Z3498⟩⟩,⟨⟨Z546,Z4888,Z546,Z546⟩,⟨(R u100 Z1853 100),Z5781,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6856,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩,⟨Z3778,Z7831,Z3778,Z3778⟩⟩,⟨⟨(R u7 Z725 7),Z5036,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u57 Z2100 57),Z5871,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2949 121),(R (R Z7016 u70 70) u101 101),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R u69 Z4092 69)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5378,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2280,Z6336,Z2280,Z2280⟩,⟨Z3254,Z7262,Z3254,Z3254⟩,(R u69 Z4556 69)⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4802,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1577 u32 32),Z5709,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2613,(R Z6742 u101 101),Z2613,Z2613⟩,⟨Z3550,(R Z7619 u101 101),Z3550,Z3550⟩⟩,⟨⟨Z564,Z4942,Z564,Z564⟩,⟨(R u100 Z1869 100),Z5797,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u126 Z2812 126),(R Z6886 u70 70),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3827⟩,⟨⟨Z864,Z5215,Z864,Z864⟩,⟨Z2186,Z6028,Z2186,Z2186⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7056 u77 77) u85 85),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R u69 Z4240 69)⟩,⟨⟨Z1198,Z5411,Z1198,Z1198⟩,⟨(R (R (R Z2345 u77 77) u101 101) u110 110),Z6444,(R (R (R Z2345 u77 77) u101 101) u110 110),(R (R (R Z2345 u77 77) u101 101) u110 110)⟩,⟨Z3318,(R (R Z7326 u77 77) u101 101),Z3318,Z3318⟩,(R u69 Z4620 69)⟩⟩,⟨⟨⟨(R u1 Z392 1),Z4851,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1666 1),Z5731,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2658,(R Z6772 u77 77),Z2658,Z2658⟩,⟨Z3606,(R Z7672 u85 85),Z3606,Z3606⟩⟩,⟨⟨Z602,Z4969,Z602,Z602⟩,⟨Z1937,Z5825,Z1937,Z1937⟩,⟨Z2852,(R Z6909 u70 70),Z2852,Z2852⟩,Z3875⟩,⟨⟨Z943,Z5288,Z943,Z943⟩,⟨Z2233,(R Z6108 u77 77),Z2233,Z2233⟩,⟨(R u121 Z3047 121),Z7084,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R u69 Z4312 69)⟩,⟨⟨(R u28 Z1291 28),Z5469,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2407,Z6516,Z2407,Z2407⟩,⟨Z3375,(R (R Z7384 u77 77) u101 101),Z3375,Z3375⟩,(R u69 Z4680 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4740,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1389 u92 92),Z5504,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2485,Z6652,Z2485,Z2485⟩,⟨Z3445,(R Z7478 u101 101),Z3445,Z3445⟩⟩,⟨⟨Z493,Z4872,Z493,Z493⟩,⟨(R Z1790 u36 36),Z5768,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u84 Z2699 84),Z6817,(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3691,Z7730,Z3691,Z3691⟩⟩,⟨⟨(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110),Z5018,(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110),(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110)⟩,⟨(R Z2053 u36 36),Z5849,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2910,(R (R (R Z6976 u70 70) u85 85) u101 101),Z2910,Z2910⟩,(R u69 Z4036 69)⟩,⟨⟨Z1027,Z5324,Z1027,Z1027⟩,⟨(R Z2267 u36 36),(R (R Z6272 u77 77) u101 101),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u126 Z3195 126),(R (R Z7182 u77 77) u101 101),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R u69 Z4416 69)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4777,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5563,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2560,(R Z6717 u70 70),Z2560,Z2560⟩,⟨Z3505,Z7566,Z3505,Z3505⟩⟩,⟨⟨Z551,Z4897,Z551,Z551⟩,⟨(R u100 Z1857 100),Z5785,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6866,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3786,(R Z7841 u101 101),Z3786,Z3786⟩⟩,⟨⟨(R Z781 u32 32),Z5040,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z5968 u77 77),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u121 Z2954 121),(R (R Z7025 u70 70) u101 101),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R u69 Z4108 69)⟩,⟨⟨(R (R Z1128 u70 70) u94 94),Z5383,(R (R Z1128 u70 70) u94 94),(R (R Z1128 u70 70) u94 94)⟩,⟨Z2284,Z6360,Z2284,Z2284⟩,⟨Z3260,Z7287,Z3260,Z3260⟩,(R u69 Z4572 69)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4806,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u96 Z1586 96),Z5713,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2623,Z6751,Z2623,Z2623⟩,⟨Z3566,Z7628,Z3566,Z3566⟩⟩,⟨⟨Z574,Z4948,Z574,Z574⟩,⟨Z1888,Z5809,Z1888,Z1888⟩,⟨(R u126 Z2818 126),(R Z6890 u70 70),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3833⟩,⟨⟨(R Z885 u20 20),Z5258,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2194,(R (R Z6040 u70 70) u77 77),Z2194,Z2194⟩,⟨(R u57 Z3019 57),(R Z7064 u77 77),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R u69 Z4256 69)⟩,⟨⟨(R (R Z1207 u20 20) u32 32),Z5424,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6464 u85 85),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3325,(R (R Z7339 u77 77) u85 85),Z3325,Z3325⟩,Z4633⟩⟩,⟨⟨⟨Z440,Z4855,Z440,Z440⟩,⟨Z1717,Z5735,Z1717,Z1717⟩,⟨Z2663,Z6786,Z2663,Z2663⟩,⟨Z3611,(R (R Z7676 u85 85) u101 101),Z3611,Z3611⟩⟩,⟨⟨Z611,Z4975,Z611,Z611⟩,⟨(R (R (R Z1974 u70 70) u101 101) u110 110),Z5831,(R (R (R Z1974 u70 70) u101 101) u110 110),(R (R (R Z1974 u70 70) u101 101) u110 110)⟩,⟨(R Z2872 u103 103),(R (R Z6919 u70 70) u77 77),(R Z2872 u103 103),(R Z2872 u103 103)⟩,Z3883⟩,⟨⟨(R u84 Z999 84),Z5296,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2239,(R Z6188 u85 85),Z2239,Z2239⟩,⟨(R u121 Z3057 121),(R Z7101 u101 101),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R u69 Z4336 69)⟩,⟨⟨(R (R Z1336 u92 92) u94 94),Z5479,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2428,Z6576,Z2428,Z2428⟩,⟨Z3384,(R Z7393 u77 77),Z3384,Z3384⟩,Z4693⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4744,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1393,Z5537,Z1393,Z1393⟩,⟨(R Z2503 u110 110),(R Z6672 u101 101),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3469,(R Z7495 u101 101),Z3469,Z3469⟩⟩,⟨⟨Z518,Z4876,Z518,Z518⟩,⟨(R u100 Z1845 100),Z5772,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u100 Z2704 100),(R (R Z6823 u85 85) u101 101),(R u100 Z2704 100),(R u100 Z2704 100)⟩,⟨Z3727,(R Z7783 u101 101),Z3727,Z3727⟩⟩,⟨⟨(R u7 Z710 7),Z5022,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z2070,Z5856,Z2070,Z2070⟩,⟨Z2926,(R (R Z6986 u70 70) u101 101),Z2926,Z2926⟩,(R u69 Z4056 69)⟩,⟨⟨(R Z1046 u5 5),Z5363,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2272,(R Z6288 u77 77),Z2272,Z2272⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7209 u101 101),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,Z4525⟩⟩,⟨⟨⟨Z267,Z4789,Z267,Z267⟩,⟨(R (R (R Z1497 u77 77) u85 85) u94 94),Z5570,(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R (R Z1497 u77 77) u85 85) u94 94)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6724 u70 70),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3521,(R Z7577 u85 85),Z3521,Z3521⟩⟩,⟨⟨Z555,Z4921,Z555,Z555⟩,⟨(R u100 Z1861 100),Z5789,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R Z2769 u85 85) u101 101),(R Z6870 u101 101),(R (R Z2769 u85 85) u101 101),(R (R Z2769 u85 85) u101 101)⟩,⟨Z3801,Z7850,Z3801,Z3801⟩⟩,⟨⟨(R u96 Z800 96),Z5051,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u46 Z2149 46),Z5988,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2958 121),(R Z7034 u70 70),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R u69 Z4192 69)⟩,⟨⟨(R u7 Z1139 7),Z5394,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2288 100),(R Z6404 u85 85),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u126 (R u96 Z3294 96) 126),Z7291,(R u126 (R u96 Z3294 96) 126),(R u126 (R u96 Z3294 96) 126)⟩,(R u69 Z4588 69)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4811,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 Z1641 96),Z5717,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2632,(R Z6758 u101 101),Z2632,Z2632⟩,⟨Z3583,(R Z7641 u85 85),Z3583,Z3583⟩⟩,⟨⟨Z583,Z4955,Z583,Z583⟩,⟨(R Z1897 u5 5),Z5815,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2827,(R (R Z6895 u70 70) u101 101),Z2827,Z2827⟩,Z3841⟩,⟨⟨(R u84 Z903 84),Z5269,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2219,(R (R Z6056 u70 70) u85 85),Z2219,Z2219⟩,⟨(R u57 Z3029 57),(R Z7070 u85 85),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R u69 Z4280 69)⟩,⟨⟨Z1235,Z5456,Z1235,Z1235⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6480 u85 85),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3351,(R (R Z7364 u77 77) u101 101),Z3351,Z3351⟩,(R u69 Z4648 69)⟩⟩,⟨⟨⟨Z459,Z4859,Z459,Z459⟩,⟨(R u100 Z1750 100),Z5754,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2667,(R Z6794 u85 85),Z2667,Z2667⟩,⟨Z3633,(R Z7685 u85 85),Z3633,Z3633⟩⟩,⟨⟨(R Z623 u5 5),Z5005,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u7 Z1986 7),Z5836,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2876 u87 87) u103 103),(R (R Z6928 u70 70) u77 77),(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,(R u69 Z3976 69)⟩,⟨⟨(R u84 Z1006 84),Z5303,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2245,(R Z6212 u101 101),Z2245,Z2245⟩,⟨Z3071,(R Z7116 u85 85),Z3071,Z3071⟩,(R u69 Z4352 69)⟩,⟨⟨(R u28 Z1343 28),Z5484,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6592,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3390,(R Z7417 u101 101),Z3390,Z3390⟩,(R u69 Z4708 69)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u69 Z4724 69),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1358,Z5490,Z1358,Z1358⟩,⟨Z2454,Z6624,Z2454,Z2454⟩,⟨Z3424,Z7457,Z3424,Z3424⟩⟩,⟨⟨Z482,Z4864,Z482,Z482⟩,⟨Z1776,Z5761,Z1776,Z1776⟩,⟨(R (R Z2691 u20 20) u36 36),Z6807,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3649,(R Z7718 u101 101),Z3649,Z3649⟩⟩,⟨⟨Z657,Z5010,Z657,Z657⟩,⟨(R u7 Z1995 7),Z5842,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2888,(R (R Z6940 u70 70) u101 101),Z2888,Z2888⟩,(R u69 Z4008 69)⟩,⟨⟨(R (R u84 Z1017 84) u92 92),Z5311,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2254,(R Z6236 u77 77),Z2254,Z2254⟩,⟨(R Z3120 u92 92),(R Z7158 u101 101),(R Z3120 u92 92),(R Z3120 u92 92)⟩,(R u69 Z4380 69)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4749,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z5548,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨(R u57 Z2512 57),Z6700,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3489,(R Z7516 u101 101),Z3489,Z3489⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),Z4884,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R u100 Z1850 100),Z5778,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u100 Z2709 100),(R Z6850 u101 101),(R u100 Z2709 100),(R u100 Z2709 100)⟩,⟨Z3757,(R Z7822 u101 101),Z3757,Z3757⟩⟩,⟨⟨(R u7 Z720 7),Z5033,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u57 Z2089 57),Z5868,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2939 57),(R Z7005 u70 70),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R u69 Z4080 69)⟩,⟨⟨Z1079,Z5374,Z1079,Z1079⟩,⟨(R u100 Z2277 100),Z6316,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7235 u85 85),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R u69 Z4544 69)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4795,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1568,Z5581,Z1568,Z1568⟩,⟨Z2608,Z6731,Z2608,Z2608⟩,⟨Z3545,(R Z7606 u101 101),Z3545,Z3545⟩⟩,⟨⟨Z561,Z4930,Z561,Z561⟩,⟨(R u100 Z1866 100),Z5794,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u126 Z2806 126),Z6881,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3821⟩,⟨⟨(R u1 Z823 1),Z5203,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2177,Z6016,Z2177,Z2177⟩,⟨(R u121 Z2963 121),Z7051,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R u69 Z4228 69)⟩,⟨⟨(R u7 Z1148 7),Z5400,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z2304 46),Z6432,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u126 (R u96 Z3305 96) 126),(R Z7303 u77 77),(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩,(R u69 Z4608 69)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4819,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z5728,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨Z2649,(R Z6766 u77 77),Z2649,Z2649⟩,⟨Z3593,(R (R Z7661 u85 85) u101 101),Z3593,Z3593⟩⟩,⟨⟨(R Z597 u92 92),Z4962,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1931,Z5821,Z1931,Z1931⟩,⟨Z2840,(R Z6900 u70 70),Z2840,Z2840⟩,Z3862⟩,⟨⟨(R Z940 u20 20),Z5280,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2226,(R Z6084 u70 70),Z2226,Z2226⟩,⟨(R u57 Z3034 57),Z7080,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R u69 Z4300 69)⟩,⟨⟨(R u121 Z1268 121),Z5466,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2401,Z6504,Z2401,Z2401⟩,⟨Z3359,(R Z7375 u77 77),Z3359,Z3359⟩,(R u69 Z4668 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4735,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1386,Z5495,Z1386,Z1386⟩,⟨Z2463,Z6640,Z2463,Z2463⟩,⟨Z3430,(R Z7475 u101 101),Z3430,Z3430⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4868,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨(R Z1787 u36 36),Z5765,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u84 Z2696 84),Z6813,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3670,Z7724,Z3670,Z3670⟩⟩,⟨⟨(R u46 Z667 46),Z5015,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z2033,Z5846,Z2033,Z2033⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6957 u70 70),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R u69 Z4024 69)⟩,⟨⟨(R (R u84 Z1021 84) u92 92),Z5320,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R Z2263 u36 36),(R Z6252 u77 77),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7169,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R u69 Z4404 69)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4774,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1447,Z5559,Z1447,Z1447⟩,⟨(R u121 Z2538 121),(R Z6713 u70 70),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3500,(R Z7552 u101 101),Z3500,Z3500⟩⟩,⟨⟨Z547,Z4894,Z547,Z547⟩,⟨(R u100 Z1854 100),Z5782,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2719,(R Z6857 u101 101),Z2719,Z2719⟩,⟨Z3780,(R Z7837 u101 101),Z3780,Z3780⟩⟩,⟨⟨Z758,Z5037,Z758,Z758⟩,⟨(R u121 Z2112 121),Z5872,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2950 121),(R (R Z7022 u70 70) u101 101),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R u69 Z4096 69)⟩,⟨⟨(R (R (R Z1123 u70 70) u85 85) u94 94),Z5379,(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,⟨Z2281,Z6340,Z2281,Z2281⟩,⟨Z3257,Z7264,Z3257,Z3257⟩,(R u69 Z4560 69)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4803,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1578 u32 32),Z5710,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2619,Z6744,Z2619,Z2619⟩,⟨Z3551,(R Z7620 u101 101),Z3551,Z3551⟩⟩,⟨⟨(R u28 Z565 28),Z4944,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u100 Z1870 100),Z5799,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u126 Z2813 126),(R Z6887 u70 70),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3828⟩,⟨⟨Z873,Z5218,Z873,Z873⟩,⟨(R Z2187 u110 110),(R Z6030 u70 70),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7059 u77 77),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R u69 Z4244 69)⟩,⟨⟨(R (R Z1203 u20 20) u32 32),Z5414,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R (R (R Z2346 u77 77) u101 101) u110 110),Z6448,(R (R (R Z2346 u77 77) u101 101) u110 110),(R (R (R Z2346 u77 77) u101 101) u110 110)⟩,⟨Z3319,(R Z7329 u77 77),Z3319,Z3319⟩,(R u69 Z4624 69)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4852,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1672 1),Z5732,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2660,(R (R Z6773 u77 77) u101 101),Z2660,Z2660⟩,⟨Z3608,(R (R Z7673 u85 85) u101 101),Z3608,Z3608⟩⟩,⟨⟨Z603,Z4970,Z603,Z603⟩,⟨Z1962,Z5826,Z1962,Z1962⟩,⟨Z2853,(R (R Z6911 u70 70) u101 101),Z2853,Z2853⟩,Z3880⟩,⟨⟨(R u84 Z952 84),Z5290,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2236,(R Z6172 u77 77),Z2236,Z2236⟩,⟨(R u121 Z3048 121),Z7086,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R u69 Z4316 69)⟩,⟨⟨(R u28 Z1302 28),Z5471,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2413,Z6524,Z2413,Z2413⟩,⟨Z3376,(R (R Z7385 u77 77) u101 101),Z3376,Z3376⟩,(R u69 Z4684 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4741,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1390 u92 92),Z5505,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2487,(R Z6656 u101 101),Z2487,Z2487⟩,⟨Z3446,Z7481,Z3446,Z3446⟩⟩,⟨⟨Z503,Z4873,Z503,Z503⟩,⟨Z1791,Z5769,Z1791,Z1791⟩,⟨(R u100 Z2700 100),(R Z6818 u85 85),(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3696,(R Z7770 u101 101),Z3696,Z3696⟩⟩,⟨⟨(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),Z5019,(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110)⟩,⟨(R Z2055 u36 36),Z5850,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2911,(R (R Z6978 u70 70) u85 85),Z2911,Z2911⟩,(R u69 Z4040 69)⟩,⟨⟨Z1032,Z5326,Z1032,Z1032⟩,⟨Z2269,(R Z6276 u77 77),Z2269,Z2269⟩,⟨(R u126 Z3197 126),(R Z7185 u77 77),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R u69 Z4420 69)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4782,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5565,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2576,(R Z6718 u70 70),Z2576,Z2576⟩,⟨Z3506,(R Z7569 u85 85),Z3506,Z3506⟩⟩,⟨⟨(R u28 Z552 28),Z4899,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u100 Z1858 100),Z5786,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6867,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3789,Z7844,Z3789,Z3789⟩⟩,⟨⟨(R Z783 u32 32),Z5041,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z2136,Z5972,Z2136,Z2136⟩,⟨(R u121 Z2955 121),(R (R Z7026 u70 70) u101 101),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R u69 Z4112 69)⟩,⟨⟨(R u7 Z1132 7),Z5389,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2285 100),Z6392,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 Z3291 126),Z7288,(R u126 Z3291 126),(R u126 Z3291 126)⟩,(R u69 Z4576 69)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4807,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1592,Z5714,Z1592,Z1592⟩,⟨Z2625,(R Z6752 u85 85),Z2625,Z2625⟩,⟨Z3568,Z7630,Z3568,Z3568⟩⟩,⟨⟨Z576,Z4949,Z576,Z576⟩,⟨(R Z1893 u5 5),Z5810,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2821,(R Z6892 u70 70),Z2821,Z2821⟩,Z3835⟩,⟨⟨(R Z887 u20 20),Z5260,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2198,(R Z6044 u70 70),Z2198,Z2198⟩,⟨(R u57 Z3020 57),(R Z7066 u77 77),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R u69 Z4260 69)⟩,⟨⟨(R u96 (R u84 Z1219 84) 96),Z5426,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6468 u85 85),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3326,(R (R Z7340 u77 77) u85 85),Z3326,Z3326⟩,(R u69 Z4636 69)⟩⟩,⟨⟨⟨Z452,Z4856,Z452,Z452⟩,⟨Z1729,Z5736,Z1729,Z1729⟩,⟨Z2664,(R Z6787 u101 101),Z2664,Z2664⟩,⟨Z3613,(R (R Z7677 u85 85) u101 101),Z3613,Z3613⟩⟩,⟨⟨Z615,Z5002,Z615,Z615⟩,⟨(R (R (R Z1975 u70 70) u101 101) u110 110),Z5832,(R (R (R Z1975 u70 70) u101 101) u110 110),(R (R (R Z1975 u70 70) u101 101) u110 110)⟩,⟨(R Z2873 u87 87),(R (R (R Z6920 u70 70) u77 77) u85 85),(R Z2873 u87 87),(R Z2873 u87 87)⟩,Z3884⟩,⟨⟨(R u84 Z1000 84),Z5299,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2241,Z6192,Z2241,Z2241⟩,⟨(R u121 Z3058 121),Z7105,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R u69 Z4340 69)⟩,⟨⟨(R (R Z1337 u92 92) u94 94),Z5481,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2430,(R Z6580 u101 101),Z2430,Z2430⟩,⟨Z3385,(R Z7394 u77 77),Z3385,Z3385⟩,(R u69 Z4696 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4745,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z1397 28),Z5543,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2504 u110 110),Z6676,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3470,(R (R Z7506 u85 85) u101 101),Z3470,Z3470⟩⟩,⟨⟨Z519,Z4877,Z519,Z519⟩,⟨(R u100 Z1846 100),Z5773,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u84 Z2705 84),(R Z6826 u85 85),(R u84 Z2705 84),(R u84 Z2705 84)⟩,⟨Z3729,(R Z7784 u101 101),Z3729,Z3729⟩⟩,⟨⟨(R u7 Z713 7),Z5029,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z2073 100),Z5859,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2927,(R Z6988 u70 70),Z2927,Z2927⟩,(R u69 Z4060 69)⟩,⟨⟨(R Z1047 u5 5),Z5365,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R u100 Z2273 100),(R Z6292 u77 77),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3211,(R Z7221 u101 101),Z3211,Z3211⟩,(R u69 Z4528 69)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4790,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z5571,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6725 u70 70) u101 101),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3522,(R Z7582 u101 101),Z3522,Z3522⟩⟩,⟨⟨(R u28 Z556 28),Z4922,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u100 Z1862 100),Z5790,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R Z2770 u85 85) u101 101),(R Z6871 u101 101),(R (R Z2770 u85 85) u101 101),(R (R Z2770 u85 85) u101 101)⟩,⟨Z3803,Z7851,Z3803,Z3803⟩⟩,⟨⟨(R u96 Z803 96),Z5053,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2151,Z5996,Z2151,Z2151⟩,⟨(R u121 Z2959 121),(R Z7037 u77 77),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R u69 Z4196 69)⟩,⟨⟨(R u7 Z1141 7),Z5395,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2291,Z6408,Z2291,Z2291⟩,⟨(R u126 Z3301 126),(R Z7293 u77 77),(R u126 Z3301 126),(R u126 Z3301 126)⟩,(R u69 Z4592 69)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4812,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1642 96),Z5718,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2634,Z6759,Z2634,Z2634⟩,⟨Z3585,(R Z7642 u85 85),Z3585,Z3585⟩⟩,⟨⟨Z585,Z4956,Z585,Z585⟩,⟨Z1924,Z5817,Z1924,Z1924⟩,⟨Z2830,(R Z6896 u70 70),Z2830,Z2830⟩,Z3854⟩,⟨⟨(R u84 Z905 84),Z5270,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2220,(R Z6060 u70 70),Z2220,Z2220⟩,⟨(R u57 Z3030 57),Z7073,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R u69 Z4284 69)⟩,⟨⟨(R u57 Z1239 57),Z5457,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6484 u85 85),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3352,(R Z7366 u77 77),Z3352,Z3352⟩,(R u69 Z4652 69)⟩⟩,⟨⟨⟨Z461,Z4860,Z461,Z461⟩,⟨(R u100 Z1752 100),Z5757,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2668,Z6795,Z2668,Z2668⟩,⟨Z3642,(R Z7687 u85 85),Z3642,Z3642⟩⟩,⟨⟨(R Z625 u5 5),Z5006,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u7 Z1987 7),Z5837,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2877 u87 87) u103 103),(R (R Z6929 u70 70) u77 77),(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,(R u69 Z3984 69)⟩,⟨⟨(R u84 Z1008 84),Z5304,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2246,Z6216,Z2246,Z2246⟩,⟨(R u28 Z3091 28),(R Z7117 u85 85),(R u28 Z3091 28),(R u28 Z3091 28)⟩,(R u69 Z4356 69)⟩,⟨⟨(R u28 Z1346 28),Z5485,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2450 u79 79),Z6596,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3412,(R (R Z7428 u85 85) u101 101),Z3412,Z3412⟩,Z4709⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u69 Z4728 69),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1378,Z5491,Z1378,Z1378⟩,⟨(R u46 Z2455 46),Z6628,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3425,Z7466,Z3425,Z3425⟩⟩,⟨⟨Z485,Z4865,Z485,Z485⟩,⟨Z1777,Z5762,Z1777,Z1777⟩,⟨Z2693,Z6809,Z2693,Z2693⟩,⟨Z3651,(R Z7719 u101 101),Z3651,Z3651⟩⟩,⟨⟨(R u46 Z659 46),Z5011,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u7 Z1996 7),Z5843,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2897,(R Z6942 u70 70),Z2897,Z2897⟩,(R u69 Z4012 69)⟩,⟨⟨(R (R u84 Z1018 84) u92 92),Z5316,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z2255,(R Z6240 u77 77),Z2255,Z2255⟩,⟨(R Z3121 u92 92),(R Z7159 u101 101),(R Z3121 u92 92),(R Z3121 u92 92)⟩,(R u69 Z4384 69)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4750,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u32 32),Z5549,(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R u28 (R Z1416 u20 20) 28) u32 32)⟩,⟨(R u57 Z2518 57),Z6704,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3491,Z7518,Z3491,Z3491⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4886,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u100 Z1851 100),Z5779,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u84 Z2710 84),Z6852,(R u84 Z2710 84),(R u84 Z2710 84)⟩,⟨Z3775,Z7828,Z3775,Z3775⟩⟩,⟨⟨(R u7 Z722 7),Z5034,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u57 Z2091 57),Z5869,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2946 57),(R (R Z7010 u70 70) u101 101),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R u69 Z4084 69)⟩,⟨⟨Z1082,Z5375,Z1082,Z1082⟩,⟨Z2278,Z6324,Z2278,Z2278⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7242 u101 101),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R u69 Z4548 69)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4796,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1569,Z5583,Z1569,Z1569⟩,⟨Z2610,Z6735,Z2610,Z2610⟩,⟨Z3546,(R Z7612 u101 101),Z3546,Z3546⟩⟩,⟨⟨(R u28 Z562 28),Z4937,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u100 Z1867 100),Z5795,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u126 Z2807 126),(R Z6884 u70 70),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3823⟩,⟨⟨(R u1 Z825 1),Z5212,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z2183 u110 110),Z6020,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2964 121),Z7052,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R u69 Z4232 69)⟩,⟨⟨(R u7 Z1149 7),Z5401,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2310,Z6436,Z2310,Z2310⟩,⟨(R u126 (R u96 Z3306 96) 126),(R (R Z7314 u77 77) u101 101),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩,(R u69 Z4612 69)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4849,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z5729,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨Z2651,(R (R Z6767 u77 77) u85 85),Z2651,Z2651⟩,⟨Z3594,(R Z7666 u85 85),Z3594,Z3594⟩⟩,⟨⟨(R Z598 u92 92),Z4964,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u46 Z1933 46),Z5822,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2848,(R (R Z6901 u70 70) u77 77),Z2848,Z2848⟩,Z3866⟩,⟨⟨(R Z941 u20 20),Z5283,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2228,(R Z6092 u70 70),Z2228,Z2228⟩,⟨(R u121 Z3045 121),Z7081,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R u69 Z4304 69)⟩,⟨⟨(R u121 Z1274 121),Z5467,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2402,Z6508,Z2402,Z2402⟩,⟨Z3372,(R (R Z7377 u77 77) u101 101),Z3372,Z3372⟩,(R u69 Z4672 69)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4736,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1387,Z5499,Z1387,Z1387⟩,⟨(R u46 Z2465 46),Z6644,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3441,(R Z7476 u101 101),Z3441,Z3441⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4869,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R Z1788 u36 36),Z5766,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2697,Z6814,Z2697,Z2697⟩,⟨Z3689,Z7727,Z3689,Z3689⟩⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),Z5016,(R (R (R Z699 u70 70) u77 77) u94 94),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,⟨Z2044,Z5847,Z2044,Z2044⟩,⟨Z2905,(R (R Z6965 u70 70) u101 101),Z2905,Z2905⟩,(R u69 Z4028 69)⟩,⟨⟨(R (R u84 Z1022 84) u92 92),Z5321,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R Z2264 u36 36),(R Z6260 u77 77),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7170,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R u69 Z4408 69)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4775,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1461,Z5561,Z1461,Z1461⟩,⟨(R u121 Z2544 121),(R Z6714 u70 70),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3501,(R Z7553 u101 101),Z3501,Z3501⟩⟩,⟨⟨Z548,Z4895,Z548,Z548⟩,⟨(R u100 Z1855 100),Z5783,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2735,Z6861,Z2735,Z2735⟩,⟨Z3783,(R Z7838 u101 101),Z3783,Z3783⟩⟩,⟨⟨(R Z779 u32 32),Z5038,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u121 Z2115 121),(R Z5956 u70 70),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2952 121),(R (R Z7023 u70 70) u101 101),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R u69 Z4100 69)⟩,⟨⟨(R (R Z1124 u85 85) u94 94),Z5381,(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R u100 Z2282 100),Z6348,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3258,Z7267,Z3258,Z3258⟩,(R u69 Z4564 69)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4804,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u96 Z1580 96),Z5711,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2620,Z6746,Z2620,Z2620⟩,⟨Z3563,(R Z7621 u101 101),Z3563,Z3563⟩⟩,⟨⟨(R u28 Z566 28),Z4945,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1879,Z5800,Z1879,Z1879⟩,⟨(R u126 Z2815 126),(R Z6888 u70 70),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3829⟩,⟨⟨Z882,Z5219,Z882,Z882⟩,⟨(R Z2188 u110 110),(R Z6032 u70 70),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7062 u77 77) u101 101),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R u69 Z4248 69)⟩,⟨⟨(R (R Z1204 u20 20) u32 32),Z5421,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z6452 u85 85),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3320,(R (R Z7334 u77 77) u85 85),Z3320,Z3320⟩,(R u69 Z4628 69)⟩⟩,⟨⟨⟨(R u1 Z404 1),Z4853,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1680,Z5733,Z1680,Z1680⟩,⟨Z2661,(R Z6776 u77 77),Z2661,Z2661⟩,⟨Z3609,(R (R Z7674 u85 85) u101 101),Z3609,Z3609⟩⟩,⟨⟨Z605,Z4971,Z605,Z605⟩,⟨(R (R Z1971 u101 101) u110 110),Z5828,(R (R Z1971 u101 101) u110 110),(R (R Z1971 u101 101) u110 110)⟩,⟨Z2856,(R Z6912 u70 70),Z2856,Z2856⟩,Z3881⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),Z5291,(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨Z2237,Z6176,Z2237,Z2237⟩,⟨(R u121 Z3055 121),(R Z7089 u101 101),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R u69 Z4328 69)⟩,⟨⟨(R (R Z1313 u30 30) u58 58),Z5473,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2425,Z6528,Z2425,Z2425⟩,⟨Z3378,(R (R Z7386 u77 77) u101 101),Z3378,Z3378⟩,(R u69 Z4688 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4742,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1391 u92 92),Z5532,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2489,(R Z6660 u101 101),Z2489,Z2489⟩,⟨Z3447,Z7484,Z3447,Z3447⟩⟩,⟨⟨Z514,Z4874,Z514,Z514⟩,⟨(R u100 Z1799 100),Z5770,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u84 Z2701 84),(R Z6820 u85 85),(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3716,(R Z7776 u101 101),Z3716,Z3716⟩⟩,⟨⟨(R (R (R Z704 u70 70) u94 94) u110 110),Z5020,(R (R (R Z704 u70 70) u94 94) u110 110),(R (R (R Z704 u70 70) u94 94) u110 110)⟩,⟨(R u100 Z2067 100),Z5851,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2914,(R (R Z6980 u70 70) u85 85),Z2914,Z2914⟩,(R u69 Z4044 69)⟩,⟨⟨Z1038,Z5330,Z1038,Z1038⟩,⟨(R u100 Z2270 100),(R Z6280 u77 77),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 Z3201 126),(R Z7196 u101 101),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R u69 Z4516 69)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4783,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5566,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z6719 u70 70) u85 85),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3517,(R Z7570 u85 85),Z3517,Z3517⟩⟩,⟨⟨Z553,Z4901,Z553,Z553⟩,⟨(R u100 Z1859 100),Z5787,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6868,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3793,Z7846,Z3793,Z3793⟩⟩,⟨⟨(R Z784 u32 32),Z5044,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u46 Z2143 46),Z5980,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z2956 121),(R Z7031 u70 70),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R u69 Z4116 69)⟩,⟨⟨(R u7 Z1135 7),Z5390,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2286 100),Z6396,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u126 Z3292 126),Z7289,(R u126 Z3292 126),(R u126 Z3292 126)⟩,(R u69 Z4580 69)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4809,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1605 u79 79) u87 87),Z5715,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2626,Z6756,Z2626,Z2626⟩,⟨Z3570,(R (R Z7637 u85 85) u101 101),Z3570,Z3570⟩⟩,⟨⟨Z577,Z4950,Z577,Z577⟩,⟨(R Z1894 u5 5),Z5811,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2825,(R Z6893 u70 70),Z2825,Z2825⟩,Z3837⟩,⟨⟨(R Z888 u20 20),Z5261,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2207,(R Z6048 u70 70),Z2207,Z2207⟩,⟨(R u57 Z3021 57),(R Z7067 u77 77),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R u69 Z4272 69)⟩,⟨⟨(R u96 Z1223 96),Z5428,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z6472 u85 85) u101 101),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3328,(R (R Z7342 u77 77) u85 85),Z3328,Z3328⟩,(R u69 Z4640 69)⟩⟩,⟨⟨⟨Z453,Z4857,Z453,Z453⟩,⟨(R Z1735 u36 36),Z5737,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2665,Z6789,Z2665,Z2665⟩,⟨Z3620,(R Z7682 u85 85),Z3620,Z3620⟩⟩,⟨⟨(R Z620 u5 5),Z5003,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u7 Z1981 7),Z5833,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2874 u87 87) u103 103),(R (R Z6923 u70 70) u77 77),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,Z3886⟩,⟨⟨(R u84 Z1002 84),Z5300,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2242,Z6200,Z2242,Z2242⟩,⟨(R u121 Z3059 121),(R (R Z7112 u85 85) u101 101),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R u69 Z4344 69)⟩,⟨⟨(R (R Z1340 u92 92) u94 94),Z5482,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2433,Z6584,Z2433,Z2433⟩,⟨Z3386,(R Z7395 u77 77),Z3386,Z3386⟩,(R u69 Z4700 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4746,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z1398 28),Z5544,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2506 u110 110),Z6680,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3471,(R Z7508 u85 85),Z3471,Z3471⟩⟩,⟨⟨Z529,Z4879,Z529,Z529⟩,⟨(R u100 Z1847 100),Z5775,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2706 100),(R Z6828 u85 85),(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3753,(R Z7785 u101 101),Z3753,Z3753⟩⟩,⟨⟨(R u7 Z714 7),Z5030,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5863,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2928,(R Z6990 u70 70),Z2928,Z2928⟩,(R u69 Z4064 69)⟩,⟨⟨(R Z1049 u5 5),Z5366,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z2274,Z6300,Z2274,Z2274⟩,⟨Z3231,(R Z7229 u85 85),Z3231,Z3231⟩,(R u69 Z4532 69)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4791,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1553,Z5577,Z1553,Z1553⟩,⟨Z2602,(R Z6727 u70 70),Z2602,Z2602⟩,⟨Z3524,(R Z7599 u101 101),Z3524,Z3524⟩⟩,⟨⟨Z557,Z4926,Z557,Z557⟩,⟨(R u100 Z1863 100),Z5791,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R Z2771 u85 85) u101 101),(R Z6872 u101 101),(R (R Z2771 u85 85) u101 101),(R (R Z2771 u85 85) u101 101)⟩,⟨Z3805,Z7852,Z3805,Z3805⟩⟩,⟨⟨(R (R Z806 u72 72) u79 79),Z5055,(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨(R u46 Z2154 46),Z6004,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2960 121),(R Z7041 u85 85),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R u69 Z4200 69)⟩,⟨⟨(R u7 Z1143 7),Z5396,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2295,Z6416,Z2295,Z2295⟩,⟨(R u126 Z3302 126),(R (R Z7295 u77 77) u85 85),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R u69 Z4596 69)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4816,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1652 96),Z5725,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2635,Z6760,Z2635,Z2635⟩,⟨Z3586,(R (R Z7654 u85 85) u101 101),Z3586,Z3586⟩⟩,⟨⟨(R Z593 u92 92),Z4958,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1925,Z5818,Z1925,Z1925⟩,⟨Z2831,(R Z6897 u70 70),Z2831,Z2831⟩,Z3858⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z5275,(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨Z2222,(R Z6068 u70 70),Z2222,Z2222⟩,⟨(R u57 Z3031 57),(R Z7076 u101 101),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R u69 Z4288 69)⟩,⟨⟨(R u57 Z1242 57),Z5458,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6488 u85 85),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3353,(R Z7367 u77 77),Z3353,Z3353⟩,(R u69 Z4656 69)⟩⟩,⟨⟨⟨Z462,Z4861,Z462,Z462⟩,⟨Z1755,Z5758,Z1755,Z1755⟩,⟨Z2671,(R Z6800 u101 101),Z2671,Z2671⟩,⟨Z3644,(R Z7699 u101 101),Z3644,Z3644⟩⟩,⟨⟨Z652,Z5007,Z652,Z652⟩,⟨(R u7 Z1990 7),Z5839,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2878,(R Z6932 u70 70),Z2878,Z2878⟩,(R u69 Z3988 69)⟩,⟨⟨(R u84 Z1009 84),Z5307,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2248,Z6220,Z2248,Z2248⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7122 u101 101),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R u69 Z4360 69)⟩,⟨⟨(R u28 Z1347 28),Z5487,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6600,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3413,(R Z7433 u85 85),Z3413,Z3413⟩,(R u69 Z4712 69)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26829 ok26829)
