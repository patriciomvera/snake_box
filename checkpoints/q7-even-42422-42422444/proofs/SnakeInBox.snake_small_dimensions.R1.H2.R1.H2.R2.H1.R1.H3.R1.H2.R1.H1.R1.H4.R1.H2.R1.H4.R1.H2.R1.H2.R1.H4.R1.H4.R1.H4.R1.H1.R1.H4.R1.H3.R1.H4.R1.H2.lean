import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s22002 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94565516967980) (lf 90117) (lf 90117)) (node (lf 12416589991) (lf 909835981346619424) (lf 12416589991) (lf 12416589991)) (lf 58829040083011) (lf 8121147447)) (node (node (lf 95118293082253) (lf 119854821408858) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 62128917192781) (lf 3277083)) (node (node (lf 99516339626131) (lf 747680004065902600) (lf 99516339626131) (lf 99516339626131)) (lf 1515577) (lf 15772475619) (lf 3162443)) (node (node (lf 4228112411) (lf 675616912067182604) (lf 4228112411) (lf 4228112411)) (lf 1581121) (lf 131407411962059) (lf 3539321))) (node (node (node (lf 1335435) (lf 864791189785149494) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 8560118003799113007142) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 8634058124478226456714) (lf 16577847519)) (node (node (lf 1187979) (lf 134703328296968) (lf 1187979) (lf 1187979)) (lf 3691421747) (lf 186922681532436) (lf 3260711)) (node (node (lf 1237141) (lf 114354578259976) (lf 1237141) (lf 1237141)) (lf 1531963) (lf 1892455) (lf 3490133)) (node (node (lf 10625756967207516225552) (lf 1071933684510359564) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 5033730115) (lf 62129856929895) (lf 98964099989515))) (node (node (node (lf 10000375941) (lf 102262635233338) (lf 10000375941) (lf 10000375941)) (lf 103915728511147) (lf 130305886871693) (lf 3195139)) (node (node (lf 3288473613) (lf 134704133701664) (lf 3288473613) (lf 3288473613)) (lf 31339638464533) (lf 122610245066955) (lf 3260721)) (node (node (lf 120407194820755) (lf 855785088431357960) (lf 120407194820755) (lf 120407194820755)) (lf 12953559227) (lf 131407143526599) (lf 3375461)) (node (node (lf 29140078338053) (lf 936831191234117654) (lf 29140078338053) (lf 29140078338053)) (lf 11953868503918561476612) (lf 7584211049) (lf 125351037239307))) (node (node (node (lf 145136138895364) (lf 8053850196) (lf 145136138895364) (lf 145136138895364)) (lf 4228243499) (lf 6375989323) (lf 3162383)) (node (node (lf 82814444134824463330082835) (lf 1103503966845255736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 65425170161703) (lf 12913148743045081579550) (lf 3506491)) (node (node (lf 121506572230805) (lf 5534689831825006821388) (lf 121506572230805) (lf 121506572230805)) (lf 11732417495893935505438) (lf 66528037642343) (lf 3244399)) (node (node (lf 10846928735012479320070) (lf 909811792090497050) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 15503843527) (lf 2023669) (lf 128650914381835)))) (node (node (node (node (lf 155659) (lf 819754094670823476) (lf 155659) (lf 155659)) (node (lf 15637815461) (lf 1071967769371164704) (lf 15637815461) (lf 15637815461)) (lf 99740291233317385855918090) (lf 2023655)) (node (node (lf 7526974222789667537028) (lf 126451891093600) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 11216124826914795126800) (lf 14027448525) (lf 3440925)) (node (node (lf 99516339626117) (lf 909809593067159560) (lf 99516339626117) (lf 99516339626117)) (lf 66524816023605) (lf 57731139018789) (lf 3342667)) (node (node (lf 6375858207) (lf 7305586270103599759372) (lf 6375858207) (lf 6375858207)) (lf 4362592289) (lf 1071986469458690250) (lf 3383707))) (node (node (node (lf 1597603) (lf 918834387595395126) (lf 1597603) (lf 1597603)) (node (lf 8633859947400709554314) (lf 8560199070791429079082) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 44535388921925) (lf 16510730462)) (node (node (lf 1695889) (lf 134705073340424) (lf 1695889) (lf 1695889)) (lf 12282405043) (lf 52232641372183) (lf 3195179)) (node (node (lf 32437673631771) (lf 828753594659684360) (lf 32437673631771) (lf 32437673631771)) (lf 1414164371814629402) (lf 57731273252903) (lf 3490135)) (node (node (lf 2885984291) (lf 7674638245168773726220) (lf 2885984291) (lf 2885984291)) (lf 13356277955) (lf 13503521126143666995278) (lf 105562445316160))) (node (node (node (lf 13221666949) (lf 105561170116672) (lf 13221666949) (lf 13221666949)) (lf 97318390243469) (lf 8707854109071898132676) (lf 3514795)) (node (node (lf 5435957257) (lf 1103483074781839396) (lf 5435957257) (lf 5435957257)) (lf 99517816152213) (lf 999920078253867210) (lf 3424565)) (node (node (lf 8043492070650799079562) (lf 1044936275599491080) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 12953559213) (lf 135805726941351) (lf 3506533)) (node (node (lf 10773348923200854310916) (lf 7453232285785140805654) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 15369609413) (lf 7584210993) (lf 9060614240))) (node (node (node (lf 352267) (lf 126451354222676) (lf 352267) (lf 352267)) (lf 7449600047) (lf 7449862223) (lf 3293455)) (node (node (lf 14161191059) (lf 1103503967650562116) (lf 14161191059) (lf 14161191059)) (lf 105015642841255) (lf 6510338129) (lf 3277119)) (node (node (lf 846763051944411276) (lf 6124985642184786214924) (lf 846763051944411276) (lf 846763051944411276)) (lf 12953575611) (lf 15638257893) (lf 3342703)) (node (node (lf 88859811120685952352403462) (lf 7674674281662374150170) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1630405) (lf 2023651) (lf 819740902141902876)))) (node (node (node (node (lf 548883) (lf 864790090944610356) (lf 548883) (lf 548883)) (node (lf 127555698213028) (lf 6789167522324991524902) (lf 127555698213028) (lf 127555698213028)) (lf 129206509478091) (lf 1693419988264484920)) (node (node (lf 385041) (lf 1053967665184194660) (lf 385041) (lf 385041)) (lf 106114751783085) (lf 6107603027) (lf 3244321)) (node (node (lf 10256632915856606773254) (lf 84664543035400) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12416639157) (lf 125909316706469) (lf 3178833)) (node (node (lf 12819095703) (lf 8781325796003048243212) (lf 12819095703) (lf 12819095703)) (lf 106115691389105) (lf 15906726117) (lf 918828891312324652))) (node (node (node (lf 1409359877) (lf 981884782378696758) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 8560181064089500958776) (lf 26941055131685) (lf 26941055131685)) (lf 1495239061920104460) (lf 991345)) (node (node (lf 1695879) (lf 1103503964563554326) (lf 1695879) (lf 1695879)) (lf 12550856883) (lf 1794139) (lf 3440941)) (node (node (lf 85232590831888008332066826) (lf 936839987327189000) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 105015911276699) (lf 65427854647335) (lf 3490139)) (node (node (lf 15235063971) (lf 8560117989505461846028) (lf 15235063971) (lf 15235063971)) (lf 13624729795) (lf 13503521126143398363182) (lf 112157702848523))) (node (node (node (lf 319495) (lf 105561170247744) (lf 319495) (lf 319495)) (lf 8707709974640019669132) (lf 8707854107422429315212) (lf 3260681)) (node (node (lf 11879456909) (lf 1103503965503078436) (lf 11879456909) (lf 11879456909)) (lf 9002857885867424645268) (lf 14832853197) (lf 3359031)) (node (node (lf 1286173) (lf 936857579513495560) (lf 1286173) (lf 1286173)) (lf 1564735) (lf 9076870068535266394278) (lf 3228009)) (node (node (lf 12148121765) (lf 7453376400973216923670) (lf 12148121765) (lf 12148121765)) (lf 1630279) (lf 7583965233) (lf 9060679776))) (node (node (node (lf 1400971) (lf 119854821228630) (lf 1400971) (lf 1400971)) (lf 12819243183) (lf 16040730831) (lf 3162391)) (node (node (lf 12013756563) (lf 1103503968455868496) (lf 12013756563) (lf 12013756563)) (lf 135802505322663) (lf 6913040483) (lf 3178821)) (node (node (lf 8117414155484147122316) (lf 7010429357724455305228) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12953575599) (lf 1925227) (lf 3424627)) (node (node (lf 15503581351) (lf 828755793682972704) (lf 15503581351) (lf 15503581351)) (lf 1908935) (lf 1859763) (lf 85769960947740)))) (node (node (node (node (lf 1335429) (lf 98964100350004) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 7305739406784581795878) (lf 58827831877675) (lf 58827831877675)) (lf 129207314800843) (lf 1941725)) (node (node (lf 385055) (lf 16441933832) (lf 385055) (lf 385055)) (lf 106114751766673) (lf 119860928987282) (lf 3309861)) (node (node (lf 10671546515) (lf 91262015504392) (lf 10671546515) (lf 10671546515)) (lf 12953526453) (lf 9003074085041039229092) (lf 3375445)) (node (node (lf 53330676293663) (lf 891789696731185164) (lf 53330676293663) (lf 53330676293663)) (lf 106115624272048) (lf 15906676909) (lf 918833289358835764))) (node (node (node (lf 2483134469) (lf 1035927977907241014) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510458380) (lf 8560226100085774745656) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 121510062301387) (lf 925761)) (node (node (lf 7600842271574581133446) (lf 134702522892320) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 12550824083) (lf 1558297154224275482) (lf 3408175)) (node (node (lf 102814874558611) (lf 891806189405683720) (lf 102814874558611) (lf 102814874558611)) (lf 855787295844221082) (lf 131407277777095) (lf 3277151)) (node (node (lf 12013887651) (lf 7453178242589612261398) (lf 12013887651) (lf 12013887651)) (lf 15235375299) (lf 16040943791) (lf 8053751819))) (node (node (node (lf 1630343) (lf 112158240014412) (lf 1630343) (lf 1630343)) (lf 3288719399) (lf 5436465223) (lf 3195149)) (node (node (lf 1204243) (lf 1103503965637296166) (lf 1204243) (lf 1204243)) (lf 31339772698647) (lf 1826911) (lf 3359035)) (node (node (lf 18143888187405) (lf 1071967769371164680) (lf 18143888187405) (lf 18143888187405)) (lf 34638576148527) (lf 9076870067985174806694) (lf 3457387)) (node (node (lf 15369281669) (lf 8781559988681230073878) (lf 15369281669) (lf 15369281669)) (lf 12027736550504854511622) (lf 811091) (lf 125352379449355))) (node (node (node (lf 80999653353768227677749252) (lf 126451891093590) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 16040452267) (lf 14966972615) (lf 3326231)) (node (node (lf 46732801187861) (lf 675616911396012040) (lf 46732801187861) (lf 46732801187861)) (lf 9076653869361651925158) (lf 15504023779) (lf 3227975)) (node (node (lf 2214846487) (lf 7674512144379207122956) (lf 2214846487) (lf 2214846487)) (lf 12819325087) (lf 1630363545429098538) (lf 3252619)) (node (node (lf 8486322024707295297670) (lf 1044936275599491104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1908945) (lf 2007221) (lf 918828889500385324))))) (node (node (node (node (node (lf 155653) (lf 94566053838892) (lf 155653) (lf 155653)) (node (lf 15637815463) (lf 936857579513495584) (lf 15637815463) (lf 15637815463)) (lf 58829979623499) (lf 7986798679)) (node (node (lf 112710479126669) (lf 125351842578528) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446959) (lf 12396644407632502292496) (lf 3293467)) (node (node (lf 10537312389) (lf 828744798566531080) (lf 10537312389) (lf 10537312389)) (lf 35737953558581) (lf 15504007363) (lf 3195211)) (node (node (lf 6375596059) (lf 6124994649384040972300) (lf 6375596059) (lf 6375596059)) (lf 35738356228145) (lf 131407411962027) (lf 3187075))) (node (node (node (lf 1597579) (lf 864791190456238134) (lf 1597579) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 8781478932684030279718) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 8634058123378647646346) (lf 16577847487)) (node (node (lf 1187975) (lf 134703462531080) (lf 1187975) (lf 1187975)) (lf 3959857203) (lf 52232641470535) (lf 3309863)) (node (node (lf 1515671) (lf 127550328406024) (lf 1515671) (lf 1515671)) (lf 34638576115755) (lf 57731273482311) (lf 3539285)) (node (node (lf 10625756967207516209168) (lf 6272640659568023879692) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 5570601027) (lf 62129856929871) (lf 98965375615028))) (node (node (node (lf 11074117765) (lf 102262635364410) (lf 11074117765) (lf 11074117765)) (lf 97318390292621) (lf 130306155323589) (lf 3252619)) (node (node (lf 5435957261) (lf 134705073340448) (lf 5435957261) (lf 5435957261)) (lf 1387139475112869924) (lf 122610245066907) (lf 3309873)) (node (node (lf 120409073901723) (lf 891813885987192840) (lf 120409073901723) (lf 120409073901723)) (lf 12685107373) (lf 131407143526567) (lf 3391845)) (node (node (lf 55528894341157) (lf 1071939182068498454) (lf 55528894341157) (lf 55528894341157)) (lf 11953940561512599404548) (lf 62129856913489) (lf 125353654517856))) (node (node (node (lf 145136608681990) (lf 1035953265466703956) (lf 145136608681990) (lf 145136608681990)) (lf 7449468971) (lf 7449731147) (lf 3211535)) (node (node (lf 10134659219) (lf 1103509464403476536) (lf 10134659219) (lf 10134659219)) (lf 93696104730989123407855654) (lf 14967070927) (lf 3522875)) (node (node (lf 103914386186381) (lf 5682263784414951669772) (lf 103914386186381) (lf 103914386186381)) (lf 11732417495893667069982) (lf 66528037642341) (lf 3260783)) (node (node (lf 10847144907794593103878) (lf 936833390257373210) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 127007486173379) (lf 2007267) (lf 9060679792)))) (node (node (node (node (lf 286731) (lf 819754095744565300) (lf 286731) (lf 286731)) (node (lf 15637880997) (lf 1044949469739221024) (lf 15637880997) (lf 15637880997)) (lf 99740291233317385788735498) (lf 2023607)) (node (node (lf 7527046280383705464964) (lf 128650377511008) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 91882494649641645491191824) (lf 14027432081) (lf 3490077)) (node (node (lf 810733704834072708) (lf 936831191234035720) (lf 810733704834072708) (lf 810733704834072708)) (lf 1405158271937331252) (lf 1603338648727339076) (lf 3375437)) (node (node (lf 10671579287) (lf 7453160222693544607756) (lf 10671579287) (lf 10671579287)) (lf 35737953509409) (lf 1071986469458690218) (lf 85771235885084))) (node (node (node (lf 7158066364012550996100) (lf 100063611879478) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695816810634) (lf 7674701319752812838968) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 44535388921869) (lf 16510730430)) (node (node (lf 1302667) (lf 134706147213320) (lf 1302667) (lf 1302667)) (lf 12550840499) (lf 65426780905495) (lf 3260715)) (node (node (lf 32437539397651) (lf 882796790993436680) (lf 32437539397651) (lf 32437539397651)) (lf 1414162721943142426) (lf 56631493189671) (lf 3359067)) (node (node (lf 2886000675) (lf 7231952416195958210572) (lf 2886000675) (lf 2886000675)) (lf 13624713411) (lf 13503521126143666995246) (lf 105561169854475))) (node (node (node (lf 13221798021) (lf 8486529200181396406336) (lf 13221798021) (lf 13221798021)) (lf 130303739076749) (lf 8117504253868195217548) (lf 3178761)) (node (node (lf 3288604689) (lf 1103489671851704356) (lf 3288604689) (lf 3288604689)) (lf 9002857885867424759972) (lf 999920078253867162) (lf 3473717)) (node (node (lf 8043618172539944263818) (lf 1071957873766367240) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 12953559197) (lf 131407143297191) (lf 3539301)) (node (node (lf 12148056227) (lf 8560117995003019984918) (lf 12148056227) (lf 12148056227)) (lf 13758931077) (lf 62129856716849) (lf 7516979211))) (node (node (node (lf 614411) (lf 126451891093588) (lf 614411) (lf 614411)) (lf 91277957943850287122169894) (lf 14027448523) (lf 3326223)) (node (node (lf 10403111059) (lf 1103496271203270726) (lf 10403111059) (lf 10403111059)) (lf 105015642841239) (lf 53332689952801) (lf 3309887)) (node (node (lf 990878240020267148) (lf 6272559594774731063308) (lf 990878240020267148) (lf 990878240020267148)) (lf 106115691372719) (lf 15638257893) (lf 3482023)) (node (node (lf 12282290339) (lf 828753594659684384) (lf 12282290339) (lf 12282290339)) (lf 15637995717) (lf 2023635) (lf 85769960734748)))) (node (node (node (node (lf 548899) (lf 864790092018352180) (lf 548899) (lf 548899)) (node (lf 127555698294950) (lf 6789194543922755797030) (lf 127555698294950) (lf 127555698294950)) (lf 129207314784459) (lf 2007277)) (node (node (lf 647185) (lf 125352379547748) (lf 647185) (lf 647185)) (lf 12953460911) (lf 6107619411) (lf 3277089)) (node (node (lf 10256777031044682629126) (lf 891797393312530440) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12953526455) (lf 128108474179749) (lf 3211601)) (node (node (lf 14966579351) (lf 693631310576697356) (lf 14966579351) (lf 14966579351)) (lf 869299194305118384) (lf 15906726093) (lf 94564442800139))) (node (node (node (lf 2483101701) (lf 100063075106870) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 8781541992974418231352) (lf 26941055131661) (lf 26941055131661)) (lf 1495237412451287052) (lf 991329)) (node (node (lf 1433759) (lf 1103483074110750746) (lf 1433759) (lf 1433759)) (lf 12282388643) (lf 52232909840411) (lf 3457325)) (node (node (lf 85232590957989897410068490) (lf 1044926379994693640) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 105015911211163) (lf 108203214782563847118798886) (lf 3539291)) (node (node (lf 11476983971) (lf 6789149498030877360148) (lf 11476983971) (lf 11476983971)) (lf 14161600707) (lf 13503516619794991923246) (lf 112158239719435))) (node (node (node (lf 581639) (lf 112158239801420) (lf 581639) (lf 581639)) (lf 8707709976289488437388) (lf 8707854109071898083468) (lf 3293449)) (node (node (lf 14026940557) (lf 1103512761596231716) (lf 14026940557) (lf 14026940557)) (lf 1499191) (lf 14832853149) (lf 3408183)) (node (node (lf 18143888236565) (lf 1071965570347876360) (lf 18143888236565) (lf 18143888236565)) (lf 35738356244527) (lf 8781695141208057757862) (lf 3309929)) (node (node (lf 15369347237) (lf 7674737329858134196246) (lf 15369347237) (lf 15369347237)) (lf 56630687883331) (lf 974947) (lf 8053850123))) (node (node (node (lf 1663115) (lf 7516979286) (lf 1663115) (lf 1663115)) (lf 16040468655) (lf 13893198023) (lf 3227927)) (node (node (lf 14161240211) (lf 1103512764549021776) (lf 14161240211) (lf 14161240211)) (lf 135802505322647) (lf 7181475939) (lf 3195205)) (node (node (lf 990895282651824268) (lf 7231790286609372577804) (lf 990895282651824268) (lf 990895282651824268)) (lf 12953575583) (lf 61030076604459) (lf 3473779)) (node (node (lf 15503646887) (lf 936842186350477344) (lf 15503646887) (lf 15503646887)) (lf 1712325) (lf 1728691) (lf 810742498443296812)))) (node (node (node (node (lf 1204359) (lf 98964100481076) (lf 1204359) (lf 1204359)) (node (lf 32438747488291) (lf 7453313359374526644262) (lf 32438747488291) (lf 32438747488291)) (lf 129207314768067) (lf 1941693)) (node (node (lf 647199) (lf 134701180551176) (lf 647199) (lf 647199)) (lf 12953460881) (lf 186922681647172) (lf 3162407)) (node (node (lf 12282159251) (lf 101158828113928) (lf 12282159251) (lf 12282159251)) (lf 12953526453) (lf 9003056068993060733092) (lf 3391829)) (node (node (lf 53328528777233) (lf 909804095509102604) (lf 53328528777233) (lf 53328528777233)) (lf 106115490054320) (lf 15906480301) (lf 98962489376779))) (node (node (node (lf 4630618117) (lf 100063612108854) (lf 4630618117) (lf 4630618117)) (node (lf 1351104630041640972) (lf 8560289150480558047288) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 114912724082829) (lf 794689)) (node (node (lf 1187857) (lf 134703328296992) (lf 1187857) (lf 1187857)) (lf 6863008549520194945170) (lf 1558295504352788506) (lf 3178801)) (node (node (lf 120407060603027) (lf 936842186350477320) (lf 120407060603027) (lf 120407060603027)) (lf 855787295844155546) (lf 131407277777063) (lf 3318163)) (node (node (lf 15235113123) (lf 8781343815899115896854) (lf 15235113123) (lf 15235113123)) (lf 8338874188302428700867) (lf 16040911055) (lf 9329115220))) (node (node (node (lf 1188959098322862084) (lf 8053768276) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 4228259887) (lf 6376005711) (lf 3244301)) (node (node (lf 1543675923) (lf 1103483075184492586) (lf 1543675923) (lf 1543675923)) (lf 34638307680295) (lf 53332690034775) (lf 3391803)) (node (node (lf 1279038238836817932) (lf 1044949469739221000) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 96111964126363120197550110) (lf 1908841) (lf 3506539)) (node (node (lf 8412526040113556504708) (lf 8560226081394077073430) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 98531217821735768159698950) (lf 811059) (lf 125353654681700))) (node (node (node (lf 81000833945388945089052676) (lf 8053981270) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 12819226791) (lf 16040714439) (lf 3162395)) (node (node (lf 10182836931262867980292) (lf 936825693675814920) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 9076653869361651925142) (lf 15772459235) (lf 3260743)) (node (node (lf 4228128799) (lf 8191020978444014092300) (lf 4228128799) (lf 4228128799)) (lf 12819292335) (lf 1630363545428901930) (lf 3375481)) (node (node (lf 11879637157) (lf 1071957873766367264) (lf 11879637157) (lf 11879637157)) (lf 127557309087940) (lf 2023543) (lf 94565516869676))))) (node (node (node (node (node (lf 286725) (lf 94566053969964) (lf 286725) (lf 286725)) (node (lf 15637880999) (lf 936859778536783904) (lf 15637880999) (lf 15637880999)) (lf 99739700883462732043010058) (lf 7986798647)) (node (node (lf 112711552966797) (lf 125352379449440) (lf 112711552966797) (lf 112711552966797)) (lf 62125695672337) (lf 12396716465226540220432) (lf 3326235)) (node (node (lf 12147990677) (lf 882787994900283400) (lf 12147990677) (lf 12147990677)) (lf 66524279136309) (lf 15772442819) (lf 3244363)) (node (node (lf 4228112407) (lf 6272568601973985820684) (lf 4228112407) (lf 4228112407)) (lf 35738356228129) (lf 131407411765419) (lf 3219847))) (node (node (node (lf 1335443) (lf 864791191529979958) (lf 1335443) (lf 1335443)) (node (lf 102816082665643) (lf 8560289140584953397286) (lf 102816082665643) (lf 102816082665643)) (lf 8634058124478159274122) (lf 16577716415)) (node (node (lf 1302673) (lf 134703730999304) (lf 1302673) (lf 1302673)) (lf 3959873587) (lf 47834326425623) (lf 3326247)) (node (node (lf 12349259924) (lf 130849265942536) (lf 12349259924) (lf 12349259924)) (lf 34638576050203) (lf 61029942616135) (lf 3359063)) (node (node (lf 1335331) (lf 6789149493632830849036) (lf 1335331) (lf 1335331)) (lf 6644342851) (lf 62129856897071) (lf 1035927978913873974))) (node (node (node (lf 13221601413) (lf 105561170034752) (lf 13221601413) (lf 13221601413)) (lf 103915460059301) (lf 114912724033677) (lf 3318163)) (node (node (lf 2214731785) (lf 134706147213344) (lf 2214731785) (lf 2214731785)) (lf 1387139475112869908) (lf 122610245001371) (lf 3375413)) (node (node (lf 120409073868947) (lf 909828284765110280) (lf 120409073868947) (lf 120409073868947)) (lf 12685107357) (lf 127008828350631) (lf 3424613)) (node (node (lf 55528894275589) (lf 7453223278585886048278) (lf 55528894275589) (lf 55528894275589)) (lf 13758931139) (lf 62129856913457) (lf 126450683084811))) (node (node (node (lf 106507) (lf 125351842578516) (lf 106507) (lf 106507)) (lf 4228243495) (lf 6375989319) (lf 3244303)) (node (node (lf 10403094675) (lf 1103512762938409016) (lf 10403094675) (lf 10403094675)) (lf 105015777091751) (lf 14967070879) (lf 3162431)) (node (node (lf 103914386137229) (lf 666609712812425228) (lf 103914386137229) (lf 103914386137229)) (lf 11732412989545260630046) (lf 1621357445551800420) (lf 3285391)) (node (node (lf 10847144912192639614982) (lf 1071941381091754010) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1035941177349128326) (lf 2007251) (lf 8053981195)))) (node (node (node (node (lf 548875) (lf 819754096281436212) (lf 548875) (lf 548875)) (node (lf 15637881009) (lf 1071971067906097184) (lf 15637881009) (lf 15637881009)) (lf 113813212455107) (lf 16577781943)) (node (node (lf 7527046286980976582794) (lf 128650914381920) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 11216124835161333678096) (lf 114912791199888) (lf 3522845)) (node (node (lf 1237015) (lf 1044917583901540360) (lf 1237015) (lf 1237015)) (lf 1405189058732695606) (lf 1603338648727339044) (lf 3457357)) (node (node (lf 12819095707) (lf 7674521151578461880332) (lf 12819095707) (lf 12819095707)) (lf 106115691421881) (lf 1062978719843958954) (lf 85769960259595))) (node (node (node (lf 1089541) (lf 1035927976699150390) (lf 1089541) (lf 1089541)) (node (lf 8633913991695749628042) (lf 7453367412465659838520) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 42336231399437) (lf 16510599358)) (node (node (lf 1433739) (lf 1103463281961631756) (lf 1433739) (lf 1433739)) (lf 12148170915) (lf 12618104422856248672326) (lf 3309867)) (node (node (lf 50031738724379) (lf 891803990382395400) (lf 50031738724379) (lf 50031738724379)) (lf 105016045559979) (lf 65428391780423) (lf 3391835)) (node (node (lf 11208532131) (lf 7453313345080875483148) (lf 11208532131) (lf 11208532131)) (lf 14161584323) (lf 110620845065368920025317422) (lf 105562445381696))) (node (node (node (lf 73735) (lf 1026926275673751616) (lf 73735) (lf 73735)) (lf 8707709976289488486564) (lf 8707800064226900869260) (lf 3211529)) (node (node (lf 5436088337) (lf 1103490771363348516) (lf 5436088337) (lf 5436088337)) (lf 9002857885867424759956) (lf 990912328639266970) (lf 3506485)) (node (node (lf 8043618171440365453450) (lf 1071964470836232200) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 12685058205) (lf 135805189808295) (lf 3408231)) (node (node (lf 15369281699) (lf 7453367393773962166294) (lf 15369281699) (lf 15369281699)) (lf 15369543813) (lf 7584161873) (lf 9329049696))) (node (node (node (lf 1155211) (lf 128650914381908) (lf 1155211) (lf 1155211)) (lf 11879702699) (lf 14027448519) (lf 3522835)) (node (node (lf 12013723795) (lf 1103503967784779846) (lf 12013723795) (lf 12013723795)) (lf 100617327796375) (lf 6510223393) (lf 3350935)) (node (node (lf 990895282651873428) (lf 6493920523659648335884) (lf 990895282651873428) (lf 990895282651873428)) (lf 106115691372703) (lf 1908967) (lf 3359091)) (node (node (lf 15503515811) (lf 891803990382395424) (lf 15503515811) (lf 15503515811)) (lf 1712327) (lf 2023603) (lf 85769423945756)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98964100268084) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127555698294948) (lf 7010591501604692099110) (lf 127555698294948) (lf 127555698294948)) (lf 120410416439491) (lf 2007261)) (node (node (lf 253963) (lf 126451891175526) (lf 253963) (lf 253963)) (lf 12953460909) (lf 14698569923) (lf 3326241)) (node (node (lf 10256777044239291965446) (lf 936833390257324040) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 12953526455) (lf 130307497435301) (lf 3244369)) (node (node (lf 14966841503) (lf 747674506507845644) (lf 14966841503) (lf 14966841503)) (lf 106115624304824) (lf 15906726061) (lf 94565516541963))) (node (node (node (lf 4630585349) (lf 100063611977782) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 7674755362948341383224) (lf 26941055082509) (lf 26941055082509)) (lf 1495239061920055308) (lf 991297)) (node (node (lf 1695903) (lf 134701180551200) (lf 1695903) (lf 1695903)) (lf 12282388627) (lf 50033349713947) (lf 3506477)) (node (node (lf 102815008792731) (lf 1071947978161569800) (lf 102815008792731) (lf 102815008792731)) (lf 102816351084699) (lf 128108608643271) (lf 3162463)) (node (node (lf 12013854883) (lf 7674755343157132083220) (lf 12013854883) (lf 12013854883)) (lf 15235342531) (lf 16040943847) (lf 6443139083))) (node (node (node (lf 1237127) (lf 112157703012428) (lf 1237127) (lf 1237127)) (lf 1433647) (lf 1695823) (lf 3326217)) (node (node (lf 14027202705) (lf 1103483074916057126) (lf 14027202705) (lf 14027202705)) (lf 34638441930791) (lf 14832738461) (lf 3227961)) (node (node (lf 18143888236557) (lf 936859778536783880) (lf 18143888236557) (lf 18143888236557)) (lf 35738356244511) (lf 9076843046387410583718) (lf 3359083)) (node (node (lf 12148056197) (lf 7674755344256643710998) (lf 12148056197) (lf 12148056197)) (lf 12027664488512300269574) (lf 974931) (lf 9329115232))) (node (node (node (lf 1155085) (lf 8053850198) (lf 1155085) (lf 1155085)) (lf 11745452199) (lf 14966972619) (lf 3277079)) (node (node (lf 7748434236364146507923) (lf 1103512765488545886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 135801968320663) (lf 7181492323) (lf 3162439)) (node (node (lf 1302559) (lf 7305577262904345001996) (lf 1302559) (lf 1302559)) (lf 12819325111) (lf 58830516477995) (lf 3506547)) (node (node (lf 127005875298467) (lf 891813885987192864) (lf 127005875298467) (lf 127005875298467)) (lf 15638077637) (lf 1108019663920054450) (lf 819749698234925100)))) (node (node (node (node (lf 1335431) (lf 837769592691966006) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 7674674288259443916838) (lf 58827831894059) (lf 58827831894059)) (lf 8043708269824413548682) (lf 1810621)) (node (node (lf 647215) (lf 134701314785288) (lf 647215) (lf 647215)) (lf 864788446912544912) (lf 186922681647124) (lf 3211559)) (node (node (lf 12282224791) (lf 108856349032456) (lf 12282224791) (lf 12282224791)) (lf 1515701) (lf 9003074083391570215076) (lf 3424597)) (node (node (lf 10625612834976808796176) (lf 936825693675978764) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1597507) (lf 1067481769849749676) (lf 98965375418420))) (node (node (node (lf 4630683653) (lf 102262635135034) (lf 4630683653) (lf 4630683653)) (lf 1351106279510409228) (lf 112713566560397) (lf 3162371)) (node (node (lf 1140957193) (lf 134703462531104) (lf 1140957193) (lf 1140957193)) (lf 1482805) (lf 122610379350171) (lf 3211569)) (node (node (lf 120409073885339) (lf 1044928579017981960) (lf 120409073885339) (lf 120409073885339)) (lf 846779546229620890) (lf 135805324288199) (lf 3342687)) (node (node (lf 1351717) (lf 891795194289324054) (lf 1351717) (lf 1351717)) (lf 1613893) (lf 16040911023) (lf 8053768203))) (node (node (node (lf 1188959098322862084) (lf 119854821228628) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 7449485359) (lf 7449747535) (lf 3260685)) (node (node (lf 1812111379) (lf 1103490772705525816) (lf 1812111379) (lf 1812111379)) (lf 34638307680279) (lf 12913153249393756454942) (lf 3440955)) (node (node (lf 1279039888305586188) (lf 1071971067906097160) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 11732417495893935570990) (lf 62129454243941) (lf 3539307)) (node (node (lf 1368103) (lf 8781587010278994346006) (lf 1368103) (lf 1368103)) (lf 13893165251) (lf 679987) (lf 126451354222603))) (node (node (node (lf 81000834017446539126980612) (lf 119854284406874) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 16040452263) (lf 16040845519) (lf 3195163)) (node (node (lf 10537312403) (lf 693636807732150280) (lf 10537312403) (lf 10537312403)) (lf 9076626847213796245654) (lf 15369789635) (lf 3293511)) (node (node (lf 6375612447) (lf 8559955859918876213260) (lf 6375612447) (lf 6375612447)) (lf 12819292319) (lf 1630361895557480490) (lf 3408249)) (node (node (lf 12416508069) (lf 909834881834975264) (lf 12416508069) (lf 12416508069)) (lf 1663051) (lf 8121147495) (lf 94566053740588))))) (node (node (node (node (node (lf 548869) (lf 819754093999734836) (lf 548869) (lf 548869)) (node (lf 12416589989) (lf 1044946171204288544) (lf 12416589989) (lf 12416589989)) (lf 99740291179273090748661770) (lf 7986667575)) (node (node (lf 6346382602072256233604) (lf 126451354222688) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 11215908654132681342992) (lf 12396716473473078771728) (lf 3375389)) (node (node (lf 12147925125) (lf 891795194289242120) (lf 12147925125) (lf 12147925125)) (lf 66524816023607) (lf 1876069) (lf 3260747)) (node (node (lf 6375596055) (lf 7231799293808627335180) (lf 6375596055) (lf 6375596055)) (lf 35738356162593) (lf 129207851638955) (lf 3416479))) (node (node (node (lf 1597587) (lf 864791192066850870) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 7674674290458467172394) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1679437) (lf 16040845503)) (node (node (lf 1433745) (lf 134704133701640) (lf 1433745) (lf 1433745)) (lf 3691405347) (lf 65427317907527) (lf 3162411)) (node (node (lf 1269787) (lf 1071946878649925640) (lf 1269787) (lf 1269787)) (lf 1414164371814629418) (lf 61029942616103) (lf 3408215)) (node (node (lf 2617548835) (lf 7010528436916257636364) (lf 2617548835) (lf 2617548835)) (lf 5033746499) (lf 61030076833839) (lf 102262634921995))) (node (node (node (lf 11074183301) (lf 105560633245760) (lf 11074183301) (lf 11074183301)) (lf 95119232770189) (lf 130305886822541) (lf 3416479)) (node (node (lf 3288473609) (lf 1103473179177041956) (lf 3288473609) (lf 3288473609)) (lf 1387137825643986964) (lf 120410684874907) (lf 3391797)) (node (node (lf 6862900449933387776138) (lf 936849882931986440) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 12953559221) (lf 135805726941383) (lf 3457381)) (node (node (lf 10773132750418740527108) (lf 6789149499130388987926) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 15369543875) (lf 7584211025) (lf 128649974775819))) (node (node (node (lf 221195) (lf 125352379449428) (lf 221195) (lf 221195)) (lf 7449468967) (lf 7449731143) (lf 3260687)) (node (node (lf 12013707411) (lf 1103496271069052996) (lf 12013707411) (lf 12013707411)) (lf 101717107859607) (lf 122610177917086) (lf 3244351)) (node (node (lf 121506572181645) (lf 6051198665889813790732) (lf 121506572181645) (lf 121506572181645)) (lf 106115691405495) (lf 1621361844068098150) (lf 3309935)) (node (node (lf 10847144912193109417990) (lf 6789149501329412243482) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 14027382981) (lf 2007219) (lf 9329115248)))) (node (node (node (node (lf 286739) (lf 864790090273521716) (lf 286739) (lf 286739)) (node (lf 101166882275492) (lf 6789149506826970382372) (lf 101166882275492) (lf 101166882275492)) (lf 120410416455883) (lf 8121032761)) (node (node (lf 7527046286980775231620) (lf 8053981280) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 11879702701) (lf 5839167571) (lf 3178785)) (node (node (lf 47832446984211) (lf 1071939182068416520) (lf 47832446984211) (lf 47832446984211)) (lf 1405189058732695604) (lf 1603336999258325028) (lf 3490125)) (node (node (lf 14966579355) (lf 8559964867118130970636) (lf 14966579355) (lf 14966579355)) (lf 106115691421873) (lf 1071985919098699946) (lf 85771236081692))) (node (node (node (lf 872488965) (lf 100063611895862) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 7674728341350577111096) (lf 1417261) (lf 1417261)) (lf 44535388872717) (lf 15973728446)) (node (node (lf 1695883) (lf 1103483073842315286) (lf 1695883) (lf 1695883)) (lf 12148170899) (lf 12618104422856248672278) (lf 3375405)) (node (node (lf 85231410240267290920763402) (lf 909818389160312840) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 105015911276715) (lf 61029808136231) (lf 3440987)) (node (node (lf 11476967587) (lf 7674674273965792755724) (lf 11476967587) (lf 11476967587)) (lf 15235326147) (lf 13503521126143666798638) (lf 1026932874555457612))) (node (node (node (lf 188423) (lf 1035933474928508992) (lf 188423) (lf 188423)) (lf 8707709976289488486540) (lf 8707854109071898132620) (lf 3227913)) (node (node (lf 5436219409) (lf 1103496268921569316) (lf 5436219409) (lf 5436219409)) (lf 9002839869819446395028) (lf 999919527894007962) (lf 3522869)) (node (node (lf 8043618172539877081226) (lf 909835981346619400) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 12684992669) (lf 9076870068535266394310) (lf 3424615)) (node (node (lf 125905692565667) (lf 7674728322658879438870) (lf 125905692565667) (lf 125905692565667)) (lf 1026932878448541828) (lf 62129454063665) (lf 8053850119))) (node (node (node (lf 1269899) (lf 8053981268) (lf 1269899) (lf 1269899)) (lf 11879702695) (lf 14966989007) (lf 3195157)) (node (node (lf 14161207443) (lf 1103503968053215306) (lf 14161207443) (lf 14161207443)) (lf 105015642742935) (lf 1859683) (lf 3547567)) (node (node (lf 990895282651873420) (lf 6789068428839538032652) (lf 990895282651873420) (lf 990895282651873420)) (lf 12953575607) (lf 1908965) (lf 3391859)) (node (node (lf 12282355879) (lf 936839987327189024) (lf 12282355879) (lf 12282355879)) (lf 15638077639) (lf 1859795) (lf 85769960816668)))) (node (node (node (node (lf 1204357) (lf 98963563479092) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 7231952430489609371686) (lf 1400875) (lf 1400875)) (lf 129206509461699) (lf 2007229)) (node (node (lf 385035) (lf 128650914431082) (lf 385035) (lf 385035)) (lf 11879686289) (lf 14698569875) (lf 3195173)) (node (node (lf 84023517546408279781031942) (lf 90162369658888) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1515703) (lf 9003074085041039229124) (lf 3342673)) (node (node (lf 999903581552459926) (lf 765688905285763084) (lf 999903581552459926) (lf 999903581552459926)) (lf 106115624304816) (lf 15906676941) (lf 94566053412875))) (node (node (node (lf 1409392645) (lf 1026920778652483638) (lf 1409392645) (lf 1409392645)) (node (lf 1351106279510458404) (lf 8560199078488010473528) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 114912724082885) (lf 925793)) (node (node (lf 1695919) (lf 134701314785312) (lf 1695919) (lf 1695919)) (lf 12550824099) (lf 1558297154224275530) (lf 3522861)) (node (node (lf 120407194837147) (lf 828755793682972680) (lf 120407194837147) (lf 120407194837147)) (lf 855787295844221098) (lf 135805726957799) (lf 3244383)) (node (node (lf 15235080355) (lf 7305604289999667413014) (lf 15235080355) (lf 15235080355)) (lf 14161633475) (lf 16040943823) (lf 9328918612))) (node (node (node (lf 1368199) (lf 112158239883340) (lf 1368199) (lf 1368199)) (lf 3288719403) (lf 5436465227) (lf 3178765)) (node (node (lf 114361021636748) (lf 1103496269055787046) (lf 114361021636748) (lf 114361021636748)) (lf 34638441930775) (lf 121510666272924) (lf 3277113)) (node (node (lf 15944730714125) (lf 1044946171204288520) (lf 15944730714125) (lf 15944730714125)) (lf 35738356211759) (lf 9076870068535266164902) (lf 3441003)) (node (node (lf 15369412773) (lf 8560199059796312801302) (lf 15369412773) (lf 15369412773)) (lf 12027736546106338197510) (lf 974899) (lf 125351842578443))) (node (node (node (lf 42334217805837) (lf 125352379449430) (lf 42334217805837) (lf 42334217805837)) (lf 12819226795) (lf 16040714443) (lf 3293463)) (node (node (lf 1220629) (lf 666609712007053320) (lf 1220629) (lf 1220629)) (lf 7010591510958326464662) (lf 6913024035) (lf 3211591)) (node (node (lf 2214846491) (lf 7453151215494289850380) (lf 2214846491) (lf 2214846491)) (lf 12819325103) (lf 1630363545429098570) (lf 3539315)) (node (node (lf 127005875364007) (lf 909828284765110304) (lf 127005875364007) (lf 127005875364007)) (lf 1908933) (lf 2007269) (lf 837764096207568940)))) (node (node (node (node (lf 1204363) (lf 837769594302578742) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 8191183122324250886182) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 8634004080183119200394) (lf 134156258083004)) (node (node (lf 81605370723245044590002182) (lf 134702522892296) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1466419) (lf 1531270608053633044) (lf 3227943)) (node (node (lf 819742003734659206) (lf 111055640723464) (lf 819742003734659206) (lf 819742003734659206)) (lf 1581241) (lf 9003074085041038983332) (lf 3473749)) (node (node (lf 10625756950164884652048) (lf 1044912086343483404) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 4765294659) (lf 1957999) (lf 98963563118603))) (node (node (node (lf 4630814725) (lf 102262098362426) (lf 4630814725) (lf 4630814725)) (lf 97318390292645) (lf 121509793849485) (lf 3187075)) (node (node (lf 2214731789) (lf 134703730999328) (lf 2214731789) (lf 2214731789)) (lf 31339638579237) (lf 121510733373595) (lf 3244337)) (node (node (lf 102815008776339) (lf 1071950177184858120) (lf 102815008776339) (lf 102815008776339)) (lf 855786745484361882) (lf 128108608413863) (lf 3514795)) (node (node (lf 29140078338083) (lf 909809593067241494) (lf 29140078338083) (lf 29140078338083)) (lf 55531042086981) (lf 1076488969238724782) (lf 119854821228555))) (node (node (node (lf 1188959098322862084) (lf 7516979284) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 3154468903) (lf 5302214727) (lf 3326221)) (node (node (lf 1812127763) (lf 1103496270263746616) (lf 1812127763) (lf 1812127763)) (lf 34638307581975) (lf 12913153249393488019486) (lf 3473723)) (node (node (lf 86322065875085) (lf 1071984262045827080) (lf 86322065875085) (lf 86322065875085)) (lf 11732417495893935570974) (lf 66527500755045) (lf 3162479)) (node (node (lf 56628540203047) (lf 891797393312579610) (lf 56628540203047) (lf 56628540203047)) (lf 15503777987) (lf 1666396739890462770) (lf 128650377510923))) (node (node (node (lf 112709673787525) (lf 119854821277786) (lf 112709673787525) (lf 112709673787525)) (lf 16040583343) (lf 1712209) (lf 3244315)) (node (node (lf 12147925139) (lf 82465519747080) (lf 12147925139) (lf 12147925139)) (lf 9076653869361651826838) (lf 15369789603) (lf 3342663)) (node (node (lf 2080595991) (lf 8781316788803793485836) (lf 2080595991) (lf 2080595991)) (lf 7084410014100092207262) (lf 131407546245323) (lf 3449251)) (node (node (lf 15637733541) (lf 936856480001851424) (lf 15637733541) (lf 15637733541)) (lf 58829174317131) (lf 8121147479) (lf 94566053756972))))))
set_option maxRecDepth 524288 in
private def p22002 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19023aac7890ea91bb637687688e7b1bb439e47178dda1c5a39dc73b0ecd1d4e39d87528d331cec34c47398eca1ce236bc7650dad1a4e3b28692802b1e1400a46f38f0a1bca34bc7850d2d177e3bb85de8d731dd42ef466d8ee6177a320c76d0bbd09ae35c826a81c319b407040158c82005231ec63d0029016e062804d00b52cc6192818104c20d6a546c05115192abe06f804f155d2cb60bb8b2c8de301c43784a6f80e229ba122c07104891076039841c811f01b4047408b80da022a28cc5f70a310b3e2fc82ce9487015c521441f80e6107a211c073084507e602b81f8845b01c4116422780e2089a114c071045108ae038822a948f01c4523411f80aa047a044c06d0111021e0368086811b01b404645178bee145a28fc5f70a3d146e2fb851a8a3b17dc28e42cd8bf20b32168c5f905a10b2e2fc82ca829301bc0a4414780de051a0a6c06f0299290602b8a40965f09fc568405b95ba016a596c06701ba054c0974b2b8b26187a359c76b0d6505ae2cb861e82d305ac30e81688d7b096c0658387050d1aa635e86a89653166c2244ae98c6e06821f2c05907c91bae08886a38e761baa34fc26500a2060434f8ae88d071a0c3514b2785b2003a384c6ed0e1119ee3c1867a964b121c591c63903412b3e01483ce94932b3c111466780e229220f1c05103c5027e333809e9643035423680b8963f035423780b8963b0a4c05c469f8d3e1b9a58dc04d15612c662e58484962f02e40688172962b1bd43254b138cfa1bda588c04d00b51d363b7874c961f192c57244e989d2121a577c3a715dd2c36026805b000a078234dc69b013d2a3612f8a8c961713ac0d04b0981aa2c1a381c7850e052c1e038826d0171108603984208cc3013402fc09f0cc21e0c325805f000a1e1a582c4e909b90176026805c9577027c55d811280bb01741ea442580e61092581c05704de02e2580c04d00b92bfe16f800e95fb00bc03e4afb818e117c3214af988ae01341d383d695ef01341eb4af5818e1194294864295e71c44242405d800e0172335c66b013d2bc6026811295df15cc205466f89d619ba576c64f0e29190e026864295d708c41434a918cc2027a3c3ca9103c51dbe3c3876f0bbd2b8e0268ae295d30c941ad4a878c9e1afa031ca8700c52b9e0628ae5809a018a571c03300b52b860628259001d2b7e31d819e95a701345694aab870e0a3254fc4eb090d003e02681110e761a8c0f0800f000a2a7a088c04d0ca619dc088469b8d36079a374c7650dd12a8604f8aa103412aa600a809f15521902356c73b0d591bfe37686fe8d071cec3414a8195022b52331c663013d2956192809f155604ba337c09f090e295433040fb80620134062815300ba19bc07d4add9592067256dc64f0cb52b6624984db0971087e034821e8db71e1c36d465f8e2e1bb432f4ab580da03441248ab48cd319a404f471b8f0e1c6a56bc2a305890ca615183288d3f1de434f8a8c95ab0a8c1614ad3806a017a337c66f0f0a1932568c47101712b3e04f8aa90d511a9e3c186a6959b06ac29781e895971de434f4ac98d22193e3bc864e9587013c04f8abb022d1b663c486d895731aa435e82888cb31e1432c4a8995120a2254cc5df15321d0255ac043010d1be63c286a88d372ae434f465780a22b0a322c09f00f619843c186568c7f1a6c351863f0c8a192c37e8ab48ccb199404f4643813e1984332863f0c86192c37c8ab5956a017a563c7790df12b16351873b0df92b0e0d581e295830e9c25483da8ce7013c063809f0cc2199431f86430c9619cc088c05b0006044235ec7850d792afe039846b01712ade55b809e957b1de43394abb8ce62ae63bc8664956f199c52e81108d8719143614ab5800e0f5a338c7830ce12ace0278033018a2ac602d8a87813e2a1c32546818eca1a0254dca9b0d352abe0bf8110955b1e0c34d467d8f0a19f237ac7830de92aae33e8aa98f0a198a553c68f033d2a960ce8aa3813e2a86543868e829701bc0a546758cea1d943504a9f8222016c54ec67115371e0c3254a998f121db2547c071151d296e0398a5a952f013c0884a958c8a1a8a549c0cd03392a46351809f0c8a19a2547c2770455053e037814e951b06ac0f0414f81d6053a545c2871513027c35d8a878f061982542c06f029d29fe53f86d8836b06d40db85f494e30d2c5384a838106114a540c77d0d8f1e1c36346d18f121b4253fc7890d8929f6248849c8ee31dc42ef472d8d121c763bf871c8c8f12e439686470e4e12ba395c7890e5529ee2ef872f0efe1dc253cc4ad0e321c963c4872494ef0ce419d82b7045129d616286498d9a1924390849c8d931dfc3644a738c0e12ba538c4d5010605ba525c5e3149529be13b82268de309d411443c18782005437887830c7929b6247849a94d70ce419e8071035e09dc1144245835e09141134a6986d20ce2529c3b114a5299e039847307621092532c5f906320d1c1654a6388f2064c27346e58f061b92530c3490c3d297e37d8a5d8eca19d229ec5350a7a17d2058c0af016200aa52dc4750849296623e80b894af03a424c47358f061cd252ac7830e21294e0398473083929462cd85e5149f13541a7861e949b1794525c34b09aa187a524c2790455291e0d98226948b100c2bd47438f0e1d0a521c54b148306cc13a81f8947f136c51ec493096d) (ReplayFast.packedGroup 6 0x5fc5f64bcf979e2c425bfc013000a2dfa630c03516220f0c379864c98bf120c31b848483bf2b8c32581df0e7d2e061cf8b80976b2ed45de4bbf869e2efa62ec4d30c3d316e6028ad698b313e42aa405d8ca21bec02e4c578b0a161c2a74c558a8617d2629c2590f0d18fe31f81e298a303c4073816c989f08b411482b1189b0d0c19c4c4b89a605ca624c1a7188f099c0f14c4589060bfe17f8714988710f4620c3ab08392a960bd8385154930fe305862a987b0e0c1464c3b896604ca61cc17f01be045a61bc3b90be930d62628a529867097c0f44c3181de047a617c0e5150930b623b85810772107a615c7550d8930a62ff88738c6618c44394c278c1218a253ac4f30a1517562ea85d714e93096305836f0c59305e27c8c169847168427a857698430f1c1e6802a983f01140474c1d8c6e1f5260dc4f30a1a2ed65da874a96db2db45884c198a0216d42c74b618f9a2d8260bc5690a2d273e1a8862a931b0d1c1654987939e26342148986939f10ac21689ce982b1ae4609c7210935304628687478e8e1b2a607c2a1058930362318c0b8b621cec3344c0989e61432603c4f3043215e2602c6cd18071c845dd4c018d9e1c8a5ffc4d90c59093e1a4806d00e20a54127432b84320cac2bc8bfd8eb21b7a5b0cb610fa92e2e22f8b8a8e3b124438e86dc8f9b18cc31887cc97f70bfc3484bf986960e523d6c7ad0c761f525fbc04501152fd60dc81bb0be92fce03482570cd12fc606a848c97df01440d3863c97db037c55d4beb80d6118439f41c7834e071a5f4c0d10486022a5f3c18d0666051a5f2c26d047e2f8e0d7822697c313cc2874bdf885610a44b94b7d96fa0f525eec47b0c512f6e22c8b7d07b12ae62b98ab897b300bc5ebc42b00f52f562a581f88cbb1a0432e807a825f05fc06f812e97a701c413b80b881b7036c06f896297a303c45424bcf802a193255dc04f15752f36025802a8d53095c14386a9043d088612b81a9046208825e5c4670a4a0f5a5e4c5cb05192f1e0c580eb023d2f160c6833304ee0dfa5e1c33314dd2f06068808a977f13540428172977b13c42864bbb891e12725dcc10505992ede0728146976b1b3c1614bb38e361d0c28585d909352ec618d82d0975f29fc56b4bad89f616225d5c4d1082613225d4c4d3027a132a38ec71d09391f7627f84fd00551f163ee87c4974f03e40ad4ba58d6e08ea5d1c4fb0a312e86151832a8fbb18dc3ee4b9f835e08a2240c06b00ca12025cec06b00d22e5a5cdc2950725120624084309733189419c4b9789e615f25cac49109752e4e02886fd158e2a54332800b03c52e4603584630e7d2e3e26a8a71069602e4036816e8e9b1d342994b8d808a02221b2c32506c926a606480bd018e26a25c5c3a716fd2e2602784a90ee2297c08b4b87806a2e160638b10970714042c44b81806a2dfe1eb8b7d962a2c425bdc27308e216fa5bcc18b01d6051a228c59b08a116b62e185250b592dde16b8a9696eb0e1c0bd805a968b16445a24ab9846206a455c4b738c962c425b8c02701ce03a41f285418a82151c2fa43b587ca0fea1d9c3b5076617d252ac06904c229525b7c34d059529260348261064a29225b6ca9b03c512de3af872f096d2dae1c2805a96d3069c5718a9b03c10aa615482ca96cf11e41f24b6582aa06725b1c45b0e7d2d8631b87e696bf01540c880b896bb00bc2178b1115b72b6c03d4b5b84e60a725acc5930b192d5e2db862896ab13ec28b4b5385aa2a325a8c4f10a1d2cf605e8b3c969f098c332424b896204ca0b2cab5049605925a6c271032a2c7a52cc19514b12d2e1cf83d49693038c08f4b2f832201545974b4785b22aba179c2f305d617d252cc27f14b12d1627d858c95932b245724b439592067a5a0c2a3064d2cfe217807a967b00bc5884adf95be067259dc4a9022d2a9e39f8aa695e71cfc5794b3987520f9259bc22f01152cd60d58aad0d4e078411182d316670c841bf4b218a420f9257ec51304252bee32086c495ef0e7c1eb4af584fe2bc623d80b89573095c55c822095df0b645468675155d05960b281670c3d2b8625687290d712b363278ae4958b2a7458843af875e0eb42fa424b8086092c223808a9583060c39f4ab396222a745574aab888e187a17fc64f16210bde17b85ed05fd2a7e56283d68f0f01443c3469b80a21a6a548c0c516191e260358afa8f0b096457a463f80a618fa3c1c17915651dfe06484828ef3116c54f477784b62aaa3bac06b15dd1dce0298acc8ee3118456040fb81ba03ea3b6c05916411dae0bc8af08ed305e4570476788b22bda3b2c06515f901860268060825f019c09741e180a2078203ec06500f9088603482208263019c098413380ce04ca1ebc05307ad01e60328078880f01ac20343d580a60f521edc05307b50f6602983d883cb01440f241e980a207a20f3c05103cd045e02781168227013c0894115809e0452202c06b08091026035840880f7019403d422380d2088a205c06b08151d7e3bf87708e9f1dfc3a747458efe1d123a8c7790ea11b563bc86d48e7f1e0c548463d8f0618f2380c7830ebd1bbe3c1870081c31bbc07046e38dde1b8a367c6ef0d9d1ade37786b68d1b1bbc34647318e7e1cc2394c73f0e511c8639f87208e1f1cfc387468b8e7e1a2a3acc76b0eb11c363b5870c8e8f1dac3a346418f12)) (q (ReplayFast.packedGroup 6 0x8b209cc02b0272335211bc219046d30ae61585788f031b3c3c08610998301cc6604d0d869a04140b9413b82763432694c26d0455349e10c8326818700ec0614d25831a2a12660c3ab00550ede1db841c97db12a45f6485d9a02330442e4137826e132a691c2fd1a4303bc2fa4101820200aa0b1c1630c3d347e15682af0055347615982b50055346e08282d09a3317cc17c4d178c4e064c17b40e981ce03a42fa4d158b2a187a689c2b505f1114626a84509a23134c264481d85460a8440e4d0f83562922686c4970995342e5e3816c9a1304f42664cb588522dda604cd0905951ec640281c310351d2e3a5823c86f313cc0e182a118110ce654c87b0826b0d141bc813506712bee3038afb19693406248849310b532ae68082c297c3070c6558be09a13072c0ea802a8a0718340f9850307be1552683c8851a0b18dc449465f8cbe120a5f9c25717e51f0618e87c0897312e43624d038c0e0a8435c46478926191a680c74717c13026320874118112bee1508afa867b0a84303875e85730ae419e4cff89e615e23a5c6b70e95306e0e18c1a99fb11d42734cfb88ee30dc2124c9d89123272578c05915e133e60e18cb687670ecc1f24cf78c0633d62478c1499e702dc13c84e70c5d33c60eb851a89731cac25c4cef8c3205b2676cc210a2d29de1b48a7699bb337440c4cdb8c66336a674cce9108d33ae0d78cca99d30da4673c31f17f120460ec851e90132044183880899cb0f24671c56f0a2d3386150860105c533362978c529047208c6664cdf856e0cda66ec6371035336e318881699b313d42d0857899af0e54103839699ab0ce419d8071056d334e05484e6856f0adc15c802a99a30da44234a7786760ce403885ed14ed333e1b48394999b20d41818848999709b41144a7786d229dc19d82790c5533261b4862c998f17cc2f5837505f533161d5841e998718340f984f90ad61542411c3050612208a25dc1270975108e1d5842298270104043433d867a0ce413b82288e9f13fc0e685188a670b543ab874f0a6529d6158833e8e9329d460987489983123c4384a8389aa2a0a5d9c3bf17651e7e0f9879e997f17842f1854e997b12a44bd4cbb8ea61bf20a1c14306f2132c2f5862c99730a843028640996f0a8416144c7898e17d265ac2a10606070c1614cb38086023a658c2a1060a0b0a61bc3b7186d32be0e18077047532b615082c68f3f18343cf4cab8e8e0b1a2eec7490e961b3c39085dd058d32a60e9824c8bbb177424f4ca786a21b441714ca5877e29b2651c3b108e6107a396c72d1775328618982f6993f217c31b863110c1217e42f863310dd211e42386390c6a18ec4474847993e18cc3188846993f214431b8848993b122c05c4a7f94fe2d0264dc7210e910ee61dc83ab0a2d32660dd81af0a31319627c856b0a9d31160c580eb02910b163be86c70e360b142ee849c987b074c28f4c3b8c0a2eb25edc0cf15e52f562f0861e97930a641294bbd974229fc56a445381f22eea1e5c48b0796114a5dcc7f101f221ba5d6c75f0ead2e960d9827504592e262ae8bb496ef03246224b718326047a52ac18114a929260c08a4880bb032402e4b5d84b630f259fc0cf179129a60648bda948f061c5c4436584c20d922d6c4670b5908d623d8b70807300e411a47df830630ea0e3c033038d030e0618b3e8faf06145bb47cb81862d723bcc0cd0ef11dde06587768eeb117c3ba477384c61dca3b8c0530ee1101622b84048f8f063c64147c1869a2ee23dac4d518c91ec62ae8bbc8f3709f45ea4765817a1d923cac34114d11e4e2c88bac848b09dc122475b84ea291a387c52f051517460338069174110c621885d08d6b11f413c80b88ba31f942e3c6330f9510c63cd84310c6e171a2e4c1c30475171e3ca806b00ca01a43e385950b221e4c3e081c304761ad43878433077e1ed2218c7950862171c5ce87df0b3232622e3c7950eb61c3c31884810fa510c6035806500d210c42bd875d0eb61adc38785d1047110c603280690862172411c443180d6019435a870f0b8e10c23cac7950b2e32743d847958f2a1f5c3efc6370f811e5603280691936327c3d885930fbe1e545ce81c3174a1d7264fc59b0f61326e64d8c990b36327631887b29937019403481c304761abc3aa8b9d0c621f842c987b2993318c43cb479f85620be23cdc79f0f3517462e884308f3f18dc3cf4c9786d218aa61fc36f187d2dfe5bf81e4992b17c42aa4c9389f6164428c4c91818e0a2a59bc2310d7918fe23b82790b0a16fa145cb7f0c7d066638a85cb04ba199424384850332109c59b828a986706ac6194c8f808e042a535c33d047e29aa646c1a704ca0782202c3a108521012378c1b30de10f0e13282d50d3500fe01f850907852dae0bd8b6a991706b40fc4c89808a021a623c52f188d321e26a81728937124424d4c858962139a63dc20d18f5320e2628148848b0cb41224bf3843e1ab45f94c8185a62f1263fc18718fb12a40894c7b840e146263cc1850aad31de0628b1098eb0b7c3b44235846a01f2639cc290c2131c60d587868caf097c32b4b438b6a18aa3e8cb4315c51f263e886310f9131be304855898db13e428c4aff8e061a722abc26515fd154e2ab85e90aa531ae2cd8a6098d300341ed4c678ce22a5a209c4130b1131962cd808508a5318e1d3840497db) (q (ReplayFast.packedGroup 6 0x11744ba897712fe0fa46ba89730a42152c5698a9b12d12a4647b8455023a22b41f689751c26119422f846712f625dc4bf8a9109ce25a430584c105da09f42fa85810a86361a548c09b013a0b4c709897112ca048c4b7838506c61b9c3278acb15212a6e54d81e69613096412f896d161225aa709c46508ce38464bd8e0f8c4e25fa6efcddf03c12f361d78bcc9c1b015c4568ae31622259c01681ad006a00ac1d789729c17189c4b84e098066380a703c0331715381608f8960997b296465e4e0381922c4265dccbb07ad380606785cf090d147e35d851f12f937fe11882889aef0e0c6bb4cbb997615926fec3a70eea1c145638bca98e301a46384dfb92d62f144b14df983ce1a6c556800116e537de2978467158e2b2c1eb8df58026311a6f9c8f71be3033c6f7c2670e1d37b64b987f7886e1fda6f3c4c514cd16ae29386570d4a1bb42d585710ae625dc6f38a668b57171429382590b5537362938b6d1b99379e6f38deb92c637a60bb89649bcf13146f2c97b1bc705f44b24b3f92f2148412c8b6d16c20a04456866108b2117422d897512fe25ec02c896501ae29644b88c7512c2064c59f4b6d8002002c5b64de180d6115c3304b3f8a422cfc1698d8b1bbf2ab45874ddd95ca23da59fc11f186203b42a0451f8a3e23da35dc6bb167e172c12e852508b237743b085b09bbb172c29287510c6a159a35dc52504ba172c22c86ba960325b412e85cb08b2033c28f897d1bba1bf43298b0117953776292873b0b61147e12e80cf0e1e25a42e5845903fe259c0198b110ca6195436187170a3e0a326edc38b12c9376662389749baf2d842e185c512f225b4138876c975f2ebc1944dd5869e02040b94dd3818a067209bc4d3026d374626a8448936b37444da842d12f13746217842912ed0bfe06482ff1ad5042e020810a9b9f01240854d6b885235aa567c5f700322b3a6e6c2670cc1232e0648ae315a6232a6e5c01107a924f60788146926724f452089329b9300cc55946498c920b1a6e3c1f30421371603b80f902b9370e039807100de0cec19f861d0be613325e7c04d179d1f0e31987c28f5318d431887a8949f166c5274dc18bda17c42a74dbf8b7e30fa21ac07708692aa627a812b892632e2094c12902562aa26dec52912a532562f68c949b77259c2848972962705540cf455583e615542f882f88ee31dc458987de9b3718242808d9a9b7300a401382ba9b6f165c28b45778926100c19e87570aed369e1a78da69b6b01c40398b449b67094406880889b6318cc31888329b5f13ac0be81a09b5b10442c446bb8d761c042d84dab88ee13220f2c1a703c936a623a847d0b11176e2ed82c29b4f0a441cb4a999532142a6d2cb1500c111162228b8c9b4703245694da18fde03e4430486b81f21fba434c31305f1209e433886f0aba21aa31dc63b104d218e2b0856310c52196432855f10d12c5e30a8617162d367e28085b50b152e6e1a4836f173536761b48392939f167c4e74d9b8b6a153a6ccc56d0421365e020808e9b2b074c2cc85188aa318242da85509b2701340278053120d23fe0bf817711fd364602680c704ae027a6c7c6190c3605ba543ca8715c529e6536848f14f1147e31d84868623165c28f42a986220aa26c6c59119c5362e13281e69a3317ac68c4d898b0a08a2387c4670e1d361e2df847d0c59361669e862c9b070c4c1cc46c18d261b0203cc02f00f1360606f81129aff0d2c0b74bf597ea089a5fdc475098a31020d1cbfb034535f60bc805a950f2a1c1434aa184b62a82662c3a708be0f5a3fbc46b19891fce3f98ad70fed35ee288804a8d5306a411886a89af300a401382bb075d35de12b828c95570114043808b06962aaa6bac47307620f926b9cb9307ae35c600680130f0d352e2c88d4a9ac313e46b04d6f88d216ca6b6c31f181f0d245cd436b81f2303a17ec31305f20bf4109836b05362d7a6b5c4570909012e02581da9ad3347c01580ff0599359e1b783949acb11d420e4d6386da0e626b0c56b0a31357e0e08ad49abb012c6604d5b8966279a648c25919212c660678b189ab300c406e8153018a04c46968b109aaf10a401f4d5585b22a326a9c07104ea02e26a8c45f074e0f520ddc22b044e06ec2c44d4f81d61f1a59dc18716752e8e2c8856f174535362ca856f09f6074c28c4d4b89f6162a602cc05181d2ffe1a88bfe973317b42f5813d17520d145cc476b88ce069c3b54d498b0a107a320c2a30c812fbe0198bef16e5346e254805c9a130e7c6304c8d84f22fd46274b3f84ba2cfa1b2c18106c911460428450981b0d3468d4b7d89a63422281c56d0a0500e606080388277134c09d41cf8b32073a0ccc6bf0331077e02881de966b01ac6064ab7809e2ada3e8c25f1669113606287d08897113430c844a96bb0b546464a9f84b619a43618b5c8ed714bc54f8c4680bb017452e876b0022000c5be429185320a4405c4a7786d20e5c14c8a769a8f18242de862a9a8b145c3a78c209a8703e456b4d41881e132269fc3951a7b0dcc1b880b89a7711c43144ccf8682333a5e4c081179115662c5875b0ab134e60378073099934de08d82fc9a6b17ac2f680f4975b0a8c5d6480990462022699c169178e0492698c2f703f61464697c5f10bd20bea696c67d0c9934ae2a485f489ff097c14541cf89fe073c28c4c999932) (ReplayFast.packedGroup 6 0x29044b5825715d5322e0d681ff0f3625f471d897e86b723dc723864f009a3944338811502ea02cc63e897104b60a1c1ad81ff191625f42908e3f12f61194332800d16290d6e117825b11ee0c041408e510e021b9408a81750166259c10a835b04620b5c4b589610366290411481930a4214ec2b8897b1ade25fa63ec175032206340ca896101b631f44bd4e518c96393e72388f69c77097471d4e47950e25b471cc1fb12ce00cc63bcc7712c92a1e0638ae4822b23dc71c81fb12da031c5878e3903fe25f41698671150e045271cc8f705a6259c01980610c9619c454389671c7225b4101897d022b259408a811d12c138e647b803305a605d40638b110c961b943388a8712e20d6c4b7820505ce38e44be4a8783220634723896086b7031c1c1825b150e0d6c117823112d60c843ad4e4d88b62c6a725c18f0c5938fe0c981951c73258408a89649c6f119c22e8c539c4225d21ecc4a907b11bae62986eb12c9355e3eb896e98a72594086811512fa081409246eb832a25ec234818d12c6019c0ba88f7018a38dc62941158dd625c47208e3f12fe23dc06281751c72259c0198ab31622258c325864d031e19c4379897b022a2a5c254801112ea152c1f48d7507da25cc4bb8d5712f139263388e47955e258a375ce3f12fe23dc4b88175016625b412d8e4505a61baa722c8f712e20e1c12d80c51c72259c0198a87045e08c44b581b31486290411489750a4216145c589769c7f23dc06289711c7e25b42e287770d7e38e43278e4395c6259a71fc8f71c6e25c471f8e4185ae38f271fc971018a05d408886a306c60e1471ec20112dd1bae06283870dd60d8a71dc5c5051938e608681fd0249314e5f68c5312e938de134825d12e225b40c882010249314e0338b1b006a2dce1f4897295eb1cfc0028b728b5701645b080b917a609ec138896b12d225b403481ab15ea031c2d58c529c5f099c22a85b0997b06cc4b581ad12ce008400e8e2f0a960a2465e89749c5f00a46d78e2f12e936be23d83e49aa7098c4bf825712da0a247084b0b813a024412a805716c20e9c5858521148207e4645896b004a259c12b803312da2c4432586f507aa2e5c4b084a91c2229644bd4b978322047a585c3a7013a0f5c37f865501222b92385cb610122095406a8b030eda11c4235897512fe25dc29288f703f6381c4b345cd84b609a44b6897f01aa11c458144e983f6259a219c4590066380c32a87170ca61d4c32587010dea0324274897f0b8614945e584850aca2be41cf84330e161d542d485b104c62e5a274c4590066380c32a8717019211f44bd85cd09d126a60648dae86bf11fc102820303fe14ec47b896f12da26a44b3803306be25d4701864b0ca2194c35386e50dea19c434986c31aa611f44b2897b02fa0e2c5854d5391ee26a44b6827d0b7e15c4110896b148218fc16989771aa2354c4b082ef12e20e0c12d835d050e0c84117875a9aa7015c2548aaf12f6258c0c780d71aa5126617685f5075e03bc24c435f806614ec23f83eb06be25cc2b88e030c961a9c377822112d618fc4bb89b51c6b115c1d084069c67170c2e5897d0d0f080c4b6435f84fa11ec2df415b82b61a1c36c8ba106bd30e62e78d6a95eb2d84294852712ea2bd44bf4c0b84ea25ac034826f12da09f44bf804f04aa033c22e85cb181519d6192813283d307a433a8c3897b7172c5ed4e3182f205ec715c9611c530bbc4b8428991ee06a40de854b12ea14ec4be8521017602a40198b111716192c326865312ee1a9c71486970d8625b412b82310442072414485711b76173c1d58979086e107a714c0d512f238a422c845d12ea152c4bf4e2992ca03544bc80bb014a00cc2908069115a38a44ba8a691c560984131897112fe150c2a48d2112c238be2548e2d8c4e25ea690c2ef023e03b46904e2b809a1e0c39f896102ee05ec4b1897105de2f1a714c0d512f200cc7018521037a192c3298aad0ea6389c4b4854b0a7e25fc4be85c30aca0fa46dd4e278352097c0f14e1181aa25e471380bb11ee03544bc89651c2225a403480a9014e22b471589751c5207e43c1826112e20ba617482f1076538ae4b288f702f201a402680d512f202ec02e84a915c625ec325864f0e7e384c1318e0f12e138a601480a907c9389e22b84591c4b25dc6ba89749c2301a40bc825f0f06155c22d845d1c2225c2711c4a91c0919be22d866e9c430fb44bc4e1f8ae208b270ec2d306420dd44b8838506bd2b264bd896502fa048c4b78aad15220b4c02680bb159225c4177896915ca194432a86930e2e387439f800b03c138760be80bb015202940518b0912f2386e2758b2396461de2564c17d0dca2a4408d82d3009a02ec0528385012e2cc44b680d512f213ac56481a0812f019c04b800112c60d6c02d83211c3305440a34e1781762b9270ac301024a2a4406a8979017633ec1f48975154a2be267dc0d512f2259405d80a9014a25cc5ef8ad30c9619543778717080a120c25884eb09ce25ea598c17b04b61cfa58ac3d7154b2c5457244c785de25c4173896f04fa0bb417a8a910236047402a82d3115a01cc23b80b901762594552896b0366161431f8cfb189e150c2634aa5870a05ec0348261013e2a94374815116620d6c4b18321028d384e03482610cc92a6e546896a952323dc049809d05a62a444bc845908ae)))) (q (q (ReplayFast.packedGroup 6 0xcfc47b897f08ce14840338642853323dc00f801b022602e405d88ad01de03b401281f9067e25fc233852101d6258c03382891bd2190a144c25505120adc4bf802505320cb42da81f88e1708045b5432d85a60adc4bf82990132024406c832d12da096c4b882ef12c2376c47b432d822607ec100820312ce23dc4be830b0e1625e215bc2b712ea0a6404e809104ba25b41968977074e080c47b897d0a4a2c522a1c97503f207ec29089671c0e23da196c25d12da0adc144829904aa009419681f90406366a196c28904c625ac2c3825d12da09a44b88299012222b416982b505de0bc42fa896101e6258c0fd89671b9223da15bc299081225fc134897104aa044c15b897705120a6401288ad04c609744b5896d0b0e0cb40fc854d04023484092432d856e25dc2398299115a0ad417881f307650ade14c80990122036415b82d30a8625c4177832d12c210244bf826304ba25ac4b68be512ce23dc0198685958a2a5a204c0270811150e14c802704d225fc204c54b1b5d0cb61ba82b787fa0a2414c8255004e005c00f8025022607e43cd8b830a7e25fc3c9859312fa09a412e897112da375c3b681fb12f2259c47b803305fe0f3c4b942898532095406c801b003e044c144897f04d2098c12e897112d625b45d286f106660c8411f896312ce080c14b897d017223dc385803312f210cc70189750c9611e4239867b12f61f7c4bb41178812045a144c29904aa0364012828908f611f423b897512f625dc15b81f905a60cb44b084a91676102652f8d50865b009414c8255056e07e445680eb01de0bd41778971191a373215bc5bb05130a6412a801b003e009408980b9056e08b44b5825712da16fc14484e8856f007c12a801b0532009c00b88ad056e0cb42df833f8a8634aa196c027003e006c00b82b706420a6412a80d9004a03bc24b80f312c210944b18977065a14842a58975067e1dc4716433f989a1bc419f432d83f20dd46278a748533024412a80d9004e005c00d801f12d2099c132825904be25fc4b8896d12d62c244bc8e0512ca23dc14c8321056e0ccc1968963081229ac4b386270b7e00cc4bd862309d61a1424b842512ee2b8c69687de8d0b148404e8091115a17d42a0897517162ddc4bb8427185910264b4826512e2099c4bf8e2d12d2097c4b5826712fe16144bb857104ca25c414c833312c60c8400d8b0912f2027406c84b30fbe1a14384840b08120e9c5ef86e787d225d214cc96904b225b4089801f04aa381447b826512e2006c4b280b9161225e412f896b04ce25fc04e8091004e0094456822d14de0a641bf82b50c4e1b9c2da897b01de36bc4b08d1b12e938164b4826712fe11dc4bb847d12f6006c584897904be25ac1328971013a026412a80d9004a16dc11683210666258c25987df0d0a1cf426e84eb12c92c26133897f022611c458446e78c46160c2fa466f82fa19ba351c52704ce078c35286ed1c5d0d8e01281131c0a14841b181ed12d10d8e1728c7d034a099c1b1806912d606bc4b388f703c61736556838b8c962b8a1b1c26708ba31f40d2878685cb05e44b241e984ce12a429781e882231174233846312f225d44bb80730ed9036e4b2817905a602ec050896d0226035c06d896f05ca25c42e6838706c61b9c32781fd1c85036e0bc82d302260e2c08886a31c3a036c6edca9d152d36ee4b38c5583fe25f206dc17901b2000c06d8e1900b50c2e0198c7d0226080c4be8b6106162c44581864b0ca20a5c372869318aa2dac4b04c5592de25944568dbb12e205ec1c289a912f6188462a82d31c3a0d8c3ad8dcd84c225aa62ac27d16e2009407680ef18aa07e26ddc27d022622b417786231a4206dc2a181f896d704340924011830a193c0278c7d1c2625ac32586f50012004400180df0e7e099412d896912da23dc6dd8a41040225bc169815b12c90c2e23d843312e9056e32886d70c961b940c2838516d6056c1854dbb8a42152c3b389749b13080c4be4d09806613a265ec45d04d219925a9c05112d601a44b8864b155a1cfc65e8b5312dd32f64b881850246258259bc4670a5e0f5a568c27315a12c8e3528aad0dfe192c1eb800700c12a8e1c08c7d12ca05f455189a8949329241018968949323dc290845918fa014c089852f12fe11f413985bf0c4e15c44b88a89160e02e44b5806f035629244b14a8984ca01544b08185164e2cda1adc06904622a22089c8f712ca044c4bc8c7d02ea0d6c4bd84eb15ca194432a86930e2e2c8a645c6390ef131f606689648227044c47b4b37841a25ba089c11315d70fe44be411382261afe062896482271afc089896902ea0fb44ba85291ae609944b88c7d153b2a7457246eb84ce373235fc09306b625ec23286bd87da25d21adc11312d205d40c9819512c2092e2ab8970822b08b421283210495044e08a896d040607ec100897d11ee044c4b78e3f1c8e25c44bd86510d2625940628385135225e405a80a5091a0fb41f9842712ea25cc6dd8d08822b04540c8c0cb12c90456728817501660d6c4b7820503fa23dc4be8967009a391c71f865312f61b0c089897104b62fac4bb8965070e2cdc35e8e3b12d608bc4bf81b31b11044e7288671022a05d40c8818d18fa258406d89750dd6044c4bf8cbd0f350d6e6ed835b0d7e193c727435b86020a0408a835b12ea322c4b382150a7e) (ReplayFast.packedGroup 6 0x9b44b5832504de25a40d5815d016e0a2406c80270df219f411181330ae215cc0cdc4b1084a25da08ac19b12ea04544b480c7016e009c0f883e4833704544b488f7009a03ac4b180c704f625c413a896b064a06440ae80670512119c33486c303360e1c4b2419b83221aa471d8dba822b38dc028819102ba031c075896300ce03bc0768289004e19a454a811512e223dc0ae80eb12c6019c14480c7016e009c0cd83c285b7048c4b7419b87ca14843304115816e029c13b896b0356311c47b811512e905760758dea822b044c45685ab12fa14f41f240c792ca0d944ba815d12ee0b6c4bf80c7022a117452f86ab12f214041f78550822b03ac4b18177096a05744bb82db12fe007c00d8113033602e405d80c712d20144033828901b2009c012809f0cd21a0439d8c710b6625ac2b88114896b0d944ba815d071325dc2908d7486cb0b6c4bf801f0036044c0cd80b90176031c4b480eb12c60a24297846706c9057616d897f003e006c089819b017202ec063896901d6258c144846302ba25d4297836592ca05dc6b9415d85b625fc00f801b0226066c05c80bb02ba25c4063896900a203ac4b180ef01da0a2401388ad07ca148430485f50a6a25f46eb8de916690b6e00f801b0226066c05c80bb02ba25c4063896900a203ac4b1806701de03b414480d9004e009445686230c4e17d44bd818305b625dc23084b3013e19ac34087090fbe0c841b2822d12d631c429085be86cb15c42808b7685b716045b3419b818e25a4196819b12d6115402880eb12c6019c144836512ea11e4239847b12f625dc4bf8183096615cc335870905b50d961c48979018e25a4196819b12d6115402880eb12c6019c144836512fe11f423b897b12ee060c259809f0e722c121b2c1ab08aa03ac4b18289188e14bc3528c710dfe060c1b2897b074e11d44bb4389865a066c4b58455015205744b880c712d203ac4b18289003e11b4597846f12ea25fc4bd852f030631c2196c6bf11ed066e07589631bd21154063896900a203ac4b180670512027c33486650cd61a0454a8ac70e12066c4bf832d08e611ac4ba89790a5e37d41b2c76711ed0cb6075896300ce0a2422a80c712d2014404f86810cd61c240cd897f0cca2b1c06c802512ee0d9411683210fbe0cb21b2c97712fe1154033828900a219ac3848665158e15c416d84b3065b25ec23c89750a5e0e9c1eb42db88aa102c1d383a116e625d20cdc45501b2009423d847d08ee25d44bd897709661f7c1d3832c82bb031c4b4805101d6258c03380ed0512036401283510302066c2a286a10d02057422a847b08fa11dc335897512f625dc38484b30fbe0e9c192879b08150576350868103361514075896306a2031c4b480ef01da0094456815d0a4215044ba82e105b625aa170c1810512036401381ab064a31c432b813308be1a7425889770df210942b8822285b716d42a1415d8d421a040cd854501d6258c0c08351018e25a407780ed01b2009c012870716d605744bb8b150a86296c4b584b10ce90576013819b16d61514075896305120604063896900a203b407787070d421ba4340835101b2009445685830a8625ac310832514aa0d942fa813306c20b8416d84ef096a1d7c344838902b9160e02888ad0ae218842fa858315892dae0cd854501d6258c03382890302031c4b48051004e03b407787070cd61c24350868106a20364012897b16d625dc25987df064a25ac2a1857116ef102c1d38a7496d7258c58a8b67884a107c26884ca962b01442b88585158b343c4b547078e0e25ec2328a759b5e25d2383c8ad1b5e25d453a845f12ed1a860cd854501d6258c0c080c712d2014403380ef01da0a24456809f0d42116422b897512ee15046ba46a181da03bc0cd80eb12c606040338289018e25a40288545013e1154383897b0d420d4401288ad1c4225d422f897714ea148432b896b0b0a150a53ac5bf0ec7160431085f48e0f116c2328c528a8b006c00f8113017631f405c847112f1066e075896303020d44063896901da0a2406c801b003e0094089897f0a8a02ec63e80b912f211b4237846b12ea25ec4bb852f0966066c3b187071ade1dd43cdc5710a8625aa0cdcc7d12f211bc4bd846b12ee12cc04986810e7204c426e819b12c915164bf879b01d6258c03382890302031c4b4805114be19ac38486690e7629d44bd85450a5e149c4ba897d1aea0fbc4bb83eb12f212cc20289728a8b0a246b785710a8929d6063896901d6258c033818114be009c5b383c392ea14bc09183c312dd297e23384631c491e6e304879a8a8b03ac4b1818106a2031c4b4805101da0a2401285448f3714844bf80eb12c606041a880c712d2014407780ed0512009445685f50a0215162a1896b03560c942a282230ae625dc63886ab804e006c00f811308aa117420f8c9d12f11516033828901b21aac37c86810cc604cc2338463096225d453389768a8708b46268228818f046c06342b788ce23dc58082030c8614944be40c781de03b401288ad03f2031c4ba82998a8a15342fa40c7915a03bc076802503f20cfc4bf852101d6258c14483d1053223dc06382b7030625ec23a846f12ee25e42a18b00818f119c06c802518fa031c4bc896d08d611bc101897712f625f41d384b307ae37f437b896b0cfa1c0c3ef832d88160c8470f42b7915a)) (q (ReplayFast.packedGroup 6 0x3d44b4805112c205fc033811512ea0a2406c801b003e044c1398545026602e406a897908b22fb455b84b512f504ce0f4897f00a225840bf8067022a25d4027828908aa11dc23e866b12ee25ec37f813281df07a44bf805112c205fc033811512ea013c144896d032207fc33586ff01de11dc23e897712f604ce1d384a907a903be4b6819100a225840bf828900ce013c0ff866b0e7a198c37c80f512d204cc16c896f05be25c416980ef03d225fc313897b040a25ac07a8969035604544ba805112c212a40f4897f02fe0a240138113115a138426f84b1096625dc212841d0ae215fc111832106fe0e344b2861f09d610e44bc4205822a25d4028896103d225fc4b6813301ea25a416f89710c4e25ec254819102fe0a24033804f03fe19ac39e802709c212c425989770b0a10920ffc05112c203d44b4813305be25c40f4897f022a150c4ba413392da03d44b4805112c223dc3b4896481df06440f4897f01ea25a4028896102fe04544ba828901b2009c05b827f04f225c44b582df064a03bc29e813308be12c44bb85b9084907a607a896900a225840bf811512ea0a24297846703fe07a44b681910a7e0b7c29a897083d307fc05b811512ea03d44b4805112c205fc06c811304da09c44b5897103560c9416f81e90ee625ec34e867d190a04ca0ffc11512ea03d44b4852f00a2258406c801b003e044c0ff8205017631f40c881f1017225e44b682df05b211bc235897112de25ec4bb839116661dc2102c11512ea119c07a896900a225840bf8067009e0a243348a95188e2bd447b41ff822a25d423380f512d214bc028896102fe019c14482d30d3607c608a897500a2258406c801b003e044c05d8c7d017225e4237846b12f6291c4bb40f5822a25d4028896101b2006c00f8025022607c407a80bb18fa06444bc896d04de2c0c5688b1f03f211ac4bf897b05a6080c4bb897d0a4a291a07ac1f103fe01444b0817f00ce04544ba828905b625fc07a827b12e214f416b896f040a25f447b85250c8503d616d897f00ce01444b0817f0512013c09381f103fe027c52e811512ea0364012811303f20b4c15a82b7167603d44bc897b092e0d9623784e685b7019c028896102fe0a2402781f103fe027c52e80d9004a09f40fc82d3152d07fe08a897500a2258400d801f004a044c22a846708ca11644bf897b12f209f458f81f90172036c47b41f1824e0b6c13d836500a225840bf8067022a25d402782890a9a25fc0f8846703fe23dc39f838b12cd153609382db04f60d94028896102fe019c08a8975009e0a246ee864b0e7e150e2328e2c8a770f647164365822a01440c8854512da080c0f842db85b625f41b281910d0d0d964b882db12fa14ec4bf83650a7f04544ba84670a7b01444b0806702fe03641448ab686cb01444b082d7040a25ba16dc127022a25d402889610036007c089855b03e209f42a282db08aa116405c89791bba03544b2864b12da19c455782d31c890b6e0288115024e156c0f8827d0a8a1484028896102fe019c08a89750512190c47b41f19a6a37042a785ef01e904560288961009e0a24456811506ca148416d853d12d2152c29f897f12fa150c4b1806702fe16cc334873b03e225c40cd896d0b8a16c20f8c05112c2013c16d88ad06ca14f44b4854312c605fc14480670a7e25f42a5897f03e21534290801b003e044c6eb85808b670d9429e896903e2006c00f8113017631f405c858388da25e22c0c6290b6211e437680b9017619aa2a1c0f101e60a6229ec05112c20b9400f805112c2045416f897105120d9429082db11ee14d4169811305b225bc29e896d07221db44bc8c7d18e225ac5e2896300ce198229ec8f705b60d94290828903222db4330453584e209dc4b6896b032231c216dc11500a225841f6897908ba116c4bf897b05b625a425ac2df1c15102602889610036007c0898b4d01aa25c458182df12d10d96013836507c90f0e1448a4112d601a458d436588da25e463e805112c2013c22a847912f6061c144847312ee01ac39f864b05c30fa44b98ad311ed045608a847912f601444b08455030e11b44bc8c7d01b20a24239897700d62ada08ac2e114ba194447b836512d204544b683e9170e25ca16dc45d05b50456089811504de044416d436591ee0b8452e86510cee2a541448365078625b4049811487870a245864365970a00140f042e180a22584172805112c2036454b411580a225840278289004e0b84137827104da25a44b8896b030a01a408a866518fa3882170c05112c20a2406c801b003e044c05c80bb11ee25940bc8a97156e2974000865116210b6e204897e833701447208960822b2b2c5908c3281df19fc56581ab018f0b7c0f04051804e04544bf80ef14ea031c08a897f04fa25a413f897104f225ac0288a8d02bb0b5416d4051818e04544bf827d12d20144075896304fe25c413c896b064a06ac139896d0322057405b806705120364013869d15961be433e8665044604cc22f8571033503be063811512fe09f44b4827912d606ac139896d032209fc4b880b701d6258c07780ed051222b4290854112ea0b8434181e2822b031c08a896d04da09bc4b5896906ca1a741e185210cad0f0e1b2869d018e04544b6826f12d209b44b581ab1bb2031c05b802707c90d960758963018e04544b6827112e2) (q (ReplayFast.packedGroup 6 0x44c058818312d102c6170830b12fe2d8447b8113160602c44ba81f512f211ac4bb83a717961bfc32a8e3883eb31f419284e8816309bc5b0800702261db423c83e312f225ec196802d016207d41b1432d91ee09bc5b081130eda25e42e18e030caa1c5c3bc896485c32d8447b811305c225a4100826f03f6259c196832512ea1db41118978864b23dc0198b8b12ee11ac191c43312f10b86185897f11ee044c0c1c26703062c1c4b5832d0cae2ab432582e112ea119c145418384ce2d8447b8113016e1154196828b12ea1db423c847312f225ec4bb85c31bc21a8c0c181890356258c4b8896b06662f940d3896686172d8447b811301b209cc4bc80b918fa11ec23b897505f725dc57c86ff0caa3772178c02b07520ec44b98d6b12ed0b9612e866482672594089817d02ee25ec099896283ff25d44b4825900a631f422a8007022637cc4bf847708fa25dc4bd806b074e378c334873f0cca2a543258ac707aa388c16981fe85b7378c58d42b792fe11dc4bb847d12f60e9c03581a500a631f422a8007022607740d681b312ce25ac12b82311bc60d6c334866517e6173c3568ac704420f541eb85751c46129c25184a90e9a25841918e28852f25b42e7819108f611cc4bf8977052e06b40d98967157225aa14bc47312ee11e44bd847b12fe064400381f9051209dc47b4289830e06247154277809a01ac12e845517b62c6c5ef802d075202c2111c1fb12ce00cc111847b08e625fc4bb820312fa170c17f8b7284472d84100402388f20fa44b983e51aea0fc401a802312ee25f4100896d0b9e0bfa100c1131606056e0fd89670066259406a89790176001c0ad8a4104020c2c4b58b1112fe384432a8e3312c21c5c3bc8b7112f5056e06a897912ca08044b78e3105a607ec4b3804d0176001c0898ae50c96193c372815b12c20bbc4b88385012e32f4185897e82b702ec0fd896715ca192c3388965040225bc16980331c222abc4b5896302b606cc4b88297178507c655686f5188e004c5e541e988fe064459f419b89f6147208ac63f00d625da07ac631061903ce37d86ff14ba195463f800300c103be172896081b705f45f540d981aa2b4200dc8f70036382c049809b00ae01462ab896880372d84089801b04e62c7a00dc96511ee25b40068455022602e400d89690c4e036c47b800d1c89006e63a8e0a801b09f413f896918ea25c2003c8ad004e04544ba80ef12c603c4079800708aa119c232845f12fe25ec4bb84c50ec61092003c00712d200344bd811512ea044c0288c7d0322006c4bc896d016e1024139826d09ce25fc4b5852f18662bfc06c405180a22584172800712d204544ba80f512e2066c138827704fe25b44b5897f00d206ac666419b83e207a40cd897e83e3001c4b481f105a603d44b8811512ea00344bd8205000e25a4077896300a225840278289004a31c43c3896b034e0ccc5e18bc512ce2f941178381151625b2102c52f1c1d07c607a8971001a25ec0f88e0e81eb01444b0800712d2013c14482df01ea07c44bf81e90cca193c56581ff961a23da0f8c00712d204544ba82890a5e1a6c0cdc11512ea001c4b4852f0b3e00344bd80ef12c6009c034806b0f8a25ac4bb8475098a10942c38c6e81eb001c4b4800d12f603bc4b1811512ea009c05b80f500d201ac4b5897704f21314212897f0b0e14bc63787c481eb001c4b4805112c2013c1448665159603d44bf8279153503d608a8975051214bc0f34007801a25ec003827512d609f44bf8069051209bc4b6819100a22584027827b12e20614335870901b202dc08984e681b303bc4b1811512ea12c4262877512ed001e47b811512ea01444b080f5001a25ec00d828901b200940cd82e5000d066e006897b01de258c089806b12ee04ce23a84c509cd001e0278ab70cd62c6c16986ff000e07e4290876681eb00344bd801b01de258c0288961009e0a24089897908de25940bc84e7098a25dc035873f0c96377200dc01b003e044c05d8c7d017211bc4bc400d81de258c26c8133001a0b4c01280f512d209ec0fc88ad01e603c419f8c26801b03d44b4813304f601444b08187022a25d425480ef12c603cc078828901b200944568b3b0cf21bfc0cd8ac300d201ac006896b12ee0f6c1998521174a07e42c382f10be9066e08a8975032215140f8896d03fe25fa099c0f512d204544ba801b003e044c4b88133033602ec63e819112f225b4568826f12fe07c40ffc5251b11066e4b8819b022a25d406c805112c204cc59d86790dfe2af407a8969030e12a4077896301e2013c14480251586384c006896b07b609d429081f90c160bea0cdc133022a25d406c805112c22cec33c86ff01ea25a40c384a9051208044b683d503220034561413381ea25a40288961030e04544ba84a905120b4c0cd82d712da25bc0c881fd11ee259c0198b110caa0f0c58d86ff0a4231a207ac965022a25d4099897f0a5e01444b0828901ea031447b40f5830e12a407a4133826625b40288961030e04544ba84a9051203641398545157607a60778963004e0094034806b12d607a44bb4133832201444b08187022a25d425480ef12c60a24013802501ea14bc4bf813300d201ac4b5897704f207a623b8585045a0514212413380a225841448187022a25d425480d9157503d65c98d7107b503be07781e912fe) (ReplayFast.packedGroup 6 0x38dc4bf801b12f6116c230897912ee2afc0068964803738dc4bf805f12c2045400d8978822b23dc04d805512ea0074001896908ae25dc0f48d7480bf001c089811480ab001c08980550136017c08aca91023d0156001896900aa25e407088f7003a09640c8828a81c314a4575405f80aa25e400e800312d2096447b819112c2017c29080e112fe0a2c232805681c323dc00e800312d209640c8870e80bf0074001896904b223dc0c8804d01c225fc29784670f8a017a070c96100aa25e400e800312d223dc57585290f8a32443c28057803625ea02ac3d1003a000c4b4825911ee06440898df103fe11644bf828b0a42015c4b5807104f202e402a896101c2045403140e1830a05744b84057800625a447b801d1be225fc1e881ff00ae25c413f80e102ba25845af806f1bd505760c38e2c81e712f40a440e1800625a4034845911ee007412c819100c701340314057800625a40d5806908b223dc00e82590322013403188f7003a000c4b482590322377c0c28961000605744b44003800609f44bf801d01e625e42e5845d04ea25ac034827b12e209540568057032223dc003811301c2259c0d6851f12ea060c4bd80230a4207dc08f8961030a302a0c1c8f7009a001c0c48e4d0e7e00b438882f081e7000c00e827512d601a413d897104fa25fc12a819111ee03cc2e2897d07de0fd44ba897308ce00d458d817b12c903ce12a827d12fe09d44b5827b12e203cc0c888f703062c3c38085ae8307095413e897f04ea25ac13d897111ee0644070896708ce25d41f38973170e194c361818281e723dc0c880e112ce15c42b989770fee25cc01a8b110c96194c37a86c301e6060e6bb81fd12dd03ce2e285a30b4225f41f78af712e90386034804d006608c40d48b110c96194c35386c30442087c079828706aa168c39f400380ae044c0018979157e25dc0c180e112e9060e001897900ae044c2368b610171045e213840681c3000c4bc805715d60e9c00e819111ee044c5b080b908e225fc5528bca8007015c00e8191050223dc0268113030625f45b085cf01721154070829712ea1aec4bf82b708fa11dc0fc897b12ee0b4c144806b0006258417382ef12de2a7c4b840038952045c6a880030dfe195470140e191ee25f400e8191000e044c0d389750a9611e4239897f12f625dc0f981ed023e038413b41a78a4223dc00e81910d7625fc23b82fa83070fc44ba801d050223dc580835f12fd03ce12b8dfe81c3061c4b040b1806a0bfa00ec0f312f225b400e805901c202c44be81130412080c4b389690306192c5568e27189225ac4bf847b160d060e47b8c7d15c503ce0e4896c803b02c4575897501c225e400e897711ee2be437f865518fa2b9200ec97512f2116447b8c7d01e603840898073160625a400e818309fe25aa0c1c0e1016225f447b811304da2c1c14e8055041a08fc4b0896f12ce0b640c1401d81e6044c0398b0312d225d463e80e1016225f447b81a712fe09cc05c801d038e25ac2c2822d06d22a244b841c788b223dc63e84fe834f099c0d340f392ea038405880f2834f23dc63e870e81e725f447b82090406259c4b4803301e625fc6248aad0c9631da079c8f70066001c0898aeb08fa25e44bd8c7d14d2388c169818281c302c44be88f7000e044c0798969041a08244b789670066078c10089750a5e14c429581f112fe2bac5ad8979045e31f422c8a49034e380c4bd864b0c9a1bd455686ef0d2e2d740e38971057e090423b897700d60e9c6a88bef094612a4711866d0bbe0b4c3ac80e1151a07d2120c52f12fe09cc2908113115a16fc2b885950fa2187c120896a844711fc4da82ff0742380c2d0864b0dde101a100c0b107e225f20f1c0b112fa08244b3820d01e625a4089861d05a2078c149829515d625e40f88975040201641f580b912e615bc03989b508961e443d781c30f31080647b804d08aa11e4239847b12f625dc4bf806b04ce2a8a0f8c0b115d625e41c088f712fa08244b380331492380c4bd86510d2626a44b241e38c3a186447b80b112fa08244b38033041a25bc079896903c602dc22a8aeb12f231f414e822f04a2085c0f889750a5e14c42958a4912fe380c0d3897b08ee192c32689770dea1bbc34b806b074e35440e38bef094612a415f866d0bbe1d6407081f599fe12cc20541f192f231f447b803308f625fc133847312ee01ac23c897b08aa0b6c47b41e3839225e463e861d0c3223dc058897d0412259c01980f312d2044c0f1897500b22c1c4b5825104be0a745ad8e0304e225fc22e8b5283c707244bc861d0c3223dc058897d0412259c01980f312d21484089852f149225fc701897b16b6192c12886f5160e18fc02a897712c212a46a841c981622baa0d3c1a70066380c0e486990ca503ce6c480b191ee044c5b080b10a4203cc4b48057040207ec4b381e312ea14944bf80d90645078e47b82230b0503ce0588b610226149c294897f12ea09cc57840b191ee02c402a805700b2258435f896912ea03cc0fa87a505be0b644b8896f040e259c0d380331622192c37a8aad03e2078c4bf809d0a7507d605888f700ae25a402a86bf05a6060c4b382070249060e2e681e481e702c40c1805900ae156c2a988f712ea01544b0862712f6119407983d8830723dc02b896900aa1afc4b08c7912e102c6185897f11ee))))) (q (q (q (ReplayFast.packedGroup 6 0x86466c41238af22ff4193411581ca0522089ca05085a2672088c041011103be4048823103103862b6821481af164c20940c7807602fc0aa865d0261028e18e8c0c81371d2c28640978fba146a04acd450e9e1f74610881080c70efc285405f868e2ec202cc61b0725015e48685c3121d01561a0839480a318741ca402d831e33f2011c203073100762ca85888037342c09240118be217a417c400f81960b92006c34b072d002e0668b62801301146604007818a346a001c00d12c200240078969000e000c4b8825b05ae38f44b64003801e25a400689610e16001c169800f12d223dc004809d000602ec4b680d704ba095c005897f12d625d45758a411616156c290854912ee2e0462b8dec800f003c4b4800d12c223dc00480030176001c089801112da095c12d896b12e206cc572801b1c92192a008c00f12d200240068961000600444b58d5309d100460088971001e25a4006896111ee000c05d8007022606cc00d89631a122aca008c00301aa25e40078969001a258447b8009013a026405d82691a1225fc588864b0022319a00dc33317ce2f0c54284d31ba9003e47b89650012026400180a3000e0964584826704ca097c4b6897912fe25c44b5800f12c60ccc5f38be502a2259c22684eb1c59003e0068961001e25bc00188f701762a745a3400f801209944b8826712fe000c0518b0912f223dc4b280990176003c4b38ae30ca2195434987170c4e386c4bd400f80120964103896c8017002412d897104ae25ac12e897f04b225a400180a9115a152c1748a428013003c00180d70012002c35e400f8012026c0068961000602ec05388f702260354088897912fe116c007897b12d2189c125400f801625d447b845b08ba25ec4bf854b0045002e006896108b2119c232897900ae25fa004c009001625a400e8003000e044c034806b00ce25ac4bb896303660ccc5f38bc3150a12fc6ea400b801a258400180bb005a25b400783810016194432986930d862594146817915d1002e00180bb11ee2c4402880010015003e004800d12c2003c00d4051801a03ba005c00b0005003e0068961000602ec47b806900ce02544b589631902003a016c009001a258400180bb11ee25940bc8b27001e25bc1698391003a01a40338dfa803b00344b0801b800625940bc800b8176018c47b4009801a258400180bb11ee25c40c28051001a258447b8003001625b44b28971017607ec4b380330f062c44004864b0ce21f5c71e400b800602ec47b800d12c225c40c28051003600344b08971030a23dc02680030176002c39f864b003a25cc02a802d0066259c0d68003014e028c05088f7000e07e4290802b19820ea44bb878912e90156006896112e2061447b804d000602ec0058ab0803b23dc01a8054801725c4006896100020024005801d12ce01543258671155a031c4b481fd1aad015600180bb162223da00ec97112ca23dc0338963000200344b08185000602ec0038113070e2dd457181510c96051c372832106c1006e4b8801d12d2006c004800105a600344b08185000602ec34288f6803700344b0818511ee0b4c00d867312d9006e00d8002803b00344b08971030a000c05d855711ed006e47b81f302b5003600180bb0146028447b8007022622b408f82d3152200344ba801b12da00744b482ef05ce0bd4176897112de096c1c18e0d0c96194432986e50dae1b0c1868287051a01544b381ad179a25cc5c0856118a90156117838304b60b4c00180a7046225ac0d9822706420d7200ec01b001a25d4001801d01c2035a00ec01b12da096447b800d12ea001c089811f1522000c05d828a803700344ba80070226047c54882d3000602ec47b801b12e20bbc4b48ae50c962ab4564820516fd006e001800d12ea001c089811f15220b4c05d88f7003625a41328b6912ce0154294801c80ab000c05d88f704ca25940bd8df8803b08244be401b800625940bd88f701aa25e40038113023e0b4c05d804d05ce056c4b78521070a38544bb8e17098e192c327897f0dca025c65e400d800e044c08f8a9105a6000c05d88f7009a0fa4091896512e625bc1f6897901ae2b4c67d864b0c9e25dc3728aad1aea04cc290800d12e20e146c5809712d232f4263897e801b001c08988f7023e2a4400183e907da035c67d897707e225f46ba8521026625cc05d8ad30c962ab416982ef05d625a454681e50dd625ac4b3897f17ca09142c2833314d5000e02a897500be000c23c8de4800701544ba88f7003a000c4b4805f02ba25840c28971001a044c0bf896300de01640c3897b14b225fc2d5897d003625e42e58bd312d609640c881150c96194c55686c31aaa37fc4b7820b12cd057600d8979001a01544ba8059003a000c4b4825911ee001c089811f05a604543258aad151a07840f3896b000a14840388d75167202e44bb897304f2088c4bf411591ee00740c88ae480bf003402a8975003a000c4b4825911ee064402f8973006a2c6c5b6806b0711017e08a896b00e2003402a897500b20074001896904b223dc0c8804d0226017c332806b12ee11cc05c827912fe05742908b6c82bb01544ba800312d20fac3e2852712f90456006801d000625a412c88f703220134034866500bf23dc00d89790c9e368c4b980550dcd006e02a86bc801b017c4b0805512ea016400e88f70226) (ReplayFast.packedGroup 6 0x109410c844c80bf0754083805e871b0c7414a81d101c10d7e31882d100fe18cc3078c9f068620cc07c836b0d9a1c845dd8872869b220c2af8886868718c42a642ed86920a5429f42d18c66205a15cc46f1a750896253855f06bd04fe1a18027002e131c2508225027e02e20a0c5fd05d904660a08119032d05160a282b8839706541ca410985fe06345db82cc820304240ea81cb020104261a68b6f05a2042425a4101869a040425a82cc85fb176428742f787c2139a176c5ff0c0220b215ac301053b0d441ca41eb8546150a03fc07f16c2156c0f584fb0b22324c1228d950e9e13ec2fb860b053a03a418b811b02490a762c884fb0bee0e320f5c2fd00fe07ac0e68847062e182c5b0843306de30fc2aa81f70a9212620f5c31705fa182c03f855b05ee08440f781eb056a13f427f8b610ab6025424c861b0b3210e414e80a901aa0ed215ac55b062e08440f582b50bee2d8428d85f5079a0bb41d7835514ae049227fc11b0a1634ba17ec07f198616ec2ad860b03e62d842b681cd09fe145416f82fd108d13fe03f84f90ab613fc28b456d80fe156c27f8c6c8ab3352c5a285b70839155e30588688aab156c122860b187e10e418a853504fa186c00885168a170dbc42344ff8c3610e442341f58b3207d21d6c61b01290ad65b0855b0be20ad424c851a871b0db427f850b075a0ac41c6436d83b2073401542f7862e085208ec31506da047417b4553832a02e22a8c5630abe129a03fc1f10ac6157c03f84a78c66221a219cc2508fa30fa03fc55102a2211c18984a70ab610cc03f455183e2152c2b1854d8c661fb22a5c519108d12e625c8ad686cf0c4c14d839880ab0d9c02a4549856a34da274c47d09d115162de85bb0171129e1b383130f3d07c6318835e829b0d44091407f8a0607cc3068b610ab60dbc6128c3f0872351c2aa81f105f23464689847d0c3618740c98a63094e02e40a6807f1945150e24780f90c9114fe18f839a84431b44110417189aa05c229ec4f30dba1b7c3a286b30eb2143c2e4842d0af9056e150815a8a770c7c1cc44b9825a12e229acd870c5514c62988535085610a44d54535945a10bc4d64531935e28d42168a2e8a3f2d8425f4519869610e226bc29b09ad0f6618f8cce811b034404642ed87b20bb2186c3d9061914361ec8d3e86b70f641ad435587b20d5216fc3d905bd07261ec81c880130f64004450b87b22f3227fc3d91ab903661ec80d889d30f646d344e187b21f7226fc3d9162d135e1ec8b1c898f0f6466f44bf87b234f225dc3d91ad102561ec809482730f6409c44b587b2347a253c3d91a39128e1ec8c9c89430f6466a449987b2308224bc3d9171d12561ec8a5888ff0f645a6445187b22c7a05cc3d9017100ae1ec802a867313c4301833882e30d3c042845102e20ff425d44738a021562226c6dd064d11161a48295073510e61b78315072910ce0f98258884b0a94300875e85230f641ca837305220e6a209c48f0e91078e0e180f903c5066e3048b42811f023c60f8043033510260e18b8887eb0f6460443ef8b7218aa04bc3d9012d0f962da8c2682030f64084810087c70e7c3b543db8636333a1ecc3d90c6e1f221ecc3d90fc508f603b823c87b318cc3e443cb89ae187a1e1c3c904950ea60be819e871f17d419a8bf487170e2c3f74185863e06121c6c5890b1a09e45fa438b8c6e1fc21c4c63710850e164208631107d0e0e1e48db6800f28ec5188465146227e451c89cb000e25221bfc61707350aee03b800283cb079407c82ba85db0bb41ad849886c7130423a83b686c31ea43d6435f8c66220a1aec45d04ba172c2d8419988ba06621adc5f506ab125c24a802a867f11742e58486866f323c6e7851c865b23fc488817911f90c9619289c302ee26ea192c17f02f22792191c4771a910c460678c38861b01c435a430b80ce2b0217fc18d066224f217dca810c210bd61b48341066d05a60b48c4b029d0bc603482570cc90ba65a580351b4900361b4800c85cf113c644844885cb11dc62042e1831e052a143c0cb050e1b040d042df8be20ad467642658a3a0fac28c426184ca098450842db948207e413e8d4a8577300416342b781da2e5a0a6c14d09990a5e31b8858843f05dc10f428d82ee3562145c1791ba50a260348d9084ff117458c427b86962f22111c0b3044509de22f8c6284eb10a471a426d88b22d2a133c313173509662808550849713ec6c641b1836235ea122c59116a9053e0c5814e8483034c22241998196066209cc345027108c615a8d2284470dc46794221860a33820a1c4e5028501fe03f83ca805b1314016421f817e2c4a0b0c17f1b0101e6119807881e7063c072816101e5081e1c7861e840b09e42c28b9e80c713c4652855d1936018a100c5f30bd63324261879483ff0d0453b40958ade02520fbc1ef03e616fa0fac56f187905762b7815c83e307cc6504097839a025a0f4c59906920a5465441e581f212820f1c50d0e8e06d20f0c1e11026206c183880a83c30784412830910750786181830510a107260e380b909ca36120e3c4e316ad06d615182c6836709ec0fc419b8b22066a0d6c3411b3906ae152876e834f1164242419183861d0c36385db0a19061e0da82ba830b0a6c1cd405d88b201720c1c179033d05761e4831082b7157c5da414d828e05340c784c88267)) (q (ReplayFast.packedGroup 6 0x138c207844b1a2217ac15c42f799ce0422168cc730efa18c4363810919d20b440c887f284e72f54316862b031e09cc2288a85098a113a162cc730efa336c0c88631058a0bb43fc42c58c6231cc3be819102122ecc3fd8251852a08861a5853e83bb18946bc4109803a0a1c084415b8b260fbc6d6410982b6028c2ad81090aa216d428080d7033716d428082f682b7007466d8343058a327a084c507003a042209fc6330819042631a82510c1e09442b1809b037a0bec08480a30ab6209409f8cb704b207740cd410985f609442af85630146156c04d81bd0c6636c4443815b196e042412c8c0f03bb1b140ee835104410bee128856305a10946143809b19b606f46d882a10c021e0416140ff81fe0942167c3bf093d026e04d88468447088c18282ce8447203c1838806813700340f882ed003a003404d863302b7158c03f80a30ab60d3440b88011066182412c85b50386180418282a1196207743158ca70d89026e319831f003a0cfc04d83db199e056c0f9836f086604746c1829b0445056e1be8631107e30a414382fa8137103419f801d02b60d0c24d836f038601dc318888709e2026c1408d8282b7056c1bec1c30935056e318888710660a1c0ad433f803a336a18ec29b05262d8405c4021876a0c7200cc0190041040618f810085230d241484337819a19ba193c36f0aad025e0e1853c8043008404b42df81f21c7213dc2b305bd031e0bb80c68393134c2ca827b14c2093c2f081c8862b05d4273427d9b7230da02cc31700b103fe02080fe8023123c320400d908e00341b78ba3001a0c5400880598ad2371a008c433187e182c18a8d87067e02b413e805900220be42a4851d05661262165c0e9066d088e3e680b883d30dbc6c141b3836614d209cc34b18b90036006801d050d00360068db0820f0f341e38138801b00341658ba3108e041c2cc81e9044615bc64c400d882e041c423829500190b2e20b82cb020f0df400e8ba3082e211c66d8631054233a430083dd0c2218cc1da877d107e1b6c10c8107064d0b2e1a782ca893718c440042c581f217541628610882f00741be836b8c620b446d8830518e61df41a186c7060a0dac64f43e586d20d042c884fb199e31ec1cb42878c6618c46d88305102d08b612d8387050d03fe07f8111014e08b21bec55b1926028a05bcd4b0f26089c05b8c408167182c059837d0a690d8e1f28363183110562da8d4a88270294669440d8c6221521f7c5b90b6e02e218dc861110a223443a831b0825092631b886e8087010c12442f78c12309c315854f032a0bda1eec63310010f6e1b88d468797085c1fe8b44878b222431b8894877718dc442438d8c6e21ea1c4c38910810dee1bd882f0c0620e21bdc6050c0e21e214bc29710ad0d562ad824501450d1e1118be2863721841df88568633171411b424d8032021a112c58d0b1216e45f142158ab20eac5a241ef8cce2a3c31541d5844e29bc1f7418d9a4a2a140c7862e8297052c0c68e4a826f139409b41d18c4235942c441b38c160dec0f782f8827f07542b185611095007600e88468213082c0fe8258820b21b41c6883c81ff36cc12640e190ca21ba02fc215027e0842014c59316b20c6c2c4401d820a0f6c02f834716c2089407f8185003a0c6407080290a1a02dc0d9402987b60d1c0c280ff00be089407081d100520c642fc83cb06aa0d1c1ca850d02120f12070c347063217e453280e10be617c414a83950a1a04241ee83c507760f2e2ce83ca878b138c20a41b3816a10340d9401d96c20d1c18c805f030a089428280290a1a0f142db841700390f1666783950a1a29bc2db841709450aa666586f1042506ce1e2849a81c30d1c154831901c206ca251c5050b1d126e251849b08950eee1e2840d07750b3631b887e8367263410782ad03660e62082c1050599128641a86371075126e55a839a889b113429385291465113650c852514450fd61fa892d0a4a24d2212c0c915c90c6e13c8226859b0c6c1a382cd0729105620a84ce87eb149c6de43b58c6218cc445423f847e33aa1d7c8050c6e200a166c2cd051e04921c9c21303660e4a1d6c0c503410e3610c87fc86bf08dc421433f84e616fa18ec897061318dc44642eb83e63662167c3091041075e53e849b01ee075a165c5990bee317215bc4f3153109be16185d70c2104fe13781f881ff15bc07f401f803e04fa067c0cf067d01e605e807880bb031402e428f85d60ada094c0670251032e0658b30801705f4005425389aa006a128c25304a20a3c11642af8b761432112c31d096a0b2a080c01b09aa04020ebc3bd02e1028e31880a2834718243148395073616ec14d851e80370d2c18f801a820f0d446734101869634cc0c2808a814701fc1c681a303ae041c03f8225108e028c2ad87c116c20c7408083df192a07ec0828399056e04920ebc1d70347041c0a886330c1e18d4423888b102e0d2c18f8ccf17f20a841cd883f06a20a54694880104320c9c49b89f10dba03140d186c91abd041e1578106859712ec01283f4820f18cc083834c855f156c5b080ff06bd075e5b0855b01ff075c157831d059e0b2c07f83ac871b18cc41942af8be20ab4157849919e109261248bc083ab21342af884e820f327c1af831d00fe211c1a3838d0c6621cc419888b110620041ed8395091e13cc41f8351054a) (q (ReplayFast.packedGroup 6 0x5e40c6819d12261a443478abd17222d1c131892d0eb624e2089c31f0225001e0368273063e001c5b0894f033711e4089c27b09ad001e0368273063e044c4a2806d04e60c7c0a8829b070201545b08955121203340bc819d0d22001c4ac817f892a2fe2003c751003a37dc4978203000e255a089c06d04e60c7c14a8193128a0154049406d852201b414a85190127047c5a48017020101b61488273063e054414a829b024a040c0898093018a02f4064819b140a2674036815f0116135c4f1842708f211f45018a0d074e05fc37b867d0e0604bc20383210ae215cc69489f282ff2cdc5e589ef0406282a089c31f024a0a44139815105360074572864b0c9a194c37a86590ea6339c0ea817f00de057c26b8495053e11e408989f7140a266c50080550f9627f41fb8a07000f14942e18567000e1592089c1ab005e2f6403d8a0302260e9c4ff8bcb07ee282a0d5c999074e37bc5e589950406267a0bfc1d519ce2b9432686590c9619ec1398151052a0a4c0d58d8f0c4e0774103817f0561081e4f18bd9132505fe14f867b009a05fc0978b910642098c0dd89f317b2265a0eec34b02de135430a8d8f063e049408180fd02a200744fb8a05133627844df80550f9604bc5b0809513fa0c840ee83ce835707546738ae50caa1c5c18f812502060a441398295053601b404584d7092a109c22a84790356317c50241ab852a0c7c09281030536022c213816706a22b9432a87170c961bbc33d86710dea193c0a88293050209dc10383a7198a354414584070956129419289fb13ca13d40fe8aaf168e04bc10e81ab04d5081e45e89df13ea081c5a3844713da080c1fd428b884e0e9c66284070ae216842b9848503da27ca13bc9c1137a270c24283a7198a168420341d599ce2b9432886930c9a196432586ef0dea0c7c0928103052209cc26c8151052a0a6c1c0819d051605dc0ea89b916c2135c24a8479064a0ae44db808b198a3544213852d0c8e09da0eacae50ca21a4c0a88381033a02641458ce70c9a196432586f5063e04941488273053601bc0af84d7092a11e415c89d513b2262c4e887cb1bde27344e483f703f6275c4e2852503a90ae615c899113120e9c6f78bcb1306080c4c742b9805e01ec4c3842b13ba274c1d38bcb07ee276a158c9c117b2260214fca09134200bc5eb8a0c8533170c2424291863e09ee1a581ca84e70c7c1a5807308ea072c26b419b818a03244e040af80de02bc24b848c804716446da83130336008a138c5310096144c51b842b136105ae1a5816a84cf0d2c66b425f94fe2b5a127c21918562b5a115c0cd164907f6029806b08be19920f6cce90455076e0d7801d03b507960e181e483d7070c5a841e5803a20320f1c45708521dfa0eac5c31c12192c32987010ea616b42b38571014506ce1988bd0823719c437a84a908ca372c63f40ad806a2c446d180c513dd02ae50c8465143d015600e805506c2046a02ac055015a07cc08d806f015601cc18082eb037a0dbc28c8187064e3464266829f0c32305c1de81b30c661e743db81e50f1506ce3d187bb03ca1e3a056c11b00aa36d40564055823601543e187da815b02bc0568dbe8237007408d416b8bee05aa08dc84703c6211c18081fd00aa07c40f6881900aa2214180887502362184446848f03d622240d981d50c0613d45d6884083d7182c0f582ea83ab22344478803111206cc09988408367182c0d9411b8ade17dc305824b174613ec2c883cd0792073404a827b06b6046c2fa8215198e07520f6c30103da211c0fec56f0bee182c6b38c3f06de10cc30d8095004609ec3a780171a260d6c27d81f683db015468241eb8a0607cc2a4836c804730941b781870046064c6988d6283670ac41ba81b282d713540b541e386022e6a0cdcc3f06de066c1b383ee80473094219836f187e008c27341c98c360e6a0c3c433030d066e2728c248047008c68b405580aa066c3f3819b00aa30720e3c1c30671066e423801d060204741338519199e015464f83c509e2066c2ae86371032200c3f781e31081066e40d887b0f621fc40f58842823b07cc08e8c3f06de0d9c2a2418789ce309202ac01d00a904d626b853a80ab152c423813506020154319863119b6327c4398343100220fc0e181ea826b099c4234109803a001a014c48b1505001e00380290212028c5b0855b0aa218241ed819b04b2071c0e481fd052100a600380290146156c08485510a020d2c30485b51b36066c12c862b09a607b41b48a6f0b160d8c309829918a204d2014c109000e028c0428109000e028c5b0831f0051056e2718d408053164c26a834b199e2cac1ca839b14962934138837302b6097c01280fd0052104426f415b8b26292c538815b092d001e1438006826b061c2fa400782120944003408589aa166c127834b17aa31ac2f38135149629440428bbf1afe039412f8273072d097e69280d70c4e2eaa09ac369026a3324274862a800f0bdc1b98109058a13541a582fb07220c7412f800705a2057c00d400786d20dcc26a834b190e35fc07e8a850572138c20784431a222e5c2f5862908f60fdc003425f86e60c7422a829b07220da45b084d506960e040a8861f14962f5447188b902b607bc101820911b6235444f88c900d2097c0198783115e016c0bb8bc711650bee110810885a305b407b82d08573) (ReplayFast.packedGroup 6 0x41f88a2107d2285c03c8a1d017610bc4f58929004e01f451180750c420eca03ec45d053101d650b8079143a10bc03a8a210002029446a85410a8e01f422584130b6a189c25884c301460be44f38853186220a4063810f138d01f62608412800301e450e8a1f000213ac4f54001943e00044d289eb125205f403c8a1d08b602ec05480d30e2a1cdc2418427085610bc50d8a17188212c426e402781a61c52000c07d1432287c0008a1b125201e450e8a1f017e009c50b40bf88b600d465a4027943601ac4f580d11426014c03c8a1d004e284412b8337015f173c1fb8a20804f011450d89eb01a2284c03c8a1d004e02bc1238afd03b502be4948e09141d009e0be805300f2287422d80bb0c96194432a80db0d261c5c2438283034100064f5817d01a2284c0298079143a116c05d80010c96195432786f50e2e0bc40138483019e28441ce84270646288a000c9eb02fa0344509805300f2287422d80bb11aa00042418e01019e109c5108a23017e284417880af158e009a05fc3230c7e14dc61b40af873e0fdc50b402780f228740688a13019e288c22d80bb0906109c61689eb02fa24a405480a511aa0f543b384a90a42271c31f8a1105121ce426e84b1076e10742fa80270c16047a000c9eb125201e450e80bb0002034450980a911aa096c12e8257142a288c5088585015e107c3118c36815f24a403c80eb143901f603c8a1d143e116c057807d14360ec405f89a501a224a4509825d04ae03545118a110e2a0c8c32780eb887a03aa05fca1f017e24a2069c64f167902fe03c8a1d08b602ec59e86550e2e02fa03ec079143a116c06987150c9e03d450980d100fa269207aca87125103ae6d18a1681a701e450e80bb090610ac21489a5142e03440698a12815f01e450e8a1f08b602bc4d280d11252284c0758e0101aa288450d83eb03c6285a075c92913d601e450e80bb0003013438a87110c9e002c0008b1081ab01e450e80cf1c02288c51085391ae902be05789ea81a738041f58a20815f019403c8a1d143e116c06980af0015034e03c8a1d01761c4405fc483085e0fa450b40af809a24a203cc0d3134a24a403c8b3c813f05440aa89e701ca320a03cc079144627ac06989a5017602ac05789b307da027a057c6510d26056456f40ab82fa05ec50f86271429027e50c86510d2601e45118929009a27ac06989a501aa284c05d809f08be02ac50d8627005a28544f3838716c9027e3258065019628543138a1f023604844e340799252034c4d2802f01762c441f68a1908ce027c50f80d514260974494804d01a6269403289eb0176192c03c873f02ee279a04fc0d51426097449480d3134a00bc03289eb0176027a03ecb3d125101e632686590c9602bc50b80d514260974494804d01a62694017806513d602ec05f80cb0e7e28540bc89c701d601f42168a1b098a353c0a7815100f20ccc508407d80fa01ec119815117ce284205fc46708c6286450d848b186902be1f48a1908ce0354509825d1252034c4d2802f00ca02ec58d89eb01a6035405288d502fa05ec0bb8179143e28544f389c706ca2f1c25e84c305e604841ba8b791a1a37540d8820e813f11a40be8b1a81332ee440d40939a861b1439586d9172a0f2c5d0408b8fd203e4415401380aa088c40a882f06062112002c4670a5e2c8c6238013000a36941eb406d80d22d3a003c31f06960a6c1498007072a0654057847e80af031456e8ae6800f09cc18f806d000e015c02a8b610336248448f891d08ae0e9c04589250126248c1048203122e1dac48c40938b862f2c2928cbb0dfa04243a9856680af001c036831f1235001e036831f00ae001c4a18b610335001e02b800700da0c7c0a883810116026466280930df61a4c4a38a9302f6250204cc94b0a4a14bc4a482031251024e0ca831f000e015c0368151052a0e0466286fb0dfa1a4c54a8099128e2a4c0bc80931205026604c8a93128d0266169809902f2079c48182ef1251022e3138bf880af0c7c14d8b6102fe0c7c1a581cb00aa063400380570d222b1c6a88cc50d26022c066845f074e014c5b0819b00d601b414a8381012602fc1fd83bd01ea027c0bc890f1796243207ac0550a421b5456380f51bee2f2c131893281eb0a5402a80930c06148413982930702257c48783f50a4612940fd8a4103f2249c49f81b70b1e33a40518105061e0afc60a40bf8d221a5438b86d50d1e033422f805300d6080c1fb80bf02f21cfc089894d126a35ac16c80f482271a445638cc50d2a1c5c6fb85a51ad624aa05fc90f1bee240202bc08b019a001c0c6845f074e0154036831f02a20a541c08a9302ea05e40498125065a243c0af88f90856015c5638df717962404101890c80af196c38a80c3120a12141fb80568117001c0c683a700a601b408980b508fa25740b386910702054402a831f052a024c092890b02f2067405f808b02be23ea0b3cac71bee2f2c498820312b5022e0bc810312ba2d840cd8273063e054414a82930702245404588fb1b1e02fc0ce868f199e2e440dd82631275022e453834b052a0a6c149816701162aac59583fb03da080c49d8aef1261044e5b08112831b2d840cd806d031a25420cdc31f0335063602a8b61000e01b418f8151052a0a6c1c080cd199e2fe40ca84950a3e024c23c84e3024a364c483895301fa)))) (q (q (ReplayFast.packedGroup 6 0x28645b0804f000203140bc8d7d15a62e04325844d0cf61cfc3138255142a02e41a9818f025e279a017c00b08de0fb450c845f0056285c494803514420e840358001005e192c37a86ef198a14842268627142a27ac0658a1316f615c408b848c805f0184494402b87e6002a013c0cd005e2cf432686510cb21a4c03d8bd9043e109c06a400f819a2b3438a400b943a000409089eb1252271c026800f14320fa41f88a171442368c5b0864b0ca6193c37786c30056287c00a89e700ce002c50985cf004e1ddc4d28a150082066424a8a228057368c32a87170ca21a4c06684eb08b6060c3bf815100b5005623c802d031e286c07684e68017368c32686f30c9619c45b08035143205e402680cd0002235403380df02c22abc303804900161cfc50f845d08ae288c50d8495046a0ec450a82dd00ba00540d2802b008e040c507805b007d01761d183a515c101266d1864b0ce22abc32a87170ca21a4c01a81790002095404e8049142a08ac2758a1f08f2154a024c00106ae09846be815102aa26941218c12801f27ac09089c702f224a40268a1d019a116402e84a9143e01d402483f716c201b44f3806700f21a44332800f142602044d284ed043d003e000800f04b6288c24a8a14810301d41fb800111aa05941084079959a24a2036ca2112520134016818f14362b345b0845900021c540fe8255017211f4511807d00da0974213842b1422284c5f489a480eb04844e389eb143a24a402e84a9143e11641e880cd0002285c1fd80351b460e7c5c0855b0c96193432a864f0ce21c5c06389a500ea279c0af80f3005a304c594811080eb017425284ab02f20134066806701be2abc00a82a709ee1dbc3a686d3197a0b8a02dc001084e10bc08889a480730e9c0fe8cc5080e09542d285711446189c6c34037800211ac2464027885e196c38287150eca00e413f822f0466283c5118a11035e081413c8229143615c471a4001804e2694494804d01a2284c02d8a1f13d605f403c8a1d09d601d422d8001017602940408a11006e08bc573822d0c96194432a8a150d261c5c0d981a10ef2279c141830a810301340be845b05e2193c5734037804e2694494804d01a2284c02d8a1f13d605f403c8a1d09d6116c00085f10bda17cc05d80a711aa06e4113838f065e279c50a8067070e2a82013c05b143e27ac03c8a1d09d6116c05d808109061c4c32c802700f600bc4944027806e26cc4f58075014a05440aa8026810301e450e842f0106285a01bc079143a016c50f89eb09d6116c05d803702b2020450b80830cbe01ea041c07500f2287405484270856310450d4075896201d404189e7013e2694050c15513d5027e02d80010be612c404184cb09a2187430c84cf13ce01d40a880a113d6054c4d980e70082365c08582c9055612d4156841b01fd020e03a815100f2287402d8a1f08b6000405280f105fe051c50a83350312284404189a501a224a450989eb051213ac1c386930759020e000807502a20bfc50a80f1014a051c19a8a1100b6287c0c48079143a116c05d8929009a034c709407580ea27aa040c42f0cbe030a03ac05b143e05f403c8a1d09d602ec0cf805b143e05f403c8a1d09d6116c347873509b9016e0008079143a27ac0758075142e24a405680350c96193433d865901ea279c04080c300b6020c4d240818826027c4d289eb01ea279c0a989b3008200040738075142e02fc03c8929015a192c3778081143a0284258840514360ec425a810a81eb01d450b8079125202b432586ef0102000450e80a501e205243e380f4813f01d450b8079125202b432586ef010227ac0008a1d014a055404f89e7143603c40a480ed89621012040c08113ce054403a8a17000227ac0758079143a24a405680350f96192c02d89a50cf6020e0688a13070e104c50a84b1051e04c406f89c68103054403a8a17000227ac07585f10bda17cc03c8a1d0176029c46a8929009a02b43e5864f134a034405f80810106284c1c78c351422286c22b82f080eb01d449440eb82f605e450a828f138d027e0ac809e819f0a344f3407593d603b44e38179009a000403c8a1d01760fa450c8459019e03445098ae70c9e0bc450881b900ea01ac0338a1b13ce03c4004407593d60fa450c80cf01a2284c02680ed138e05e403c8a1d08b22b9c327807513d60fa450c80cf01a2284c03c8a1d08b20134065864b01d503b602689eb000201e450e80bb014a0a3c076811f142a0acc09089b300620fa45888a190c96116406780d10012284c50d806b019503d62588405143503ae5738928815f115c50d409f813e26ca013c11513cd000600080af004e28644f580cf934a24a403c8a1d08b202ec06986910e2a031c50b80cf0906087c213842b01ab279c5fd8a1a819f01e42768a1c818f11642178c5e815f24a44f58ae700f22874000802713d602fc50b80d11426192c32987010d8602bc1fb8a210eee28543138a23089a0d72057c001004e02fc50b80d1142601e40578a1c817f27ac0688a13125201e450e8a1908b2014c05d80a9014e00d45c08b110a42192c32a864f0dde1c5c05f85cb1446189c2df8a150ae205ec70982751422161450d40bf80f228744f580d11426116402980bb1ad6286c01689e700ce05dc0658075801e28543138a22804f0fc401389a501a2084a013c8d50152) (q (ReplayFast.packedGroup 6 0x19c035806500d21efc3dc8b950e661a3404087a7003a0da43d08ba719ce1e32040c06b00ce01a43df87b9172a1ccc37185d1003a1e82034c06700ca00743e987a101061e9c2e886e10d1601a43c68ba70f7101a600e87a101061e9c2e886df0eb21c34359806500d202043ec85c9173a1e5c3f080850f6612043f24081869600742fb8080810700741a0836904021ef4041878d027a2df45cc8ba9026e0cec315830d0b0a07fa041c7a100ce01943dc80f90e5a2e9a040c43118b900d6319801d006e00d40e18847021201fc0c8877d00fe0154308826f0ba6304203dc4d118d501c6038803680f304240f8407580aa0b4c51389e90d3e28aa039c2c3006d01c656b838480df0384431882680db158c1e2405d877e33da02dc2a10811013e09f8296809b13440ad404982820dea00cc0250031011e66d881a808b17a40e8403f81f2124409684b917fe2eba01ec1d3001900e602a80ee806f336c40c4027804e0252005c5b50c12325c005403580aa04240774031838613cc151821915aa2ef465586cb0d8a00f435987590db2172411b85790afa2d040608157085a09a423181810c8900be60389cf1a4d007e00f87f4805b11e45ee402b825a024a013c0250289007e0f28836802f007466e401584320a9430284f50b4204cc2998122801716d41ed86090015003e02a81e0801713e42c8841508e62f8c13240098922075a000c9eb0012000450b40098012286c007800b143a13ac01d89288003002c00a89a5001e287427580cd02fa000403c86910e2a005c0cf400b801e05f40048a1b001626cc00f8a17007a009c1f6892914320314588864f03f9009e4948091001626cc00f8a17007a002450d800f08c22c4432583ed14322e0408d89c707f2009c0158a2114262d8406c844c8057002450d818b1ab6013a013c00104b6095c12e8a151422288c0388b2e803f007c01589e700de009c0c589290012286c007846102fa002c4d98001009a00c40628b110c96194437a86ef01b61a4c12a819f017211c42368a2314320e9c6a88cc509b6169c2054027801e002c4d989c7125200c40628b110c96046c013402b801e002450d800b136612cc02d402787ce286200fc00b136605440ac82411349005e0a8802b1719003e0078a1e802b002c4d98159004d003e00a80091436003c50c83a708be014c00589b300020fcc1fb8a1d12522884066803116222d8403c864b0d221bd41eb844d092a28540bd8e1314220c34276803e802b002450d800f1432117c029806b001626cc0008a17002a11bc1fc8929144203145c08ad316c2113432580ab0e7e095405c818f0326279c4e381530069005650b80091436003c50c83a708be287406684291252368c5c0864b0caa193c29086f50dde1c5c2028407034e12c42d08a230c4211f418a8038801f002450d806b001626cc1f48a17007a0e841f68a1d019a115c21483f1125228846d18c610c961954284867b0dde1c5c5078407002a0c442b889e7142608fc06e8177165a2c6c5e7821b1421002600789a513d6002c4d98159004e002450b803d006e109c023400f805a10ec50e89eb002e287c275845b019a109c0074017802e28644f5800b136600bc1f88d7513ce24a414684b104b2299a00bc9eb005a10ec50e8427001626cc00b89e700ce05dc0a9801f00ba012402280730002095405c8195142a09a4130825b1446284c2c28243049a08a202ec00b136627ac00b89e702a605dc0338049008a00b421d8a1d087e109c004807300021ed40b68345003e095405c8195142a09a41308a230b0a199a00fc45900a603345798637154d005e0168441087e23540b18045000201cc024818f017213143e382e1002e021c1bb801e809300b421d8a1d08b227ac0668427143e13ac007c483001e24a2022c02d0876287422c89eb019a109c00589b308ea103c50f804502fa13ac0cf848302a2054c38889e7023631144e3402d809227ac00589b3005a28645298c350962279c02dc28d125100b64948037143a11640048a17073e014c02484d913d6033400589b3007a0ff46d18b810c961bd433d826d0c0600b44f3806701ba05dc0a980fb02622cb431e8a3d09260a8c27b8a7a809327ac01b8a1d019a287c0be84eb008a0684494800f191501160048a170d22193c6d189288013002c4d98009134a0124013815913d500261d5843d008a0f3c1fb8045000210f40448bf7039e002402e8c4309a6016a02ec3f707e628741f48a191252032403c876108b228840228001087a022423a84770276288c22684230b8615c42d4405b800210f45fb804501120eac20f834f11aa3452027c00b1366062c06789ea804f24a44f58a1d009e13b4013404f943a285c3e58928809310dc01b404185ca02da01fc00b1366064c0c789c713d6279c0a981828077368c57681e2805f35d46f383f104b100ae213843d015e120a013c0bd167a009c3288a1f0d260ea2005c00b0056285c017803f02a20104213843b134a00ec023c929167a02f456d4041801600dc017403f805e002c000803f0876044201fc92900160fe44d2800b005e11ac000803f01ca279c2468b3d0c9a196405e802b142e00ec21380a100f500fe108801d191d00be090800b07f2271c50d802b142e002c1f689291432117c174800b07da286402784a9005e287a01ac46f006a) (ReplayFast.packedGroup 6 0x24005c001108d00262f48019007a002431b800b1109002664f803d006a002400c8027002e0c2430483c50aba17ec2f08637108e21d403d848f06f2200a01ec86f0012006401e80270c120f1427a8896807b00d400c8009002e007401e887b0132123c6018d02807b17ac2688d39009a04dc42384d7044100d630584a08033182c2508609078a006464f887510ae223c01a8063110900d62f480350ade365201ac019111e21d464f848f002e0a840048609078a17844018035111a16444238139011206f45d1403589ea0cf44238757063e04cc667838480330e3400b8019193e0a8430483c5009e18dc44984f100b9008e44987f10f62150a00ccc9f071a006453687230d1a1c7c3868009002e17840118591108e0c7c09c8445009e0ebc1c5843509da3712011c38d003218241e285fb0036008c014cccf108d008e01a806a80370c7c4234019877a0e3400b824b091e18241e2860b0bd217b431b884700420c7c27a856f19c607d419e80190a36186c40286b1055206f41c982f505020d7a004c0230c16128404388470bf618241e2801710ba006c00484f10542136c3b78727095e04340958719063e049407b8bbb193d002600d8249010e006c682801700360a84004885d0052136c30483c50bf6008427a84b70806013a01ac4f5004100a600b801b09b60a84004885d0c120f1430585fb0b2215bc125874f077a0f1c16d8c1514f2011429585231449006e00b82a10012217430483c50bf6327c43f8857003613c427a8885111a16443ea856f1a9a092c5d1874f037a01040448cd1020d006e1508c15077a0efc442824b111e22342d085768013217400b8609078a007430585fb005200f402880130086327c41a888510fe00d400482a10e32200c24e81c315f603dc04482531091004e42e885b105e21c443b82a119721ae460a86c50e321cc41de849d01ee03e43f584d5003605c40098cf90ffd010e30483c5005200f402880170c1617b4021882b1062014c151881f00b22eec38c872b15b2049c3ca863a80b30a8c40f8ce90115014e30483c5005200f402880430c1620ac42e80170bf61ae43908bbb01ee022c26a805a80a313c427a88908087005c014801d10ba340c3948721067a1d5c39782a1007a109c30483c50c1617ec04384db147e2b6425684af07fa037c1e8805307a601442ad8059008618645dd80f701f20e2c02dc01b108d014621380170c120f142fd805100de010a028c60b0bf630545dd83bd01ee03e41fd84890916211c1c58b61063e006c25f805080b3340c390833d0eae0a84213855b07f20fdc0218dd1010a2eea021c86f10ce21b466c8339056e06a40e2809c807b17a4005403590ea20d443f8aa9111900a62f4859319ca00d42c9885d002e18241e2860b0bf617a401e888f0fce20ec43d889311020a8427884db067a340c60a84b70e5e1c8439483bd07fa2b645dd84af0b12049c5dc810d0c4200a4033403d90de00d664f80350c6e21d201ac85d002e18241e2860b006a020c1dd403589e2021c01a8637001320d419e8d030e5e1c8424e800910d500d631b883510060a840e340278bd217ac06b86211755008e1c68874801b20bc43d87ff00b621da000c027007a0034013800102d600d40138059004500d6051801d06d5008e01a800d804e0f0c000400b8b2e3392000c00b001a10cc1b7831300022fc41cc400d804e0034040800b01460282005c00b004e0034040834700fe17dc00e859109f608942ac802304f9000600580810146009c00681cd003a010c659807f02960d1c1c0805508660dbc61f831303ee0004210807504e2013a021c09106e60dbc5b08027001a07641a5808100fe002c110831f008601cc30c809f09c203f40b48124813f088410481cd03b217dc28b849901d20402048c02704ce0032040c0270122003203fc02700fe0f6404083710c46352c5f1800c81030f6403f85e9013e009c2c8800b001a08941a38559042a0ee4040820b0731027e013807f010716442f48ce48103164412282090a3901fe305801d050e007400586090c16028c2fd86110ef618cc3188cdb004236c40408873155221f2039c16f185e05ca01ac00b0166061a013c0731ada18cc31881f1006a2002005c7cd004e002c1b78366804f009c27284e3097e04d203cc007044101ce1b78078804f3094005c10903e200f4013800b06d2370c10086190286020c18f84d70359009e00583691b860d041f28026801701fc00681bd007a027c00580a300e5027e03f803d16c2003418f856f039a02941aa80a30a22145404f8498814b003403f80a1837a01ca04fc22505b61064109831d09ca0dcc08c407f8a3201fc3be871b003a027c1a14073803a01ca04fc873193e114c66d4073850e00740398c728023180c0084059862e016203fc07f00aa31ca032c5f7059500c60328030813b01941e0409580ca077a02cc4f90bee18342b48b6100b207cc1188c5907be0db2049c3850c660e22044c01d006e21d464f85430fdd021e0438089110101ce319877d0d8e01ca048c34106d2335a044c63310f9021e31882cc808307342b7859109f6092c11283830081021631b80988107138c6d5862e80e700dc40e8072810318c4253406b99ea005c151838880d30c64127406787de188c0cb406580ca171c318806580ca1eac31c87e480cb))) (q (ReplayFast.packedGroup 6 0x1f403982ed1ac2001c30d829d1a4d0016005885f003a011c4238065001a01ac5dd8c5b0e460c0402a86cf088a00440028012801b0074423804705da003c00640158432211c1a58065001201e418f81a30112008a005c08100050016027807b00ee01ba001c04d00060bb44234003908e007400a8065064201545b08301000a0064010803700b2014440e804b043200a400f8bf900ae01dc001823b0d621b2400581b4800701dc010821906020c840de82c107320a04694808d0472269c00186af05aa0b5c3aa89a3130a15e410180e309de373c28d402980b20064010806506a2349c36f86b30eb204cc0398609005206f46b0861b030a0abc25f802d18c900a610c823b046e01dc140822100ad005600a807300520d2c18f8079034500a600c802100ca014400e803700c60054039811d0096086403380590642015c03b802900e2097c36586c506a20d6435987590db2007c11d8239174215ec0e081bf050a10041ff8128805300740058036802b005400c802100ca014400e80370546168427a824f065603dc093800b069601fc0b6401580320014010806500a2007401b82190546016420180150eae1d7436486e315ae2b545d080f7037a049c096805706961464025802900e601a4042402999de358200fc59f0b42021c31540158042100c0328219064204cc52280730b3e1824632856b03de328c2e08a28800b019400e8019004201f4002803700ce01440188034800b01f400c802100ca015400f8073000a012c00a8050803f007402a8019004201f427980650642182401b8059103a014410c8097004600bc03c875d00ae1adc657401980320c0402a801d007201941908063088a01040288037103a0164014807d0386327c005801e8053007404180368033211c176806506420074423802905460144015807d0812070c0398ad50c1216d42808c270d8a18ac36c83510032085c2c78d9f08ea186c0c2851e8057211c0148591005600ec041c05100b2015c03b800b002500ee1a5803a8057211c014806300ca00ac0208056805700ac64f4029803a00da00dc01b0051019603288468027002400e84fb0b22023c009406587b2024a019c0330079007e1df82c70bba1b34390801e80c3057403e405b8386005a008c07d00de005c0e18011058e18dc150804a802301f40368047195a010a006c847057a018400684fb0b22023c041800900c9003600683d900910036003807d03860184029805b15aa1b2c359823d050207a4029800700fa070c56a86cb0d6608f41408caf042e0c7c0e48d9f00e60044006406180c20102007c01d00c20104007408989ea01ca043c60900e5021627a8c3b1845020e02d805300d60aec003403b80fe00ea040c63700bd01fe2698086805f0a8c017404585460a8402240238c5218b42cf814c8023004430181c30a0e08bc15182bd193e123c19c807f00450046278804f193e0efc008874103d501fe42384f1054600040108c9f0012123c336875f0eb21b74017400b8016368203ec00b1a0d0036005800c8047002c011407b80160e2a00bc00b002d01d6005809880e7002c1e2406f80160eba036c00b0f6101ae0058bb880d3002c680406780161f3a031c00b0fa9018600587e680bf002c43d405d801621d202dc00b10b10166005885680af002c3f7405380161fc2028c00b10050136005888e8097002c41a40498016210a022c00b103d010e005883a80030d2c26a800080830d2c18f8bf900f20614004837307de18a2000c001165500f60008c6a8077000430f403589e62b5c36586b30546070c0348c1a8067134404340278002293a00fc3bf05fa0b3a009c0650005001e0058804800b157403640018036211c1bf8b610026080c42383810026156c30b820d04120e54020803507ee0fc41fc8001119e226c46388b5119a232c002865111a61a4c31389a911a1000614a8001000e227445088a307c622aa003c03300c2192c556801f000e22dc45e80051189007e46b8027189223ca003c0c500660184328869305360a541c086150bee184c4d4801f000e11d401e82e7013613b418d401f91ea23646f788ec800311543138477000200cc00f88b70086235a000c6130c2a112444c88a7114222a445284eb0852000442b401f870200cc03086510d26007c45e88eb135223b200fc03300c2192c37786f5003e230445d88c3117e2d2c01d84db0809007e01985f7018a010c47388f1170205f404a8001003d010e03086510d260e044d488e911de02c431b803a8083211c30b8438807b178c3098da88027004c423402585ae29ca009c035063e004c30b8d67016a0a6c14a82930bc200f4020802501b2114431440418bc200b2012c89f11be109432a87170c96032405a88e311ba0fec0208025159e047c21388af00fa046c472847d11c1004e18f829b052a0a4c30a861300aa00d405a803d0026001c228847908ea0b9c1fd8acf0081004e02a829b006a00f402480b5063e0a541c086150bc2184c2f280010c52333c01683c501b216dc23b83fb002e13240438041004a2b3c009811f05ce230c458815102f2015c45440418bee17e4025805e80270ef42fb80510bf20094567811f0026049426d80f7100620744428be1111900f605a83e10a8a32fa01ac31f0536185c286402791ae23cc29788ea803300dc5a083848013) (q (ReplayFast.packedGroup 3 0x217c423801d0012011c0038349006604b401f82df056a0ca2003c01d000a01d442f800d001e008442f8049000a014c00e8009000e011c15187190e461b6439286cf1a4e350c1a880550c5a017c02184d9091e0092007c00310be0124002801d00ea003c1e1807c801f011c03681b50d9a1c84006cbbb00bd00160248003108e1354002807d003a002401e8047000e0004151802109e6002e10c807900450016001816b108d000e0018637001600140108065003a011c151884704a20054003400b800a0084005885f091e019400e80470546211c029806b0a862eec62d81bd0e321c8418080550db2010c68184f309ea) (ReplayFast.packedGroup 2 0x2e006c0498007108e0bb40288c9f000201ec00182a300ba150c0de805b00c10006002884719d21464022800d0c6e211c001816b00fa000401084f3004e00240058050801b33a404940078c6e001642f8847000a0d04674801d199e011c03a83010872010c602805e800b001402980490006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22002 : (runProg 6 (evenMask 217) (s22002,get4 s22002 0) p22002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  intro h64 h76 h80 h84 h100 h108 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2283 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s22002 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5295 u112 112) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1001 84),(R Z7468 u80 80),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1877,(R u57 Z3022 57)⟩,⟨⟨Z287,(R (R Z5835 u120 120) u124 124),Z287,Z287⟩,Z1182,Z2044,Z3446⟩,⟨⟨Z472,(R Z6751 u68 68),Z472,Z472⟩,Z1394,(R u121 Z2544 121),Z3661⟩,⟨⟨(R u7 Z719 7),(R Z6902 u80 80),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1606,Z2757,Z3864⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5434 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,Z7595,Z1046,Z1046⟩,Z1921,(R u127 Z3254 127)⟩,⟨⟨(R u71 Z318 71),(R Z5998 u68 68),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u57 Z1239 57),(R (R (R Z2162 u44 44) u46 46) u58 58),Z3503⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z6788 u68 68) u80 80),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,Z1447,Z2613,Z3713⟩,⟨⟨(R Z783 u12 12),(R Z6945 u80 80),(R Z783 u12 12),(R Z783 u12 12)⟩,(R u1 Z1666 1),Z2826,(R Z4307 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5570 u112 112) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1104,Z1960,Z3319⟩,⟨⟨(R u7 Z337 7),(R Z6330 u80 80),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1302,Z2332,Z3548⟩,⟨⟨Z638,(R Z6839 u68 68),Z638,Z638⟩,(R u126 Z1530 126),Z2651,Z3775⟩,⟨⟨Z881,(R Z7197 u80 80),Z881,Z881⟩,(R Z1734 u36 36),(R u64 Z2883 64),(R Z4651 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z5772 u106 106) u112 112) u124 124),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,(R u7 Z1143 7),(R u7 Z1992 7),Z3382⟩,⟨⟨Z410,Z6558,Z410,Z410⟩,Z1359,(R Z2427 u63 63),Z3595⟩,⟨⟨Z685,Z6884,Z685,Z685⟩,(R Z1577 u63 63),Z2671,Z3821⟩,⟨⟨(R Z938 u20 20),(R Z7301 u80 80),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u100 Z1797 100),(R u121 Z2949 121),(R Z4715 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5320 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1009 84),(R Z7478 u80 80),(R u84 Z1009 84),(R u84 Z1009 84)⟩,Z1895,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z295,(R (R Z5845 u112 112) u124 124),Z295,Z295⟩,(R Z1205 u20 20),(R u100 Z2057 100),Z3454⟩,⟨⟨Z483,(R Z6758 u68 68),Z483,Z483⟩,Z1407,Z2576,Z3670⟩,⟨⟨(R u7 Z725 7),Z6910,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u64 Z1616 64),(R Z2766 u125 125),Z3881⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5462 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1072,Z7676,Z1072,Z1072⟩,Z1925,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z322 71),(R Z6018 u68 68),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 Z1265 121),Z2207,Z3519⟩,⟨⟨Z602,(R Z6808 u68 68),Z602,Z602⟩,(R (R Z1470 u30 30) u61 61),Z2623,Z3722⟩,⟨⟨(R u1 Z817 1),Z6987,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u65 Z1689 65),(R Z2846 u63 63),(R Z4460 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5636 u112 112) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1114,Z1971,Z3337⟩,⟨⟨(R u7 Z341 7),Z6362,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1322,(R Z2342 u125 125),Z3566⟩,⟨⟨Z647,(R Z6846 u68 68),Z647,Z647⟩,(R u126 Z1541 126),Z2657,Z3782⟩,⟨⟨(R Z887 u20 20),Z7221,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u100 Z1750 100),(R u64 Z2887 64),(R (R Z4662 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5780 u106 106) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u7 Z1149 7),(R u7 Z1997 7),Z3388⟩,⟨⟨(R u65 Z422 65),Z6618,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1378,(R u64 Z2462 64),Z3610⟩,⟨⟨(R Z699 u80 80),Z6888,(R Z699 u80 80),(R Z699 u80 80)⟩,(R u127 Z1583 127),(R u100 Z2695 100),Z3825⟩,⟨⟨Z943,Z7357,Z943,Z943⟩,(R u108 (R u100 Z1846 100) 108),(R u121 Z2955 121),(R Z4964 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5345 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 (R Z1020 u68 68) 84),Z7568,(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,Z1900,(R (R Z3095 u44 44) u58 58)⟩,⟨⟨(R u7 Z305 7),(R Z5858 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1210,(R u57 Z2089 57),Z3471⟩,⟨⟨(R Z514 u12 12),(R (R Z6764 u68 68) u80 80),(R Z514 u12 12),(R Z514 u12 12)⟩,(R u84 Z1422 84),Z2596,Z3689⟩,⟨⟨(R u71 Z748 71),Z6916,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1637,(R u126 Z2803 126),Z4212⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5486 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1077,Z7752,Z1077,Z1077⟩,(R (R Z1948 u46 46) u54 54),(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u71 Z329 71),Z6222,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u121 Z1274 121),Z2295,Z3530⟩,⟨⟨Z621,(R Z6813 u68 68),Z621,Z621⟩,Z1485,Z2633,Z3739⟩,⟨⟨(R u65 Z847 65),Z6999,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u65 Z1698 65),(R Z2850 u63 63),(R Z4543 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5650 u120 120) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1127,Z1975,Z3355⟩,⟨⟨(R u71 Z363 71),Z6390,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1340,(R u126 Z2382 126),Z3572⟩,⟨⟨Z652,(R Z6864 u68 68),Z652,Z652⟩,Z1553,Z2661,Z3795⟩,⟨⟨(R u84 Z901 84),Z7272,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1765,(R u64 Z2898 64),(R (R Z4666 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5794 u107 107) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u71 Z1163 71),(R u71 Z2013 71),Z3422⟩,⟨⟨(R u65 Z430 65),Z6678,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1385,(R u57 Z2509 57),Z3632⟩,⟨⟨Z703,Z6892,Z703,Z703⟩,(R u127 Z1588 127),Z2719,Z3837⟩,⟨⟨(R u84 Z950 84),(R Z7424 u80 80),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u108 (R u100 Z1852 100) 108),(R u121 Z2962 121),(R (R Z5054 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5401 u112 112) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,Z7590,Z1032,Z1032⟩,Z1911,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z314 7),(R (R Z5970 u68 68) u80 80),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1222,(R (R Z2131 u106 106) u107 107),Z3495⟩,⟨⟨(R u76 Z520 76),(R (R Z6780 u68 68) u80 80),(R u76 Z520 76),(R u76 Z520 76)⟩,(R u84 Z1431 84),Z2608,Z3707⟩,⟨⟨Z768,(R Z6939 u80 80),Z768,Z768⟩,(R (R Z1657 u80 80) u128 128),(R u126 Z2816 126),Z4272⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5501 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z7761,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z1952,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u71 Z333 71),(R Z6310 u80 80),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u121 Z1280 121),(R (R Z2318 u46 46) u61 61),Z3538⟩,⟨⟨Z631,(R Z6822 u68 68),Z631,Z631⟩,(R Z1496 u125 125),Z2645,Z3754⟩,⟨⟨(R u65 Z854 65),Z7182,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u65 Z1704 65),(R u127 Z2866 127),(R (R Z4583 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5750 u120 120) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1135 7),(R u7 Z1984 7),Z3373⟩,⟨⟨Z387,Z6438,Z387,Z387⟩,Z1349,Z2401,Z3589⟩,⟨⟨Z663,(R Z6873 u68 68),Z663,Z663⟩,Z1564,Z2665,Z3806⟩,⟨⟨(R u84 Z906 84),Z7282,(R u84 Z906 84),(R u84 Z906 84)⟩,(R Z1790 u36 36),(R u57 Z2945 57),(R Z4687 u124 124)⟩⟩,⟨⟨⟨Z268,(R (R Z5809 u107 107) u124 124),Z268,Z268⟩,(R u71 Z1171 71),(R u71 Z2021 71),Z3430⟩,⟨⟨Z459,(R Z6714 u68 68),Z459,Z459⟩,Z1389,(R u121 Z2535 121),Z3645⟩,⟨⟨(R u7 Z710 7),Z6896,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u127 Z1595 127),(R (R Z2741 u54 54) u61 61),Z3854⟩,⟨⟨Z969,(R Z7451 u80 80),Z969,Z969⟩,(R u108 (R u100 Z1861 100) 108),(R u126 (R u121 Z2998 121) 126),(R Z5265 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5296 u112 112) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1003 84),(R Z7469 u80 80),(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1879,(R u57 Z3032 57)⟩,⟨⟨Z288,(R (R Z5840 u112 112) u120 120),Z288,Z288⟩,Z1191,(R Z2052 u36 36),Z3447⟩,⟨⟨(R u76 Z477 76),(R Z6754 u68 68),(R u76 Z477 76),(R u76 Z477 76)⟩,Z1395,(R u121 Z2547 121),Z3663⟩,⟨⟨(R u7 Z720 7),Z6904,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1611,Z2758,Z3866⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5436 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1049,Z7596,Z1049,Z1049⟩,Z1922,(R u127 Z3255 127)⟩,⟨⟨(R u71 Z319 71),(R Z6002 u68 68),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1242 57),Z2200,Z3505⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R Z6791 u68 68) u80 80),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,Z1458,Z2616,Z3715⟩,⟨⟨(R Z784 u12 12),Z6959,(R Z784 u12 12),(R Z784 u12 12)⟩,(R u1 Z1668 1),Z2828,(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5584 u120 120) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1105,Z1962,Z3322⟩,⟨⟨(R u7 Z338 7),(R Z6338 u80 80),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1310 u30 30) u58 58),Z2334,Z3550⟩,⟨⟨Z641,(R Z6841 u68 68),Z641,Z641⟩,(R u126 Z1535 126),Z2652,Z3776⟩,⟨⟨Z882,(R Z7201 u80 80),Z882,Z882⟩,(R Z1735 u36 36),Z2884,(R Z4652 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R Z5774 u106 106),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,(R u7 Z1145 7),(R u7 Z1993 7),Z3384⟩,⟨⟨(R u65 Z415 65),Z6562,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1363,(R u127 Z2441 127),Z3596⟩,⟨⟨Z686,Z6885,Z686,Z686⟩,(R Z1578 u63 63),Z2677,Z3822⟩,⟨⟨(R Z940 u20 20),(R Z7302 u80 80),(R Z940 u20 20),(R Z940 u20 20)⟩,Z1803,(R u121 Z2951 121),(R (R Z4722 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5324 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1011 84),(R Z7481 u80 80),(R u84 Z1011 84),(R u84 Z1011 84)⟩,Z1897,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z296,(R (R Z5847 u112 112) u120 120),Z296,Z296⟩,Z1206,(R u100 Z2069 100),Z3456⟩,⟨⟨(R Z491 u106 106),(R Z6759 u68 68),(R Z491 u106 106),(R Z491 u106 106)⟩,(R (R Z1415 u12 12) u20 20),(R (R Z2581 u54 54) u58 58),Z3671⟩,⟨⟨(R u71 Z742 71),Z6911,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1623,(R Z2767 u125 125),(R Z4096 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5471 u106 106) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1073,Z7736,Z1073,Z1073⟩,Z1928,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z324 71),(R Z6026 u68 68),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u121 Z1268 121),Z2209,Z3522⟩,⟨⟨Z605,(R Z6810 u68 68),Z605,Z605⟩,(R (R Z1472 u30 30) u61 61),Z2629,Z3733⟩,⟨⟨(R u1 Z823 1),Z6993,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u65 Z1692 65),(R Z2847 u63 63),(R Z4463 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5638,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1121,Z1972,Z3351⟩,⟨⟨(R u7 Z342 7),Z6370,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1336,(R Z2344 u125 125),Z3568⟩,⟨⟨Z649,(R Z6847 u68 68),Z649,Z649⟩,(R u126 Z1542 126),Z2658,Z3783⟩,⟨⟨(R u84 Z892 84),Z7255,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u100 Z1751 100),Z2888,(R (R Z4663 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5781 u106 106) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1151,(R u71 Z2007 71),Z3390⟩,⟨⟨(R u65 Z424 65),Z6634,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1379,Z2463,Z3611⟩,⟨⟨(R Z700 u80 80),Z6889,(R Z700 u80 80),(R Z700 u80 80)⟩,Z1584,(R u84 Z2696 84),Z3830⟩,⟨⟨(R u84 Z945 84),(R Z7413 u80 80),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u100 Z1847 100),(R u121 Z2956 121),(R (R Z5027 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5349 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 (R Z1021 u68 68) 84),Z7578,(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,Z1905,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z306 7),(R (R Z5860 u120 120) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u84 Z1213 84),(R u57 Z2095 57),Z3472⟩,⟨⟨(R Z515 u12 12),(R Z6772 u68 68),(R Z515 u12 12),(R Z515 u12 12)⟩,(R u84 Z1425 84),Z2602,Z3690⟩,⟨⟨(R u71 Z749 71),(R Z6917 u80 80),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1654 u128 128),(R u126 Z2806 126),(R Z4227 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5491 u112 112) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1079,Z7753,Z1079,Z1079⟩,(R (R Z1949 u46 46) u54 54),(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u71 Z330 71),Z6254,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1276 121),Z2310,Z3531⟩,⟨⟨Z625,(R Z6816 u68 68),Z625,Z625⟩,Z1487,Z2635,Z3741⟩,⟨⟨(R u65 Z849 65),Z7097,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u65 Z1700 65),(R Z2851 u63 63),(R Z4547 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5723 u107 107) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1128,Z1976,Z3357⟩,⟨⟨(R u71 Z364 71),Z6398,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1341,(R u126 Z2384 126),Z3574⟩,⟨⟨Z653,(R Z6868 u68 68),Z653,Z653⟩,Z1555,Z2662,Z3799⟩,⟨⟨(R u84 Z903 84),Z7273,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1779,(R u57 Z2939 57),(R (R Z4667 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5799 u107 107) u112 112) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u71 Z1165 71),(R u71 Z2016 71),Z3425⟩,⟨⟨(R u65 Z431 65),Z6686,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1386,(R u57 Z2512 57),Z3633⟩,⟨⟨(R Z704 u80 80),Z6893,(R Z704 u80 80),(R Z704 u80 80)⟩,(R u127 Z1589 127),Z2735,Z3839⟩,⟨⟨(R u84 Z952 84),(R Z7429 u80 80),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u108 (R u100 Z1855 100) 108),(R u121 Z2963 121),(R Z5205 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5415 u120 120) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1034,Z7591,Z1034,Z1034⟩,Z1914,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z315 7),(R Z5974 u68 68),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u84 Z1225 84),(R (R (R Z2157 u44 44) u46 46) u58 58),Z3498⟩,⟨⟨(R u76 Z522 76),(R (R Z6783 u68 68) u80 80),(R u76 Z522 76),(R u76 Z522 76)⟩,(R u76 Z1432 76),Z2610,Z3708⟩,⟨⟨Z773,(R Z6940 u80 80),Z773,Z773⟩,(R (R Z1658 u80 80) u128 128),(R u126 Z2818 126),(R Z4287 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5506 u120 120) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z7766,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z1954,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z334,(R Z6318 u80 80),Z334,Z334⟩,Z1282,(R (R Z2320 u46 46) u61 61),Z3545⟩,⟨⟨Z632,(R Z6824 u68 68),Z632,Z632⟩,(R Z1497 u125 125),Z2646,Z3756⟩,⟨⟨(R u65 Z856 65),Z7187,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1706,(R u127 Z2868 127),(R (R Z4584 u106 106) u124 124)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z5759 u106 106) u107 107) u124 124),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u7 Z1137 7),(R u7 Z1986 7),Z3375⟩,⟨⟨(R u1 Z389 1),Z6454,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1352,Z2402,Z3591⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z6876 u68 68),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1574,Z2666,Z3808⟩,⟨⟨Z915,Z7285,Z915,Z915⟩,Z1791,(R u57 Z2946 57),(R Z4688 u124 124)⟩⟩,⟨⟨⟨Z269,(R (R (R Z5814 u107 107) u120 120) u124 124),Z269,Z269⟩,(R u71 Z1172 71),(R u71 Z2022 71),Z3441⟩,⟨⟨(R Z461 u12 12),(R Z6726 u68 68),(R Z461 u12 12),(R Z461 u12 12)⟩,Z1390,(R u121 Z2538 121),Z3647⟩,⟨⟨(R u7 Z713 7),Z6898,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u127 Z1597 127),(R (R Z2743 u54 54) u61 61),Z3858⟩,⟨⟨(R u84 Z997 84),(R Z7452 u80 80),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u100 (R Z1867 u68 68) 100),Z3018,(R (R Z5274 u106 106) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5310 u120 120) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1005 84),(R Z7474 u80 80),(R u84 Z1005 84),(R u84 Z1005 84)⟩,Z1893,(R u57 Z3033 57)⟩,⟨⟨Z293,(R (R Z5841 u112 112) u124 124),Z293,Z293⟩,Z1198,(R Z2053 u36 36),Z3449⟩,⟨⟨(R u76 Z478 76),(R Z6756 u68 68),(R u76 Z478 76),(R u76 Z478 76)⟩,Z1398,(R u121 Z2550 121),Z3665⟩,⟨⟨(R u7 Z722 7),Z6905,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1612,Z2761,Z3868⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5440 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1051,Z7630,Z1051,Z1051⟩,Z1923,(R u127 Z3256 127)⟩,⟨⟨(R u71 Z320 71),(R Z6006 u68 68),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1248 57),Z2204,Z3506⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R Z6792 u68 68) u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,Z1461,Z2619,Z3716⟩,⟨⟨Z811,Z6961,Z811,Z811⟩,(R u1 Z1669 1),Z2832,Z4350⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5623 u107 107) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1107,Z1963,Z3326⟩,⟨⟨(R u7 Z339 7),(R Z6346 u80 80),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1311 u30 30) u58 58),Z2336,Z3563⟩,⟨⟨Z644,(R Z6842 u68 68),Z644,Z644⟩,(R u126 Z1536 126),Z2655,Z3778⟩,⟨⟨Z884,Z7209,Z884,Z884⟩,(R u100 Z1739 100),Z2885,(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5776 u106 106) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u7 Z1146 7),(R u7 Z1995 7),Z3385⟩,⟨⟨(R u65 Z418 65),Z6566,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1372,(R u127 Z2443 127),Z3606⟩,⟨⟨Z695,(R Z6886 u80 80),Z695,Z695⟩,(R Z1579 u63 63),(R (R Z2689 u20 20) u36 36),Z3823⟩,⟨⟨(R Z941 u20 20),(R Z7306 u80 80),(R Z941 u20 20),(R Z941 u20 20)⟩,(R Z1817 u107 107),(R u121 Z2952 121),(R (R Z4723 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5325 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1014 84),(R Z7482 u80 80),(R u84 Z1014 84),(R u84 Z1014 84)⟩,Z1898,(R u121 Z3059 121)⟩,⟨⟨Z297,(R (R Z5848 u112 112) u124 124),Z297,Z297⟩,(R Z1207 u20 20),(R (R Z2080 u112 112) u120 120),Z3458⟩,⟨⟨Z493,(R Z6762 u68 68),Z493,Z493⟩,(R (R Z1419 u12 12) u20 20),(R (R Z2582 u54 54) u58 58),Z3675⟩,⟨⟨(R u71 Z745 71),Z6912,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1633,(R Z2770 u125 125),(R Z4115 u124 124)⟩⟩,⟨⟨⟨Z35,(R Z5476 u107 107),Z35,Z35⟩,⟨Z1075,Z7742,Z1075,Z1075⟩,Z1931,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z325 71),Z6030,(R u71 Z325 71),(R u71 Z325 71)⟩,(R u121 Z1270 121),(R Z2210 u44 44),Z3524⟩,⟨⟨Z609,(R Z6811 u68 68),Z609,Z609⟩,Z1475,Z2630,Z3735⟩,⟨⟨(R u65 Z840 65),Z6995,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u65 Z1694 65),Z2848,(R Z4464 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5640 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1124,Z1973,Z3352⟩,⟨⟨(R u7 Z343 7),Z6374,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1337,(R Z2346 u125 125),Z3569⟩,⟨⟨Z650,(R Z6862 u68 68),Z650,Z650⟩,(R u126 Z1545 126),Z2659,Z3786⟩,⟨⟨(R u84 Z894 84),Z7266,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u100 Z1754 100),(R u64 Z2895 64),(R (R Z4664 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5784 u106 106) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u71 Z1158 71),(R u71 Z2010 71),Z3410⟩,⟨⟨(R u65 Z427 65),Z6642,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1381,(R u64 Z2474 64),Z3613⟩,⟨⟨(R Z701 u80 80),Z6890,(R Z701 u80 80),(R Z701 u80 80)⟩,Z1585,(R u100 (R u84 Z2702 84) 100),Z3833⟩,⟨⟨(R u84 Z947 84),(R Z7416 u80 80),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u108 (R u100 Z1849 100) 108),(R u121 Z2957 121),(R (R Z5039 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5388 u107 107) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 (R Z1022 u68 68) 84),Z7588,(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,Z1908,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z308 7),(R (R Z5866 u120 120) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,(R u84 Z1219 84),(R u121 Z2126 121),Z3475⟩,⟨⟨(R Z518 u12 12),(R Z6774 u68 68),(R Z518 u12 12),(R Z518 u12 12)⟩,(R u76 Z1426 76),Z2605,Z3691⟩,⟨⟨(R u71 Z751 71),(R Z6933 u80 80),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1655 u80 80) u128 128),(R u126 Z2807 126),(R Z4243 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5492 u112 112) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,Z7754,Z1088,Z1088⟩,(R (R Z1950 u46 46) u54 54),(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u71 Z331 71),(R Z6294 u80 80),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1277 121),Z2313,Z3533⟩,⟨⟨Z628,(R Z6817 u68 68),Z628,Z628⟩,Z1490,Z2642,Z3750⟩,⟨⟨(R u65 Z851 65),Z7158,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u65 Z1701 65),(R u127 Z2862 127),(R (R Z4563 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5735 u112 112) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1129,Z1977,Z3359⟩,⟨⟨(R u71 Z370 71),Z6410,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1346,(R u126 Z2394 126),Z3583⟩,⟨⟨Z654,(R Z6869 u68 68),Z654,Z654⟩,Z1556,Z2663,Z3801⟩,⟨⟨(R u84 Z904 84),Z7278,(R u84 Z904 84),(R u84 Z904 84)⟩,(R Z1787 u36 36),(R u57 Z2940 57),(R (R Z4668 u112 112) u124 124)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5800 u107 107) u112 112) u124 124),Z247,Z247⟩,(R u71 Z1167 71),(R u71 Z2018 71),Z3427⟩,⟨⟨Z436,Z6706,Z436,Z436⟩,Z1387,(R u57 Z2518 57),Z3642⟩,⟨⟨Z705,Z6894,Z705,Z705⟩,(R u127 Z1592 127),Z2738,Z3840⟩,⟨⟨Z958,(R Z7446 u80 80),Z958,Z958⟩,(R u100 Z1856 100),(R (R u121 Z2964 121) u125 125),(R Z5220 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5424 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,Z7592,Z1038,Z1038⟩,Z1919,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z316 7),(R Z5978 u68 68),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1232 u120 120),(R (R (R Z2159 u44 44) u46 46) u58 58),Z3500⟩,⟨⟨(R u76 Z525 76),(R (R Z6786 u68 68) u80 80),(R u76 Z525 76),(R u76 Z525 76)⟩,(R u84 (R u76 Z1434 76) 84),Z2611,Z3710⟩,⟨⟨(R Z779 u12 12),(R Z6941 u80 80),(R Z779 u12 12),(R Z779 u12 12)⟩,Z1659,(R Z2821 u120 120),(R Z4288 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5549 u106 106) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1102 u30 30) u54 54),Z1957,Z3317⟩,⟨⟨(R u7 Z335 7),(R Z6322 u80 80),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1288,Z2325,Z3546⟩,⟨⟨Z635,(R Z6827 u68 68),Z635,Z635⟩,(R Z1498 u125 125),Z2647,Z3757⟩,⟨⟨Z864,(R Z7195 u80 80),Z864,Z864⟩,Z1712,(R u127 Z2869 127),(R (R Z4615 u107 107) u124 124)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5766 u106 106) u124 124),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u7 Z1139 7),(R u7 Z1987 7),Z3376⟩,⟨⟨(R u1 Z392 1),Z6542,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1353,(R Z2425 u63 63),Z3593⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z6877 u68 68),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R Z1575 u63 63),Z2667,Z3809⟩,⟨⟨Z917,Z7286,Z917,Z917⟩,(R u100 Z1792 100),(R u57 Z2947 57),(R Z4699 u120 120)⟩⟩,⟨⟨⟨Z270,(R (R Z5820 u112 112) u120 120),Z270,Z270⟩,(R u71 Z1174 71),(R u71 Z2023 71),Z3443⟩,⟨⟨(R u76 Z467 76),(R Z6748 u68 68),(R u76 Z467 76),(R u76 Z467 76)⟩,Z1391,(R u121 Z2541 121),Z3649⟩,⟨⟨(R u7 Z714 7),Z6899,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u127 Z1598 127),(R (R Z2744 u54 54) u61 61),Z3859⟩,⟨⟨(R u84 Z998 84),(R Z7462 u80 80),(R u84 Z998 84),(R u84 Z998 84)⟩,Z1871,(R u57 Z3020 57),(R (R Z5275 u106 106) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5318 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1007 84),(R Z7477 u80 80),(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z1894,(R u57 Z3034 57)⟩,⟨⟨Z294,(R (R Z5844 u112 112) u120 120),Z294,Z294⟩,(R Z1203 u20 20),(R Z2055 u36 36),Z3451⟩,⟨⟨(R u76 Z480 76),(R Z6757 u68 68),(R u76 Z480 76),(R u76 Z480 76)⟩,Z1401,Z2560,Z3666⟩,⟨⟨(R u7 Z723 7),Z6909,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1614,Z2764,Z3875⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5441 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,Z7647,Z1070,Z1070⟩,Z1924,(R u127 Z3257 127)⟩,⟨⟨(R u71 Z321 71),(R Z6010 u68 68),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1250 57),Z2206,Z3517⟩,⟨⟨Z599,(R Z6805 u68 68),Z599,Z599⟩,(R (R Z1469 u30 30) u61 61),Z2620,Z3718⟩,⟨⟨(R u1 Z814 1),Z6973,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u1 Z1672 1),Z2838,(R Z4415 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5635 u112 112) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1108,Z1969,Z3331⟩,⟨⟨(R u7 Z340 7),Z6350,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1313 u30 30) u58 58),Z2339,Z3564⟩,⟨⟨Z646,(R Z6843 u68 68),Z646,Z646⟩,(R u126 Z1539 126),Z2656,Z3780⟩,⟨⟨(R Z885 u20 20),Z7217,(R Z885 u20 20),(R Z885 u20 20)⟩,(R u100 Z1741 100),(R u64 Z2886 64),(R Z4659 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5777 u106 106) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u7 Z1148 7),(R u7 Z1996 7),Z3386⟩,⟨⟨(R u65 Z421 65),Z6610,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1375,(R (R Z2449 u107 107) u112 112),Z3609⟩,⟨⟨Z696,Z6887,Z696,Z696⟩,Z1580,(R (R Z2691 u20 20) u36 36),Z3824⟩,⟨⟨(R Z942 u20 20),Z7322,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u100 Z1845 100),(R u121 Z2953 121),(R (R Z4724 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5343 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z7491,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,Z1899,(R u64 Z3089 64)⟩,⟨⟨Z298,(R (R (R Z5850 u112 112) u120 120) u124 124),Z298,Z298⟩,(R u84 Z1209 84),(R u57 Z2086 57),Z3469⟩,⟨⟨Z509,(R Z6763 u68 68),Z509,Z509⟩,(R (R Z1420 u12 12) u20 20),(R (R Z2585 u54 54) u58 58),Z3677⟩,⟨⟨(R u71 Z746 71),Z6915,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1634,(R Z2771 u125 125),(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5479 u107 107) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,Z7743,Z1076,Z1076⟩,Z1937,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z326 71),Z6194,(R u71 Z326 71),(R u71 Z326 71)⟩,(R u121 Z1271 121),(R Z2212 u44 44),Z3527⟩,⟨⟨Z620,(R Z6812 u68 68),Z620,Z620⟩,Z1484,Z2632,Z3737⟩,⟨⟨(R u65 Z843 65),Z6996,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u65 Z1695 65),(R Z2849 u63 63),Z4532⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5644 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1126,Z1974,Z3353⟩,⟨⟨(R u7 Z344 7),Z6382,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1338,(R Z2347 u125 125),Z3570⟩,⟨⟨Z651,(R Z6863 u68 68),Z651,Z651⟩,(R u126 Z1546 126),Z2660,Z3787⟩,⟨⟨Z897,Z7267,Z897,Z897⟩,(R Z1763 u106 106),Z2897,(R (R Z4665 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5786 u106 106) u120 120) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u71 Z1161 71),(R u71 Z2012 71),Z3413⟩,⟨⟨(R u65 Z428 65),Z6662,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1384,Z2507,Z3620⟩,⟨⟨(R Z702 u80 80),Z6891,(R Z702 u80 80),(R Z702 u80 80)⟩,(R u127 Z1586 127),(R u100 (R u84 Z2708 84) 100),Z3835⟩,⟨⟨(R u84 Z948 84),(R Z7418 u80 80),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u100 Z1850 100),(R u121 Z2961 121),(R (R Z5040 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5400 u112 112) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,Z7589,Z1023,Z1023⟩,Z1909,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z309 7),(R (R Z5869 u120 120) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,(R u84 Z1220 84),(R u121 Z2128 121),Z3489⟩,⟨⟨Z519,(R (R Z6779 u68 68) u80 80),Z519,Z519⟩,(R u84 (R u76 Z1428 76) 84),Z2607,Z3696⟩,⟨⟨(R Z754 u80 80),(R Z6934 u80 80),(R Z754 u80 80),(R Z754 u80 80)⟩,(R (R Z1656 u80 80) u128 128),(R u126 Z2815 126),(R Z4247 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5497 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z7757,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z1951,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u71 Z332 71),(R Z6298 u80 80),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z1279 121),(R (R Z2316 u46 46) u61 61),Z3534⟩,⟨⟨Z629,(R Z6819 u68 68),Z629,Z629⟩,(R Z1495 u125 125),Z2644,Z3753⟩,⟨⟨(R u65 Z853 65),Z7181,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u65 Z1703 65),(R u127 Z2865 127),(R (R Z4564 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5736 u112 112) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1132 7),(R u7 Z1981 7),Z3372⟩,⟨⟨(R (R Z386 u68 68) u80 80),Z6430,(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,Z1347,(R (R Z2396 u106 106) u112 112),Z3585⟩,⟨⟨Z657,(R Z6872 u68 68),Z657,Z657⟩,Z1558,Z2664,Z3805⟩,⟨⟨(R u84 Z905 84),Z7281,(R u84 Z905 84),(R u84 Z905 84)⟩,(R Z1788 u36 36),(R u57 Z2941 57),(R Z4683 u120 120)⟩⟩,⟨⟨⟨Z267,(R (R Z5805 u107 107) u124 124),Z267,Z267⟩,(R u71 Z1169 71),(R u71 Z2019 71),Z3428⟩,⟨⟨Z440,(R Z6713 u68 68),Z440,Z440⟩,Z1388,(R u57 Z2522 57),Z3644⟩,⟨⟨(R u7 Z707 7),Z6895,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u127 Z1594 127),(R (R Z2740 u54 54) u61 61),Z3841⟩,⟨⟨Z961,(R Z7447 u80 80),Z961,Z961⟩,(R u108 (R u100 Z1858 100) 108),(R u126 (R u121 Z2996 121) 126),(R Z5232 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5429 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,Z7594,Z1044,Z1044⟩,Z1920,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z317 7),(R Z5990 u68 68),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1235,(R (R Z2161 u46 46) u58 58),Z3501⟩,⟨⟨(R Z545 u107 107),(R (R Z6787 u68 68) u80 80),(R Z545 u107 107),(R Z545 u107 107)⟩,(R u84 (R u76 Z1437 76) 84),Z2612,Z3712⟩,⟨⟨(R Z780 u12 12),(R Z6944 u80 80),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u1 Z1663 1),Z2825,(R Z4303 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5569 u112 112) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1103,Z1959,Z3318⟩,⟨⟨(R u7 Z336 7),(R Z6326 u80 80),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1290,Z2330,Z3547⟩,⟨⟨Z637,(R Z6828 u68 68),Z637,Z637⟩,(R Z1499 u125 125),Z2649,Z3763⟩,⟨⟨Z869,(R Z7196 u80 80),Z869,Z869⟩,Z1729,(R Z2874 u120 120),(R Z4643 u124 124)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z5771 u106 106) u112 112) u120 120),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u7 Z1141 7),(R u7 Z1990 7),Z3380⟩,⟨⟨(R u1 Z398 1),Z6550,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1358,(R Z2426 u63 63),Z3594⟩,⟨⟨Z683,(R Z6883 u68 68),Z683,Z683⟩,(R Z1576 u63 63),Z2668,Z3818⟩,⟨⟨Z935,(R Z7300 u80 80),Z935,Z935⟩,(R u100 Z1794 100),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4711 u120 120)⟩⟩,⟨⟨⟨Z286,(R (R Z5821 u112 112) u124 124),Z286,Z286⟩,(R u71 Z1175 71),Z2030,Z3445⟩,⟨⟨(R u76 Z469 76),(R (R Z6749 u68 68) u80 80),(R u76 Z469 76),(R u76 Z469 76)⟩,Z1392,(R u121 Z2542 121),Z3651⟩,⟨⟨(R u7 Z716 7),Z6900,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1600,Z2748,Z3861⟩,⟨⟨(R u84 Z1000 84),(R Z7463 u80 80),(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1874,(R u57 Z3021 57),(R (R Z5283 u107 107) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22002 ok22002)
