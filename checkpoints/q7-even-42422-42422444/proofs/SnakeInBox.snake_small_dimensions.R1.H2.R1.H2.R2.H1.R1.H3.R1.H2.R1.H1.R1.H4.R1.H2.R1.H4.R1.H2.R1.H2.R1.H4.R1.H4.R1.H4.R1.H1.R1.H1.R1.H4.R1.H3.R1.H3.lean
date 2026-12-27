import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s32676 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 128654404042796) (lf 936849888703545382) (lf 155653)) (node (lf 3154468903) (lf 8265096202707324796972) (lf 3154468903) (lf 3154468903)) (node (lf 136904298930389) (lf 134699301306376) (lf 136904298930389) (lf 136904298930389)) (node (lf 16577781943) (lf 8191020976244990836744) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980732527781374738436) (lf 128657088397396) (lf 1071971072872398928) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 125356540198966) (lf 1531963) (lf 1531963)) (node (lf 123709622460577) (lf 137998775828502) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227913) (lf 999900281473581064) (lf 3227913) (lf 3227913))) (node (node (lf 32437673631771) (lf 102264782405656) (lf 32437673631771) (lf 32437673631771)) (node (lf 15637979273) (lf 123159530176596) (lf 15637979273) (lf 15637979273)) (node (lf 16175145191) (lf 1130534359360454692) (lf 16175145191) (lf 16175145191)) (node (lf 3178821) (lf 12348637196) (lf 3178821) (lf 3178821))) (node (node (lf 125906229502117) (lf 7896017197248293535772) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933972369477) (lf 8855401042256591503444) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129454063665) (lf 1130511271360757822) (lf 62129454063665) (lf 62129454063665)) (node (lf 3457393) (lf 7969849206241004863510) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630814725) (lf 136351522422836) (lf 8560262118987189125158) (lf 4630814725)) (node (lf 3557187619) (lf 8855256909476329340980) (lf 3557187619) (lf 3557187619)) (node (lf 137453719216338) (lf 138001058430984) (lf 137453719216338) (lf 137453719216338)) (node (lf 9187586568371679461560) (lf 74769609474056) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10256777031044749778962) (lf 125359358771296) (lf 7969930293024530235454) (lf 10256777031044749778962)) (node (lf 69823216705583) (lf 8486511180285328752694) (lf 69823216705583) (lf 69823216705583)) (node (lf 128658297356515) (lf 1103509462121775126) (lf 128658297356515) (lf 128658297356515)) (node (lf 3195157) (lf 8781650052977196253192) (lf 3195157) (lf 3195157))) (node (node (lf 121506840682645) (lf 8265060162915189489688) (lf 121506840682645) (lf 121506840682645)) (node (lf 1679437) (lf 125358956118106) (lf 1679437) (lf 1679437)) (node (lf 1630363545429098570) (lf 1103512761730449446) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3178833) (lf 855765297221812244) (lf 3178833) (lf 3178833))) (node (node (lf 11879637129) (lf 116558702215196) (lf 11879637129) (lf 11879637129)) (node (lf 9003002018649834291348) (lf 9150666041026793046100) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9445818464106941382832) (lf 1103509465208782916) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3359103) (lf 87965896540186) (lf 3359103) (lf 3359103)))) (node (node (node (lf 253969) (lf 123157785346106) (lf 108856617779242) (lf 253969)) (node (lf 1098979476296319124) (lf 7822338320538517733428) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332690001951) (lf 1130534357481406472) (lf 53332690001951) (lf 53332690001951)) (node (lf 2089087) (lf 8560009900915381501960) (lf 2089087) (lf 2089087))) (node (node (lf 48930482233365) (lf 136355548954736) (lf 8560289158177139441734) (lf 48930482233365)) (node (lf 55531042086981) (lf 8486421110491804434490) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 138003205521434) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293467) (lf 1044916484389896204) (lf 3293467) (lf 3293467))) (node (node (lf 1318945) (lf 8486466127796380549144) (lf 1318945) (lf 1318945)) (node (lf 5302214727) (lf 128658296356966) (lf 5302214727) (lf 5302214727)) (node (lf 15906676909) (lf 138004682096682) (lf 15906676909) (lf 15906676909)) (node (lf 3277145) (lf 828753600833699860) (lf 3277145) (lf 3277145))) (node (node (lf 1044936280432230564) (lf 8412679153700431380508) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 122609976533143) (lf 9150666042126304673878) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023635) (lf 1103500669920936016) (lf 2023635) (lf 2023635)) (node (lf 125354526933016) (lf 855785095008075808) (lf 125354526933016) (lf 125354526933016)))) (node (node (node (lf 5436219409) (lf 2031736) (lf 1044939579503476798) (lf 5436219409)) (node (lf 7010591510958326464662) (lf 9150548929844295155764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139652943790294) (lf 138002668584972) (lf 139652943790294) (lf 139652943790294)) (node (lf 17249018081) (lf 8781397851398063046664) (lf 17249018081) (lf 17249018081))) (node (node (lf 88520954912905) (lf 7895981166252251250712) (lf 88520954912905) (lf 88520954912905)) (node (lf 15436792007) (lf 8855473085556978401338) (lf 15436792007) (lf 15436792007)) (node (lf 9076843046387410583718) (lf 1130522264463933472) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260715) (lf 891800691847462924) (lf 3260715) (lf 3260715))) (node (node (lf 2617548835) (lf 9150620972045170425880) (lf 2617548835) (lf 2617548835)) (node (lf 132506252353741) (lf 9371927886321861476428) (lf 132506252353741) (lf 132506252353741)) (node (lf 110620845065368920025317422) (lf 1130534360165761072) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3391845) (lf 8560009908611962896406) (lf 3391845) (lf 3391845))) (node (node (lf 26941055131661) (lf 8633913990591875072044) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426865689) (lf 9150612004428334268512) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121147479) (lf 747672307484426248) (lf 8121147479) (lf 8121147479)) (node (lf 125354795368476) (lf 7010555471708161441828) (lf 125354795368476) (lf 125354795368476))))) (node (node (node (node (lf 548883) (lf 100067638165556) (lf 1071957877524906022) (lf 548883)) (node (lf 7449468967) (lf 9150548925446248644652) (lf 7449468967) (lf 7449468967)) (node (lf 136903762026649) (lf 1130485978969063432) (lf 136903762026649) (lf 136903762026649)) (node (lf 206716307161192) (lf 6493929528659879837704) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 117110136316053) (lf 125358687682646) (lf 1044957171689521246) (lf 117110136316053)) (node (lf 137451705688242) (lf 136351656640566) (lf 137451705688242) (lf 137451705688242)) (node (lf 9445746397716005191840) (lf 137998775959574) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178765) (lf 855758700957646856) (lf 3178765) (lf 3178765))) (node (node (lf 10404224882845128286226) (lf 112160387203096) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 15638143113) (lf 131955623329876) (lf 15638143113) (lf 15638143113)) (node (lf 136905372803301) (lf 138001058676774) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162439) (lf 972881979022753804) (lf 3162439) (lf 3162439))) (node (node (lf 56628540203047) (lf 8633886960198017777692) (lf 56628540203047) (lf 56628540203047)) (node (lf 1531272257522515988) (lf 8486511196778003169364) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 132507192074449) (lf 1130517868430622782) (lf 132507192074449) (lf 132507192074449)) (node (lf 3506547) (lf 7674728322658879438870) (lf 3506547) (lf 3506547)))) (node (node (node (lf 145136608681988) (lf 119858981978166) (lf 855780690384781354) (lf 145136608681988)) (node (lf 12282405043) (lf 7896044232040197341236) (lf 12282405043) (lf 12282405043)) (node (lf 14832853197) (lf 1103490769484300296) (lf 14832853197) (lf 14832853197)) (node (lf 2056411) (lf 891787497707880456) (lf 2056411) (lf 2056411))) (node (node (lf 12215058583) (lf 136354475212896) (lf 8560262132181328658494) (lf 12215058583)) (node (lf 140200551866551) (lf 112162668904506) (lf 140200551866551) (lf 140200551866551)) (node (lf 1603338648727339044) (lf 137999849668634) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3211543) (lf 738671705165299724) (lf 3211543) (lf 3211543))) (node (node (lf 14765236372) (lf 9150503878454858579992) (lf 14765236372) (lf 14765236372)) (node (lf 44535388872717) (lf 139652607492186) (lf 44535388872717) (lf 44535388872717)) (node (lf 1126030764565946594) (lf 16443179050) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3375445) (lf 1071938082556821524) (lf 3375445) (lf 3375445))) (node (node (lf 15637733513) (lf 125354795368476) (lf 15637733513) (lf 15637733513)) (node (lf 48934106488855) (lf 8855419057754612645974) (lf 48934106488855) (lf 48934106488855)) (node (lf 974899) (lf 1130522267014070342) (lf 974899) (lf 974899)) (node (lf 3473791) (lf 101166210138138) (lf 3473791) (lf 3473791)))) (node (node (node (lf 647199) (lf 131953878499386) (lf 101166881521712) (lf 647199)) (node (lf 34638307581975) (lf 9371864822732938641460) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364418639) (lf 134701180551180) (lf 69825364418639) (lf 69825364418639)) (node (lf 1720444884563509310) (lf 7305649318299359805448) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10330573011789929414664) (lf 6715317487938654404632) (lf 1071971067906097226) (lf 10330573011789929414664)) (node (lf 15369609413) (lf 8043744288718243676218) (lf 15369609413) (lf 15369609413)) (node (lf 108203214782563847118798918) (lf 138004682096666) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277089) (lf 936831191234035724) (lf 3277089) (lf 3277089))) (node (node (lf 53328528777241) (lf 9371909843336049639448) (lf 53328528777241) (lf 53328528777241)) (node (lf 7449731143) (lf 131957099724906) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929895) (lf 1103489672657010736) (lf 62129856929895) (lf 62129856929895)) (node (lf 3473755) (lf 999900282278887444) (lf 3473755) (lf 3473755))) (node (node (lf 1044936280432214152) (lf 8634085118581622439964) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 9076770979996205891734) (lf 8634085152666482901082) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056371) (lf 1130534362313244752) (lf 2056371) (lf 2056371)) (node (lf 136349643374616) (lf 7674701306558673305632) (lf 136349643374616) (lf 136349643374616)))) (node (node (node (lf 3422773267) (lf 123158993305676) (lf 999906881764573252) (lf 3422773267)) (node (lf 9076653869361651826838) (lf 8855473082258443518004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332689952801) (lf 1103472078591655956) (lf 53332689952801) (lf 53332689952801)) (node (lf 3187075) (lf 891787497708011528) (lf 3187075) (lf 3187075))) (node (node (lf 119307280490633) (lf 6715425574329711493144) (lf 119307280490633) (lf 119307280490633)) (node (lf 13356277897) (lf 116561923440716) (lf 13356277897) (lf 13356277897)) (node (lf 62129454243941) (lf 1130534359092019232) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211569) (lf 972867685371379724) (lf 3211569) (lf 3211569))) (node (node (lf 2886000675) (lf 9372062965723380514840) (lf 2886000675) (lf 2886000675)) (node (lf 5839167571) (lf 9150611993433217990732) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735783) (lf 134703463465030) (lf 140203907735783) (lf 140203907735783)) (node (lf 3408231) (lf 7305658333195195957270) (lf 3408231) (lf 3408231))) (node (node (lf 3288703013) (lf 117659287601196) (lf 3288703013) (lf 3288703013)) (node (lf 12691900403601495457816) (lf 9371981940512506298464) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 8523800631) (lf 891787497707765768) (lf 8523800631) (lf 8523800631)) (node (lf 136349911810076) (lf 1044936279626416164) (lf 136349911810076) (lf 136349911810076))))) (node (node (node (node (lf 1409359877) (lf 116560312827956) (lf 8781505954281794551846) (lf 1409359877)) (node (lf 1369121227842879504) (lf 9150593961442522431532) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16711884953) (lf 1103472077786349576) (lf 16711884953) (lf 16711884953)) (node (lf 141303956299993) (lf 7305586267904576503816) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 116560313385109) (lf 139652339056726) (lf 8560172060188781084734) (lf 116560313385109)) (node (lf 483373) (lf 8486457137089800208438) (lf 483373) (lf 483373)) (node (lf 1859683) (lf 138001058545686) (lf 1859683) (lf 1859683)) (node (lf 3293453) (lf 8781505937789120135176) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 123155503644696) (lf 1286173) (lf 1286173)) (node (lf 1044953874094915720) (lf 123159664394326) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1908965) (lf 1130512369261789222) (lf 1908965) (lf 1908965)) (node (lf 3293511) (lf 118753161986060) (lf 3293511) (lf 3293511))) (node (node (lf 10847144912193109418018) (lf 100066027552796) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 117112149942421) (lf 8486529211176512684116) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057856721) (lf 1130525565012131902) (lf 132507057856721) (lf 132507057856721)) (node (lf 3424633) (lf 972859988790296598) (lf 3424633) (lf 3424633)))) (node (node (node (lf 24740957921293) (lf 131953610063926) (lf 12348637226) (lf 24740957921293)) (node (lf 1482805) (lf 119858847760436) (lf 1482805) (lf 1482805)) (node (lf 15101304989) (lf 1103496267042521096) (lf 15101304989) (lf 15101304989)) (node (lf 2056413) (lf 6125039683181291503624) (lf 2056413) (lf 2056413))) (node (node (lf 14362787991) (lf 139653278580836) (lf 936856480001900612) (lf 14362787991)) (node (lf 17047216310) (lf 123157785346106) (lf 17047216310) (lf 17047216310)) (node (lf 9003074085041039229092) (lf 16443179034) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326231) (lf 101165002031116) (lf 3326231) (lf 3326231))) (node (node (lf 4228128799) (lf 8486457120597125791768) (lf 4228128799) (lf 4228128799)) (node (lf 129756332400836) (lf 131956428636256) (lf 129756332400836) (lf 129756332400836)) (node (lf 16175177963) (lf 138001863180330) (lf 16175177963) (lf 16175177963)) (node (lf 3490133) (lf 7010483405318030360596) (lf 3490133) (lf 3490133))) (node (node (lf 12416491657) (lf 136349911810076) (lf 12416491657) (lf 12416491657)) (node (lf 103367511432038939215151126) (lf 8855446079352376918102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1666396739890462770) (lf 1103512763877933126) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 98966247473176) (lf 1071947978161569818) (lf 98966247473176) (lf 98966247473176)))) (node (node (node (lf 2214731789) (lf 1736788) (lf 1071957878195994672) (lf 2214731789)) (node (lf 11437512780695877238806) (lf 8486457135990288580660) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025195735) (lf 16442015756) (lf 123710025195735) (lf 123710025195735)) (node (lf 140203773386943) (lf 6494001586253917896712) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84122774184073) (lf 8486204919017992585240) (lf 1071978764487606346) (lf 84122774184073)) (node (lf 1630279) (lf 8486484160886587736122) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 1103478676466827296) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211559) (lf 2818785292) (lf 3211559) (lf 3211559))) (node (node (lf 10625756950164884652048) (lf 8412724187497681911832) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 62127843418129) (lf 139654083887216) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826572574823) (lf 1103496269726875696) (lf 69826572574823) (lf 69826572574823)) (node (lf 3318163) (lf 7674728321559367811092) (lf 3318163) (lf 3318163))) (node (node (lf 58827831861283) (lf 7896017206044386557996) (lf 58827831861283) (lf 58827831861283)) (node (lf 53332287348821) (lf 8634112174264247173210) (lf 53332287348821) (lf 53332287348821)) (node (lf 9224480056518695862450) (lf 1103509466953613406) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 100066027552796) (lf 8560226086891635212320) (lf 100066027552796) (lf 100066027552796)))) (node (node (node (lf 46730922074131) (lf 131955086458956) (lf 1071965575314260038) (lf 46730922074131)) (node (lf 136901614297269) (lf 8043618185729653817398) (lf 136901614297269) (lf 136901614297269)) (node (lf 1585320401054597152) (lf 138001058529300) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3318163) (lf 7010555456314998652936) (lf 3318163) (lf 3318163))) (node (node (lf 119309428072601) (lf 8412526029114077249560) (lf 119309428072601) (lf 119309428072601)) (node (lf 15638143175) (lf 125358016593996) (lf 15638143175) (lf 15638143175)) (node (lf 1621357445551800420) (lf 1103478676735262756) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3391797) (lf 104457765732364) (lf 3391797) (lf 3391797))) (node (node (lf 55528894275619) (lf 7822194192156302082076) (lf 55528894275619) (lf 55528894275619)) (node (lf 5839151123) (lf 9371999943915899535436) (lf 5839151123) (lf 5839151123)) (node (lf 131957436268774) (lf 138002669437008) (lf 131957436268774) (lf 131957436268774)) (node (lf 3441003) (lf 7674638250666331865110) (lf 3441003) (lf 3441003))) (node (node (lf 129754184655012) (lf 126455380754476) (lf 129754184655012) (lf 129754184655012)) (node (lf 119311441764505) (lf 9372026978707803340900) (lf 119311441764505) (lf 119311441764505)) (node (lf 17114800375) (lf 5534689829625983565832) (lf 17114800375) (lf 17114800375)) (node (lf 102266124582956) (lf 891803990382428198) (lf 102266124582956) (lf 102266124582956))))) (node (node (node (node (lf 2483134469) (lf 125356405981236) (lf 8781541983078813581350) (lf 2483134469)) (node (lf 16174686381) (lf 9372062976718496792620) (lf 16174686381) (lf 16174686381)) (node (lf 52232909840411) (lf 137997836435464) (lf 52232909840411) (lf 52232909840411)) (node (lf 141303956054201) (lf 8191029983444245594120) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 30238247673875) (lf 128657491050586) (lf 8560181067388035842110) (lf 30238247673875)) (node (lf 368669) (lf 9371909859828724056118) (lf 368669) (lf 368669)) (node (lf 7181459523) (lf 137998776221718) (lf 7181459523) (lf 7181459523)) (node (lf 3244303) (lf 8191246156226359771144) (lf 3244303) (lf 3244303))) (node (node (lf 18143888187405) (lf 131951596797976) (lf 18143888187405) (lf 18143888187405)) (node (lf 58829979639883) (lf 131955757547606) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040041) (lf 1130522264866586662) (lf 2040041) (lf 2040041)) (node (lf 3244363) (lf 6051207677487115059220) (lf 3244363) (lf 3244363))) (node (node (lf 12416508069) (lf 7896044218846057807900) (lf 12416508069) (lf 12416508069)) (node (lf 9003002018649834406084) (lf 8855473099850629562452) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445818464107210014928) (lf 1103490773510832196) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3539321) (lf 8781623039076013375510) (lf 3539321) (lf 3539321)))) (node (node (node (lf 42334217805837) (lf 112162668904506) (lf 104458571202602) (lf 42334217805837)) (node (lf 101716973740181) (lf 128654940913716) (lf 101716973740181) (lf 101716973740181)) (node (lf 1826911) (lf 1103503963624030216) (lf 1826911) (lf 1826911)) (node (lf 2007277) (lf 7010483398720960593928) (lf 2007277) (lf 2007277))) (node (node (lf 18143619768329) (lf 139653412798566) (lf 1044943972181033030) (lf 18143619768329)) (node (lf 5033746499) (lf 131953878499386) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 138001863180314) (lf 1892455) (lf 1892455)) (node (lf 3162395) (lf 81368826675212) (lf 3162395) (lf 3162395))) (node (node (lf 6375596059) (lf 9371900836136794882072) (lf 6375596059) (lf 6375596059)) (node (lf 5436465227) (lf 128658162139236) (lf 5436465227) (lf 5436465227)) (node (lf 16175177957) (lf 138003205521450) (lf 16175177957) (lf 16175177957)) (node (lf 3424599) (lf 7969714097152671875092) (lf 3424599) (lf 3424599))) (node (node (lf 15637881009) (lf 8634031075386093895708) (lf 15637881009) (lf 15637881009)) (node (lf 122610110881943) (lf 9371972927815693402198) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007251) (lf 138003608223818) (lf 2007251) (lf 2007251)) (node (lf 116558433779736) (lf 999903577189629978) (lf 116558433779736) (lf 116558433779736)))) (node (node (node (lf 3288473609) (lf 1867876) (lf 972874282441457712) (lf 3288473609)) (node (lf 105015777091735) (lf 9371900851529957670964) (lf 105015777091735) (lf 105015777091735)) (node (lf 123160269373654) (lf 16443179020) (lf 123160269373654) (lf 123160269373654)) (node (lf 17249067257) (lf 747672309900558344) (lf 17249067257) (lf 17249067257))) (node (node (lf 101715631349911) (lf 9371648634557661675544) (lf 8560289163674697580624) (lf 101715631349911)) (node (lf 1468229558850871362) (lf 9371954898024021098554) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 131407143297191) (lf 1130512368859136032) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326247) (lf 4966268940) (lf 3326247) (lf 3326247))) (node (node (lf 123156108116120) (lf 8486529178191163850776) (lf 123156108116120) (lf 123156108116120)) (node (lf 101553901350691461298487312) (lf 9150539935839179931724) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 61030076833839) (lf 1130525564072607792) (lf 61030076833839) (lf 61030076833839)) (node (lf 3440993) (lf 6051252714582900473878) (lf 3440993) (lf 3440993))) (node (node (lf 10994736881380318601250) (lf 9150404810258172526636) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 53332287348761) (lf 9150666044325327929434) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007221) (lf 666607512983797768) (lf 2007221) (lf 2007221)) (node (lf 116558702215196) (lf 828753601907441700) (lf 116558702215196) (lf 116558702215196)))) (node (node (node (lf 46732801155093) (lf 119860995244116) (lf 127555697705034) (lf 46732801155093)) (node (lf 16711622837) (lf 116560447045686) (lf 16711622837) (lf 16711622837)) (node (lf 141302345490593) (lf 1103500665894404116) (lf 141302345490593) (lf 141302345490593)) (node (lf 3547567) (lf 855785093397463048) (lf 3547567) (lf 3547567))) (node (node (lf 7969822190145161576596) (lf 9150395792063801491480) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 15638077637) (lf 136353133035596) (lf 15638077637) (lf 15638077637)) (node (lf 15638257893) (lf 1130507971080994852) (lf 15638257893) (lf 15638257893)) (node (lf 3424567) (lf 855780690384781324) (lf 3424567) (lf 3424567))) (node (node (lf 10773348927599370608674) (lf 8486276978811053899804) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14698586323) (lf 8265105231896812109908) (lf 14698586323) (lf 14698586323)) (node (lf 1974385) (lf 134705745166440) (lf 1974385) (lf 1974385)) (node (lf 3309935) (lf 999900282413105174) (lf 3309935) (lf 3309935))) (node (node (lf 3288719403) (lf 139649520484396) (lf 3288719403) (lf 3288719403)) (node (lf 16711885015) (lf 9372063008604333998182) (lf 16711885015) (lf 16711885015)) (node (lf 17114783975) (lf 666607514460258312) (lf 17114783975) (lf 17114783975)) (node (lf 119858310889516) (lf 828759099599880230) (lf 119858310889516) (lf 119858310889516)))))) (node (node (node (node (node (lf 286725) (lf 131952938975276) (lf 972878685722574886) (lf 286725)) (node (lf 4228243499) (lf 9150539918246993887276) (lf 4228243499) (lf 4228243499)) (node (lf 123709622493337) (lf 137997836189704) (lf 123709622493337) (lf 123709622493337)) (node (lf 16577650871) (lf 675614712641273864) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840614172431630340) (lf 131955623329876) (lf 999917876880851032) (lf 83418980840614172431630340)) (node (lf 4228341787) (lf 126456051843126) (lf 4228341787) (lf 4228341787)) (node (lf 141302345375905) (lf 1130491477466808342) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260681) (lf 1044936277747367944) (lf 3260681) (lf 3260681))) (node (node (lf 50029859676187) (lf 7896044216647034552344) (lf 50029859676187) (lf 50029859676187)) (node (lf 15638143185) (lf 125358553464916) (lf 15638143185) (lf 15638143185)) (node (lf 16712016103) (lf 137999849701414) (lf 16712016103) (lf 16712016103)) (node (lf 3195205) (lf 114361557975052) (lf 3195205) (lf 3195205))) (node (node (lf 125356406571173) (lf 8264952078723155656732) (lf 125356406571173) (lf 125356406571173)) (node (lf 46734814781461) (lf 9150548947436481200212) (lf 46734814781461) (lf 46734814781461)) (node (lf 1657386792662138960) (lf 1103490773108179006) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 3482023) (lf 8191210135125922136086) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 102266795671606) (lf 8781623047872106397734) (lf 1122313)) (node (lf 3959873587) (lf 9371765743541136310324) (lf 3959873587) (lf 3959873587)) (node (lf 137453853434066) (lf 1103486371437723656) (lf 137453853434066) (lf 137453853434066)) (node (lf 9445854496202495295672) (lf 792708304429334536) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10256777044238889312274) (lf 126458870415456) (lf 8191291221909447508030) (lf 10256777044238889312274)) (node (lf 69823216705567) (lf 8634103147273783115830) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876069) (lf 1130534358420930582) (lf 1876069) (lf 1876069)) (node (lf 3227925) (lf 675621309442588684) (lf 3227925) (lf 3227925))) (node (node (lf 10738704532) (lf 8412634115505134338072) (lf 10738704532) (lf 10738704532)) (node (lf 44535388921925) (lf 126458467762266) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630363545429098538) (lf 1130534359494672422) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3211601) (lf 891794094777647124) (lf 3211601) (lf 3211601))) (node (node (lf 15637815463) (lf 117658213859356) (lf 15637815463) (lf 15637815463)) (node (lf 1761367) (lf 9372026969911710318676) (lf 1761367) (lf 1761367)) (node (lf 9445818463007429755056) (lf 1130534361507938372) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3383707) (lf 972865486348091418) (lf 3383707) (lf 3383707)))) (node (node (node (lf 385041) (lf 125356808634426) (lf 1071965570347876394) (lf 385041)) (node (lf 1098977826827436180) (lf 8412634130898297126964) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825498701903) (lf 137998775795724) (lf 69825498701903) (lf 69825498701903)) (node (lf 69826438225983) (lf 6125057697579801018376) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48929945329673) (lf 139654083887216) (lf 8781650087062056714310) (lf 48929945329673)) (node (lf 11953868503918561476612) (lf 8633995063081749282874) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61029808365639) (lf 138003608223770) (lf 61029808365639) (lf 61029808365639)) (node (lf 3326235) (lf 1071938082556772364) (lf 3326235) (lf 3326235))) (node (node (lf 18144022470681) (lf 8634040080386325397528) (lf 18144022470681) (lf 18144022470681)) (node (lf 6375989323) (lf 131956831289446) (lf 6375989323) (lf 6375989323)) (node (lf 15906480301) (lf 134702523875376) (lf 15906480301) (lf 15906480301)) (node (lf 3342681) (lf 81368826855444) (lf 3342681) (lf 3342681))) (node (node (lf 1044931881714614408) (lf 8634040082585348653084) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 9076798002144061571270) (lf 9372026971011221946454) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023603) (lf 1103503968455868496) (lf 2023603) (lf 2023603)) (node (lf 126454038577176) (lf 999900283084193824) (lf 126454038577176) (lf 126454038577176)))) (node (node (node (lf 1543675923) (lf 2080894) (lf 1071961177267748926) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 9371909858729212428340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 134704670638092) (lf 1843297) (lf 1843297)) (node (lf 17248952545) (lf 792708304429465608) (lf 17248952545) (lf 17248952545))) (node (node (lf 101715631349909) (lf 8264916047727113371672) (lf 101715631349909) (lf 101715631349909)) (node (lf 14027382981) (lf 9371981919621785370682) (lf 14027382981) (lf 14027382981)) (node (lf 9076870068535266164902) (lf 1103503965234642976) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309867) (lf 87965896540172) (lf 3309867) (lf 3309867))) (node (node (lf 2885984291) (lf 9371981900930087698456) (lf 2885984291) (lf 2885984291)) (node (lf 16175079633) (lf 9150593979034708475980) (lf 16175079633) (lf 16175079633)) (node (lf 110621361574202983892762670) (lf 134702926594110) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3424613) (lf 7969732112650693017622) (lf 3424613) (lf 3424613))) (node (node (lf 3020251173) (lf 9371783753541599313964) (lf 3020251173) (lf 3020251173)) (node (lf 66526963769369) (lf 9371972933313251541088) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147447) (lf 74769609359368) (lf 8121147447) (lf 8121147447)) (node (lf 126454307012636) (lf 7969786163542802956324) (lf 126454307012636) (lf 126454307012636))))) (node (node (node (node (lf 548899) (lf 102266661453876) (lf 7305766428382346068006) (lf 548899)) (node (lf 7449600047) (lf 8412697176895033917484) (lf 7449600047) (lf 7449600047)) (node (lf 16711950553) (lf 137997836304392) (lf 16711950553) (lf 16711950553)) (node (lf 206716307161176) (lf 828744803935240200) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 117110136348821) (lf 126458199326806) (lf 1071978769453793374) (lf 117110136348821)) (node (lf 16778772667) (lf 139650191573046) (lf 16778772667) (lf 16778772667)) (node (lf 9445746397716005126304) (lf 1103478675795738646) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195149) (lf 7969849198544423469064) (lf 3195149) (lf 3195149))) (node (node (lf 10404368998033204142098) (lf 116558433779736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1044953874766020804) (lf 136353669906516) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16175145189) (lf 1130507971215212582) (lf 16175145189) (lf 16175145189)) (node (lf 3211591) (lf 999903577189629964) (lf 3211591) (lf 3211591))) (node (node (lf 1324087980348203042) (lf 8855247889082935050268) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1531270608053633044) (lf 8855446078252865290324) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 132507192074417) (lf 1103500668712976446) (lf 132507192074417) (lf 132507192074417)) (node (lf 3252619) (lf 8560181045397803286550) (lf 3252619) (lf 3252619)))) (node (node (node (lf 145137145552900) (lf 125356540198966) (lf 96761989693482) (lf 145137145552900)) (node (lf 12550840499) (lf 112162266251316) (lf 12550840499) (lf 12550840499)) (node (lf 14832853149) (lf 1130512367248523272) (lf 14832853149) (lf 14832853149)) (node (lf 2056379) (lf 74771756957704) (lf 2056379) (lf 2056379))) (node (node (lf 14362542231) (lf 139653010145376) (lf 8560289153779092930622) (lf 14362542231)) (node (lf 12819316918) (lf 116560715481146) (lf 12819316918) (lf 12819316918)) (node (lf 1603336999258325028) (lf 16844668954) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227927) (lf 747678904554258444) (lf 3227927) (lf 3227927))) (node (node (lf 120957017759892) (lf 7896161310237346398232) (lf 120957017759892) (lf 120957017759892)) (node (lf 130306155323589) (lf 125359358771296) (lf 130306155323589) (lf 130306155323589)) (node (lf 137454927315179) (lf 16845832234) (lf 137454927315179) (lf 137454927315179)) (node (lf 3391829) (lf 6125039689778361270292) (lf 3391829) (lf 3391829))) (node (node (lf 12416589989) (lf 126454307012636) (lf 12416589989) (lf 12416589989)) (node (lf 47834326425623) (lf 9371927891819419615318) (lf 47834326425623) (lf 47834326425623)) (node (lf 811091) (lf 1130525565549002822) (lf 811091) (lf 811091)) (node (lf 3506559) (lf 855775192826560538) (lf 3506559) (lf 3506559)))) (node (node (node (lf 647215) (lf 136351925076026) (lf 936849889374634032) (lf 647215)) (node (lf 11437260579116744491030) (lf 7896161325630509187124) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 105784551419033653416149022) (lf 137999715434508) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358887647) (lf 738665110645800968) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10330573015638421454856) (lf 85772107743256) (lf 999917870841004106) (lf 10330573015638421454856)) (node (lf 15369674949) (lf 8265105217603160948794) (lf 15369674949) (lf 15369674949)) (node (lf 108203214782563847118798886) (lf 1103473178908606496) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195173) (lf 972859988789870604) (lf 3195173) (lf 3195173))) (node (node (lf 53328528744465) (lf 8265123213309972791320) (lf 53328528744465) (lf 53328528744465)) (node (lf 7449862223) (lf 136355146301546) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574827) (lf 1103490772168654896) (lf 69826572574827) (lf 69826572574827)) (node (lf 3490139) (lf 1044936278552674324) (lf 3490139) (lf 3490139))) (node (node (lf 58827831877675) (lf 9371954881531346681884) (lf 58827831877675) (lf 58827831877675)) (node (lf 9076798002144061472918) (lf 8855446081551400173658) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1859795) (lf 1103503968992739416) (lf 1859795) (lf 1859795)) (node (lf 139648178307096) (lf 7969849211738563002400) (lf 139648178307096) (lf 139648178307096)))) (node (node (node (lf 5570256915) (lf 125358016593996) (lf 972886383511928902) (lf 5570256915)) (node (lf 9076653868811560468630) (lf 9150666023434607001652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287299617) (lf 1103473178103300116) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195139) (lf 74771757088776) (lf 3195139) (lf 3195139))) (node (node (lf 119309428007061) (lf 98966247473176) (lf 119309428007061) (lf 119309428007061)) (node (lf 14564335815) (lf 117661435084876) (lf 14564335815) (lf 14564335815)) (node (lf 66527500755045) (lf 1103473179177041956) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244337) (lf 1044925280483049484) (lf 3244337) (lf 3244337))) (node (node (lf 3422871587) (lf 6641602571436743295004) (lf 3422871587) (lf 3422871587)) (node (lf 6107603027) (lf 8634112166567665778764) (lf 6107603027) (lf 6107603027)) (node (lf 140203773485287) (lf 16443179082) (lf 140203773485287) (lf 140203773485287)) (node (lf 3457383) (lf 7969741119849947774998) (lf 3457383) (lf 3457383))) (node (node (lf 26941055082509) (lf 119858310889516) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709622509781) (lf 8855491120846208843872) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986798679) (lf 74771756843016) (lf 7986798679) (lf 7986798679)) (node (lf 139648446742556) (lf 8781505953182282924068) (lf 139648446742556) (lf 139648446742556))))) (node (node (node (node (lf 2483101701) (lf 117659824472116) (lf 891803990651093030) (lf 2483101701)) (node (lf 11216124826914795126800) (lf 9150611975841031946284) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9150593986187843240088) (lf 1130493675550572552) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 141303956299961) (lf 675614715862499336) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 116560313417877) (lf 123159932829786) (lf 8781532989073698357310) (lf 116560313417877)) (node (lf 483357) (lf 8634031089679745056822) (lf 483357) (lf 483357)) (node (lf 6913040483) (lf 1103486372377247766) (lf 6913040483) (lf 6913040483)) (node (lf 3326221) (lf 7305793433487435923464) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236565) (lf 125354526933016) (lf 18143888236565) (lf 18143888236565)) (node (lf 1044953874766020744) (lf 125358687682646) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 16712081641) (lf 137999849963558) (lf 16712081641) (lf 16712081641)) (node (lf 3342663) (lf 1044953867785797644) (lf 3342663) (lf 3342663))) (node (node (lf 15503646887) (lf 7822239228152575868956) (lf 15503646887) (lf 15503646887)) (node (lf 121510599237781) (lf 8855464092651374805076) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507057660081) (lf 1103509464806129726) (lf 132507057660081) (lf 132507057660081)) (node (lf 3449251) (lf 7969930271034297679894) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42333143965709) (lf 136351656640566) (lf 118759604551722) (lf 42333143965709)) (node (lf 3557187621) (lf 123157382692916) (lf 3557187621) (lf 3557187621)) (node (lf 14832804045) (lf 1130517864806744072) (lf 14832804045) (lf 14832804045)) (node (lf 2105589) (lf 720650709988802568) (lf 2105589) (lf 2105589))) (node (node (lf 1253401) (lf 128658296356966) (lf 8560262135479863541828) (lf 1253401)) (node (lf 139650796044470) (lf 125356808634426) (lf 139650796044470) (lf 139650796044470)) (node (lf 9003056068993060733092) (lf 16845832218) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408153) (lf 855765297221763084) (lf 3408153) (lf 3408153))) (node (node (lf 6375612447) (lf 8634031073187070640152) (lf 6375612447) (lf 6375612447)) (node (lf 129757137731789) (lf 136354475212896) (lf 129757137731789) (lf 129757137731789)) (node (lf 15906726117) (lf 138001997414442) (lf 15906726117) (lf 15906726117)) (node (lf 3539285) (lf 7305631310497920057364) (lf 3539285) (lf 3539285))) (node (node (lf 15637880997) (lf 139648446742556) (lf 15637880997) (lf 15637880997)) (node (lf 103367511405016791359471638) (lf 9150593984532266614870) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023669) (lf 1130534361642156102) (lf 2023669) (lf 2023669)) (node (lf 102264782405656) (lf 118759604551706) (lf 102264782405656) (lf 102264782405656)))) (node (node (node (lf 3288473613) (lf 1753174) (lf 8560145030894435418160) (lf 3288473613)) (node (lf 11437512784544503480342) (lf 8634031088580233429044) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 140202833862875) (lf 16844668940) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445881521099734106334) (lf 828753600028393480) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 101715094462613) (lf 8633778871607937433624) (lf 1071984262045827146) (lf 101715094462613)) (node (lf 56630687883331) (lf 8634058113476532584506) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143526599) (lf 1130500274231050272) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227943) (lf 96760244682764) (lf 3227943) (lf 3227943))) (node (node (lf 10625756950164884619280) (lf 8486511163792654336024) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 62128917192721) (lf 139654620758136) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856897071) (lf 1130517867491098672) (lf 62129856897071) (lf 62129856897071)) (node (lf 3342687) (lf 936830091722833940) (lf 3342687) (lf 3342687))) (node (node (lf 10994520702001000833058) (lf 9150395803058917769260) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 66526426882133) (lf 8855473103149164445786) (lf 66526426882133) (lf 66526426882133)) (node (lf 2040053) (lf 1130534363252768862) (lf 2040053) (lf 2040053)) (node (lf 102265050841116) (lf 8191327234213792120864) (lf 102265050841116) (lf 102265050841116)))) (node (node (node (lf 46731190509587) (lf 136353133035596) (lf 114361557975114) (lf 46731190509587)) (node (lf 12416639129) (lf 8633913996089433210934) (lf 12416639129) (lf 12416639129)) (node (lf 123710025179345) (lf 1103489670777962516) (lf 123710025179345) (lf 123710025179345)) (node (lf 3449251) (lf 7305703361494888349704) (lf 3449251) (lf 3449251))) (node (node (lf 119309428007049) (lf 8486313005409049673752) (lf 119309428007049) (lf 119309428007049)) (node (lf 14564253833) (lf 126457528238156) (lf 14564253833) (lf 14564253833)) (node (lf 1621361844068098150) (lf 1130500274499485732) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3473717) (lf 4966400012) (lf 3473717) (lf 3473717))) (node (node (lf 55528894341157) (lf 7895981168451274506268) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107586627) (lf 9150666036628746534988) (lf 6107586627) (lf 6107586627)) (node (lf 139654084813034) (lf 134704671424600) (lf 139654084813034) (lf 139654084813034)) (node (lf 3457387) (lf 7969786155846221561878) (lf 3457387) (lf 3457387))) (node (node (lf 15839133869) (lf 128654404042796) (lf 15839133869) (lf 15839133869)) (node (lf 15101272279) (lf 9150639029324633423974) (lf 15101272279) (lf 15101272279)) (node (lf 16712130791) (lf 666607513386516488) (lf 16712130791) (lf 16712130791)) (node (lf 1409068) (lf 91264431505446) (lf 1409068) (lf 1409068))))) (node (node (node (node (lf 4630618117) (lf 126455917625396) (lf 936839987327483942) (lf 4630618117)) (node (lf 16107577516) (lf 100067638165556) (lf 16107577516) (lf 16107577516)) (node (lf 1558297154224275530) (lf 1103478674856214536) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 9445854497302812360920) (lf 8559964864919107715080) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 30238650343447) (lf 131956025983066) (lf 8781541996272953114686) (lf 30238650343447)) (node (lf 1564735) (lf 8412697182392592056374) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 1130517865746268182) (lf 15504023779) (lf 15504023779)) (node (lf 3260687) (lf 8781541966586139164680) (lf 3260687) (lf 3260687))) (node (node (lf 2214830101) (lf 136349643374616) (lf 2214830101) (lf 2214830101)) (node (lf 58829979607107) (lf 136353804124246) (lf 58829979607107) (lf 58829979607107)) (node (lf 1925227) (lf 1130525563401519142) (lf 1925227) (lf 1925227)) (node (lf 3260747) (lf 828744804740546580) (lf 3260747) (lf 3260747))) (node (node (lf 11208532105) (lf 8043618171436002656284) (lf 11208532105) (lf 11208532105)) (node (lf 9003002018649834406036) (lf 9150621005030519259220) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445818464107210014896) (lf 138001863229508) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3187075) (lf 87963749056538) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9887652997286160605188) (lf 116560715481146) (lf 1044939574134423594) (lf 9887652997286160605188)) (node (lf 99517816152213) (lf 131953475846196) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690034775) (lf 1130525561388253192) (lf 53332690034775) (lf 53332690034775)) (node (lf 2007261) (lf 7305631303900850290696) (lf 2007261) (lf 2007261))) (node (node (lf 48930482233367) (lf 131957099724906) (lf 1071965570347909190) (lf 48930482233367)) (node (lf 1613893) (lf 136351925076026) (lf 1613893) (lf 1613893)) (node (lf 57731273482311) (lf 138001997414426) (lf 57731273482311) (lf 57731273482311)) (node (lf 3195163) (lf 936830091722391564) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 8043744270026546003992) (lf 4228112407) (lf 4228112407)) (node (lf 5436465223) (lf 131956697071716) (lf 5436465223) (lf 5436465223)) (node (lf 16175177933) (lf 138003608223786) (lf 16175177933) (lf 16175177933)) (node (lf 3490135) (lf 8781370836397368541204) (lf 3490135) (lf 3490135))) (node (node (lf 15637815433) (lf 8855392004271011168284) (lf 15637815433) (lf 15637815433)) (node (lf 135804250415303) (lf 8634112172065223917654) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007219) (lf 134705744511050) (lf 2007219) (lf 2007219)) (node (lf 117657945423896) (lf 1044953867785797658) (lf 117657945423896) (lf 117657945423896)))) (node (node (node (lf 5435957257) (lf 1884262) (lf 8560262124484747264048) (lf 5435957257)) (node (lf 101717107859607) (lf 8265105214304626065460) (lf 101717107859607) (lf 101717107859607)) (node (lf 1144037465621479638) (lf 138001460477964) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 17249067249) (lf 7674593206973476683784) (lf 17249067249) (lf 17249067249))) (node (node (lf 119307817394327) (lf 6641602569237720039448) (lf 8560289168072744091736) (lf 119307817394327)) (node (lf 1468229559387799623) (lf 8634103149472806371386) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 9076870068535266394310) (lf 137999447310368) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162411) (lf 118753161592844) (lf 3162411) (lf 3162411))) (node (node (lf 15033704604) (lf 9150611964845915668504) (lf 15033704604) (lf 15033704604)) (node (lf 12396716473473078771728) (lf 8265105227498765598796) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 69826438324303) (lf 1103509463866605616) (lf 69826438324303) (lf 69826438324303)) (node (lf 3490145) (lf 828750302432985110) (lf 3490145) (lf 3490145))) (node (node (lf 1417261) (lf 102266124582956) (lf 1417261) (lf 1417261)) (node (lf 66526426882073) (lf 9372026973210245202010) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023543) (lf 675614712372756488) (lf 2023543) (lf 2023543)) (node (lf 117658213859356) (lf 855774093314965540) (lf 117658213859356) (lf 117658213859356)))) (node (node (node (lf 46731190509573) (lf 123159530176596) (lf 130854232637514) (lf 46731190509573)) (node (lf 136901614280857) (lf 117659958689846) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709890961617) (lf 1103509461987557396) (lf 123709890961617) (lf 123709890961617)) (node (lf 3383707) (lf 891813890416492552) (lf 3383707) (lf 3383707))) (node (node (lf 7969822186296669536392) (lf 9371756720948718764056) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 14027366537) (lf 139651667968076) (lf 14027366537) (lf 14027366537)) (node (lf 15638257893) (lf 1103489671851704356) (lf 15638257893) (lf 15638257893)) (node (lf 3522871) (lf 972874282441244684) (lf 3522871) (lf 3522871))) (node (node (lf 12148121765) (lf 8855211860285916020764) (lf 12148121765) (lf 12148121765)) (node (lf 14698602707) (lf 8412679184486756958292) (lf 14698602707) (lf 14698602707)) (node (lf 62129856913489) (lf 134706147819630) (lf 62129856913489) (lf 62129856913489)) (node (lf 3342703) (lf 1044936278686892054) (lf 3342703) (lf 3342703))) (node (node (lf 3288719399) (lf 8043699245025388494892) (lf 3288719399) (lf 3288719399)) (node (lf 14564384921) (lf 9150666053121420951658) (lf 14564384921) (lf 14564384921)) (node (lf 17114783959) (lf 828743704423596040) (lf 17114783959) (lf 17114783959)) (node (lf 123156845821996) (lf 882806693175001126) (lf 123156845821996) (lf 123156845821996)))))) (node (node (node (node (node (lf 548869) (lf 136350985551916) (lf 999900283486847014) (lf 548869)) (node (lf 7449468971) (lf 9371900847131911159852) (lf 7449468971) (lf 7449468971)) (node (lf 16711885013) (lf 1103463281693196296) (lf 16711885013) (lf 16711885013)) (node (lf 2039929) (lf 6124994647185017716744) (lf 2039929) (lf 2039929))) (node (node (lf 99516339658901) (lf 136353669906516) (lf 1044953873154637912) (lf 99516339658901)) (node (lf 3959775259) (lf 128655075131446) (lf 3959775259) (lf 3959775259)) (node (lf 9445746397716005191888) (lf 1103472078725873686) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3293449) (lf 1071957875511640072) (lf 3293449) (lf 3293449))) (node (node (lf 50031738724379) (lf 8264979098121896673304) (lf 50031738724379) (lf 50031738724379)) (node (lf 14564335753) (lf 126458065109076) (lf 14564335753) (lf 14564335753)) (node (lf 16712016103) (lf 1130500274633703462) (lf 16712016103) (lf 16712016103)) (node (lf 3227973) (lf 118759604551692) (lf 3227973) (lf 3227973))) (node (node (lf 1368103) (lf 8412526031313100505116) (lf 1368103) (lf 1368103)) (node (lf 48933972254741) (lf 9371909876321398472788) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657386792662138928) (lf 1130512370872401982) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 3359091) (lf 8560145016600784257046) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1188963496839159812) (lf 1490998) (lf 8560289140584953397286) (lf 1188963496839159812)) (node (lf 3691405347) (lf 102266661453876) (lf 3691405347) (lf 3691405347)) (node (lf 15101305051) (lf 1130507969201946632) (lf 15101305051) (lf 15101305051)) (node (lf 2089211) (lf 101164196773896) (lf 2089211) (lf 2089211))) (node (node (lf 10256777044239291965458) (lf 128657893703776) (lf 8560226103384309628990) (lf 10256777044239291965458)) (node (lf 69823216672815) (lf 9371981917422762115126) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731139018789) (lf 137999446966298) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277077) (lf 81365605449740) (lf 3277077) (lf 3277077))) (node (node (lf 120957017759892) (lf 8486421091800106762264) (lf 120957017759892) (lf 120957017759892)) (node (lf 44535388921869) (lf 128657491050586) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630361895557480490) (lf 134701985955882) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3244369) (lf 81368826724372) (lf 3244369) (lf 3244369))) (node (node (lf 12416508041) (lf 119857237147676) (lf 12416508041) (lf 12416508041)) (node (lf 52232775721031) (lf 8412697199984778100822) (lf 52232775721031) (lf 52232775721031)) (node (lf 974947) (lf 138001997447238) (lf 974947) (lf 974947)) (node (lf 3408255) (lf 90162772344858) (lf 3408255) (lf 3408255)))) (node (node (node (lf 647185) (lf 126456320278586) (lf 118753161986090) (lf 647185)) (node (lf 1098979476296204436) (lf 8486421107193269551156) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 69825364451415) (lf 16844537868) (lf 69825364451415) (lf 69825364451415)) (node (lf 1720444884563640414) (lf 738665108498317320) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 48930482233353) (lf 139654620758136) (lf 972891874627551306) (lf 48930482233353)) (node (lf 11953940561512599404548) (lf 8634031091878768312378) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 56631493189671) (lf 134705744511002) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178785) (lf 882787994900283404) (lf 3178785) (lf 3178785))) (node (node (lf 53328528793625) (lf 8855401009271242670104) (lf 53328528793625) (lf 53328528793625)) (node (lf 7449731147) (lf 136354877866086) (lf 7449731147) (lf 7449731147)) (node (lf 8855504637150434525356) (lf 138001058758704) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3391835) (lf 936830091722571796) (lf 3391835) (lf 3391835))) (node (node (lf 1044936279761125512) (lf 8855401011470265925660) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8191327264458147414166) (lf 8412724223781565628506) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056419) (lf 1130525566220091472) (lf 2056419) (lf 2056419)) (node (lf 128653061865496) (lf 1044936279357980704) (lf 128653061865496) (lf 128653061865496)))) (node (node (node (lf 1812111379) (lf 117661435084876) (lf 107764488159300) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 9150593965840568942644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690018385) (lf 138003608223756) (lf 53332690018385) (lf 53332690018385)) (node (lf 1157564758855909600) (lf 101164196904968) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 119307817394325) (lf 9150359763266782461976) (lf 119307817394325) (lf 119307817394325)) (node (lf 14564253893) (lf 8855491099955487916090) (lf 14564253893) (lf 14564253893)) (node (lf 9076870067985174806694) (lf 1130525562998865952) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408175) (lf 972865486348091404) (lf 3408175) (lf 3408175))) (node (node (lf 3422855203) (lf 9150666008041444212760) (lf 3422855203) (lf 3422855203)) (node (lf 131956429430988) (lf 8486529206778466173004) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192090855) (lf 138001461477438) (lf 132507192090855) (lf 132507192090855)) (node (lf 3457381) (lf 8560027923010472411158) (lf 3457381) (lf 3457381))) (node (node (lf 24741897609229) (lf 112161729380396) (lf 24741897609229) (lf 24741897609229)) (node (lf 12691900407449987498068) (lf 8634112177562782056544) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 8523800679) (lf 792708304429219848) (lf 8523800679) (lf 8523800679)) (node (lf 128653330300956) (lf 8560081973902582349860) (lf 128653330300956) (lf 128653330300956))))) (node (node (node (node (lf 1161964990027153412) (lf 1474612) (lf 8191210143922015158310) (lf 1161964990027153412)) (node (lf 91277957943850287122169894) (lf 9150566939844758159404) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101272217) (lf 1103469878763061256) (lf 15101272217) (lf 15101272217)) (node (lf 206716307046488) (lf 7010438362724686807048) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 98966516727957) (lf 131955757547606) (lf 1071984267011932264) (lf 98966516727957)) (node (lf 16778748082) (lf 8043699250522946633782) (lf 16778748082) (lf 16778748082)) (node (lf 9445746397715736690848) (lf 1130500273559961622) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3244301) (lf 8191210127429340741640) (lf 3244301) (lf 3244301))) (node (node (lf 10404369013426501156891) (lf 117657945423896) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 972891882010476680) (lf 139652204838996) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16712016101) (lf 1103489671985922086) (lf 16712016101) (lf 16712016101)) (node (lf 3227975) (lf 1044939574134423564) (lf 3227975) (lf 3227975))) (node (node (lf 1324114368627269666) (lf 9150395794262824747036) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 1531272257522401300) (lf 9150593983432754987092) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 141303419363537) (lf 1130522266477199422) (lf 141303419363537) (lf 141303419363537)) (node (lf 3375481) (lf 8781541974282720559126) (lf 3375481) (lf 3375481)))) (node (node (node (lf 145137145610249) (lf 126456051843126) (lf 972874282441244714) (lf 145137145610249)) (node (lf 12550856883) (lf 116560312827956) (lf 12550856883) (lf 12550856883)) (node (lf 15101305045) (lf 134699301814280) (lf 15101305045) (lf 15101305045)) (node (lf 2105595) (lf 936823494652674056) (lf 2105595) (lf 2105595))) (node (node (lf 117659959230615) (lf 128658162139236) (lf 8781650082664010203198) (lf 117659959230615)) (node (lf 139650796044470) (lf 117660227125306) (lf 139650796044470) (lf 139650796044470)) (node (lf 1603338648727093284) (lf 134701985955866) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3277079) (lf 81366679191564) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 8265096191712208519192) (lf 2214846491) (lf 2214846491)) (node (lf 1062970472298815684) (lf 126458870415456) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 137454793089250) (lf 134702925594666) (lf 137454793089250) (lf 137454793089250)) (node (lf 3424597) (lf 720657307058569236) (lf 3424597) (lf 3424597))) (node (node (lf 11879620745) (lf 128653330300956) (lf 11879620745) (lf 11879620745)) (node (lf 52232641372183) (lf 8412724221582542372950) (lf 52232641372183) (lf 52232641372183)) (node (lf 811059) (lf 1103509465343000646) (lf 811059) (lf 811059)) (node (lf 85772107743256) (lf 891803990382395418) (lf 85772107743256) (lf 85772107743256)))) (node (node (node (lf 1216014783430770704) (lf 139650460008506) (lf 972878686393663536) (lf 1216014783430770704)) (node (lf 11437512784544503578662) (lf 8265096207105371308084) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 105785658228184424664121374) (lf 134701314785292) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358887615) (lf 8191093033839028895752) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10330573015638421438472) (lf 8264843990133075312664) (lf 1044953867785797706) (lf 10330573015638421438472)) (node (lf 125908377247941) (lf 9150548933142830039098) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777095) (lf 1130494776672829472) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309861) (lf 87963077918732) (lf 3309861) (lf 3309861))) (node (node (lf 10625473221738958618640) (lf 8412697165899917639704) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1712209) (lf 139653681234026) (lf 1712209) (lf 1712209)) (node (lf 62129856929871) (lf 1130512369932877872) (lf 62129856929871) (lf 62129856929871)) (node (lf 3244383) (lf 1071957876316946452) (lf 3244383) (lf 3244383))) (node (node (lf 32438747488291) (lf 98967589650476) (lf 32438747488291) (lf 32438747488291)) (node (lf 9076798001593970114710) (lf 8486529214475047567450) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859763) (lf 1103509466550960216) (lf 1859763) (lf 1859763)) (node (lf 94568469331996) (lf 8191210140623480274976) (lf 94568469331996) (lf 94568469331996)))) (node (node (node (lf 1220629) (lf 126457528238156) (lf 999907981276201030) (lf 1220629)) (node (lf 12416639157) (lf 9372026952319524274228) (lf 12416639157) (lf 12416639157)) (node (lf 1585320401457315920) (lf 1103478675661520916) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227907) (lf 936823494652805128) (lf 3227907) (lf 3227907))) (node (node (lf 101715631349897) (lf 7896017195049270280216) (lf 101715631349897) (lf 101715631349897)) (node (lf 15638077639) (lf 119860458373196) (lf 15638077639) (lf 15638077639)) (node (lf 66528037642343) (lf 134701180600356) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260721) (lf 101166210138124) (lf 3260721) (lf 3260721))) (node (node (lf 6644097059) (lf 6862963500321660567580) (lf 6644097059) (lf 6644097059)) (node (lf 6107619411) (lf 8855473095452583051340) (lf 6107619411) (lf 6107619411)) (node (lf 1144046262788374758) (lf 16845832266) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3342697) (lf 8781397859094644441110) (lf 3342697) (lf 3342697))) (node (node (lf 3020201997) (lf 123156845821996) (lf 3020201997) (lf 3020201997)) (node (lf 14564384981) (lf 9150666047623862812768) (lf 14564384981) (lf 14564384981)) (node (lf 7986798647) (lf 936823494652559368) (lf 7986798647) (lf 7986798647)) (node (lf 98967589650476) (lf 8560262117887677497380) (lf 98967589650476) (lf 98967589650476))))) (node (node (node (node (lf 4630585349) (lf 119858847760436) (lf 7969885243834116915238) (lf 4630585349)) (node (lf 1369155862660497424) (lf 9150620983040286703660) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1794139) (lf 1103473177297993736) (lf 1794139) (lf 1794139)) (node (lf 136905775325369) (lf 7674521149379438624776) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 954862087519273109) (lf 125358956118106) (lf 7969885257028256448574) (lf 954862087519273109)) (node (lf 434221) (lf 8486466144289054965814) (lf 434221) (lf 434221)) (node (lf 7181475939) (lf 1130507970141470742) (lf 7181475939) (lf 7181475939)) (node (lf 3162383) (lf 891787497976676360) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 126454038577176) (lf 18143888236557) (lf 18143888236557)) (node (lf 1044953874766004360) (lf 126458199326806) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16712081641) (lf 1103496269055787046) (lf 16712081641) (lf 16712081641)) (node (lf 3162443) (lf 675621309711040532) (lf 3162443) (lf 3162443))) (node (node (lf 15436529831) (lf 8633895967397272535068) (lf 15436529831) (lf 15436529831)) (node (lf 119311307415701) (lf 9150611997831264501844) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419314385) (lf 1130531062570352702) (lf 141303419314385) (lf 141303419314385)) (node (lf 3473785) (lf 8191291199919214952470) (lf 3473785) (lf 3473785)))) (node (node (node (lf 42334217707533) (lf 139650191573046) (lf 127555697705002) (lf 42334217707533)) (node (lf 3557072917) (lf 125356405981236) (lf 3557072917) (lf 3557072917)) (node (lf 14832803997) (lf 1103500665089097736) (lf 14832803997) (lf 14832803997)) (node (lf 2105581) (lf 6493974564656153624584) (lf 2105581) (lf 2105581))) (node (node (lf 18143619768341) (lf 131956831289446) (lf 936857579513528390) (lf 18143619768341)) (node (lf 4765294659) (lf 126456320278586) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 138001460477978) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490073) (lf 882786895388639244) (lf 3490073) (lf 3490073))) (node (node (lf 2080595991) (lf 8855392002071987912728) (lf 2080595991) (lf 2080595991)) (node (lf 129757137707204) (lf 139653010145376) (lf 129757137707204) (lf 129757137707204)) (node (lf 15906726093) (lf 16844931114) (lf 15906726093) (lf 15906726093)) (node (lf 3359063) (lf 720657309206052884) (lf 3359063) (lf 3359063))) (node (node (lf 15637717129) (lf 8412670146501176623132) (lf 15637717129) (lf 15637717129)) (node (lf 119311441748167) (lf 9371954913417183887446) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056437) (lf 138002668585034) (lf 2056437) (lf 2056437)) (node (lf 1245208) (lf 127555697704986) (lf 1245208) (lf 1245208)))) (node (node (node (lf 5435957261) (lf 1785946) (lf 8781505959779352690736) (lf 5435957261)) (node (lf 101717107957911) (lf 8855392017465150701620) (lf 101717107957911) (lf 101717107957911)) (node (lf 140202833862871) (lf 134701985955852) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445881521099734106302) (lf 7010510420318724866056) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 119307280507029) (lf 8855139800492854706200) (lf 8191327260602071187536) (lf 119307280507029)) (node (lf 56630687948871) (lf 8855419042361449857082) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805726941383) (lf 134702523744288) (lf 135805726941383) (lf 135805726941383)) (node (lf 3260711) (lf 104457765601292) (lf 3260711) (lf 3260711))) (node (node (lf 123705863938201) (lf 9150593950447406153752) (lf 123705863938201) (lf 123705863938201)) (node (lf 12396644407632502292496) (lf 7896161338824648720460) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 69826438324327) (lf 1103500667773452336) (lf 69826438324327) (lf 69826438324327)) (node (lf 3375457) (lf 855766396733440022) (lf 3375457) (lf 3375457))) (node (node (lf 10994736874783114616866) (lf 100067101294636) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 48934106603545) (lf 9371981937213971415130) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007269) (lf 1103512766159634536) (lf 2007269) (lf 2007269)) (node (lf 1277980) (lf 8560262115688654241824) (lf 1277980) (lf 1277980)))) (node (node (node (lf 29139004497941) (lf 139651667968076) (lf 118759604551754) (lf 29139004497941)) (node (lf 16711622839) (lf 9371783759039157452854) (lf 16711622839) (lf 16711622839)) (node (lf 123710025179297) (lf 1103490770289606676) (lf 123710025179297) (lf 123710025179297)) (node (lf 3482023) (lf 792708306174345224) (lf 3482023) (lf 3482023))) (node (node (lf 6789122479188201341064) (lf 8633886957998994522136) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15637995657) (lf 128656551526476) (lf 15637995657) (lf 15637995657)) (node (lf 132506789404901) (lf 134702523777060) (lf 132506789404901) (lf 132506789404901)) (node (lf 3506485) (lf 118753161723916) (lf 3506485) (lf 3506485))) (node (node (lf 55528894275589) (lf 8043555121041219354652) (lf 55528894275589) (lf 55528894275589)) (node (lf 6107586579) (lf 9372026965513663807564) (lf 6107586579) (lf 6107586579)) (node (lf 139654084813030) (lf 134705074077790) (lf 139654084813030) (lf 139654084813030)) (node (lf 3244399) (lf 855785094336987158) (lf 3244399) (lf 3244399))) (node (node (lf 15839109284) (lf 131952938975276) (lf 15839109284) (lf 15839109284)) (node (lf 136904298930391) (lf 9150666050922397696102) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130775) (lf 5903624711100845686792) (lf 16712130775) (lf 16712130775)) (node (lf 112161729380396) (lf 999890383049932838) (lf 112161729380396) (lf 112161729380396))))) (node (node (node (node (lf 2483200005) (lf 128654940913716) (lf 1044926379994988582) (lf 2483200005)) (node (lf 1466419) (lf 7822239241346715402292) (lf 1466419) (lf 1466419)) (node (lf 1126021967399051474) (lf 1130500272620437512) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445854497302812360888) (lf 8781325793804024987656) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 47832447000599) (lf 136354072559706) (lf 972881979022852158) (lf 47832447000599)) (node (lf 34638576148511) (lf 8634058111277509328950) (lf 34638576148511) (lf 34638576148511)) (node (lf 15772459235) (lf 1130522263792844822) (lf 15772459235) (lf 15772459235)) (node (lf 3293455) (lf 999873890375778312) (lf 3293455) (lf 3293455))) (node (node (lf 2214830093) (lf 139648178307096) (lf 2214830093) (lf 2214830093)) (node (lf 12175256455500821782594) (lf 139652339056726) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 61030076604459) (lf 1103509463195516966) (lf 61030076604459) (lf 61030076604459)) (node (lf 3293515) (lf 747678904554307604) (lf 3293515) (lf 3293515))) (node (node (lf 15637733541) (lf 8633913981795782049820) (lf 15637733541) (lf 15637733541)) (node (lf 9002984002601856041108) (lf 9150639019429028773972) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8892402629997261095088) (lf 1103500669115629636) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 3219847) (lf 855771894291628058) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9887797112474236461060) (lf 117660227125306) (lf 1071961172301299754) (lf 9887797112474236461060)) (node (lf 101716973625493) (lf 136351522422836) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825498701915) (lf 1103509461182251016) (lf 69825498701915) (lf 69825498701915)) (node (lf 1941725) (lf 7969714090555602108424) (lf 1941725) (lf 1941725))) (node (node (lf 48929945346057) (lf 136355146301546) (lf 8560262136579375169606) (lf 48929945346057)) (node (lf 55530505150531) (lf 139650460008506) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029942616135) (lf 16844931098) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244315) (lf 972858889278226444) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 8265105198911463276568) (lf 6375596055) (lf 6375596055)) (node (lf 6376005711) (lf 136354743648356) (lf 6376005711) (lf 6376005711)) (node (lf 16175177901) (lf 134705744511018) (lf 16175177901) (lf 16175177901)) (node (lf 3178841) (lf 738671707715567636) (lf 3178841) (lf 3178841))) (node (node (lf 15637880969) (lf 9150539909450900865052) (lf 15637880969) (lf 15637880969)) (node (lf 119311441649815) (lf 9150621006130030886998) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056439) (lf 138004279394378) (lf 2056439) (lf 2056439)) (node (lf 119856968712216) (lf 828753601639006240) (lf 119856968712216) (lf 119856968712216)))) (node (node (node (lf 3288604689) (lf 1917034) (lf 972881985465417790) (lf 3288604689)) (node (lf 105015642841239) (lf 8412679166894570913844) (lf 105015642841239) (lf 105015642841239)) (node (lf 139653010940122) (lf 138001997414412) (lf 139653010940122) (lf 139653010940122)) (node (lf 17249067233) (lf 7969741112153366380552) (lf 17249067233) (lf 17249067233))) (node (node (lf 101715094462601) (lf 94568200896536) (lf 8781695136252470034526) (lf 101715094462601)) (node (lf 12027736550504854511682) (lf 9150611983537613340730) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870068535266394278) (lf 1103496268653133856) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195179) (lf 87963749056524) (lf 3195179) (lf 3195179))) (node (node (lf 15033704600) (lf 9371972893730832941080) (lf 15033704600) (lf 15033704600)) (node (lf 15101206733) (lf 8634040108973627719756) (lf 15101206733) (lf 15101206733)) (node (lf 69826438291535) (lf 1130531061630828592) (lf 69826438291535) (lf 69826438291535)) (node (lf 3514795) (lf 7010483406417541988374) (lf 3514795) (lf 3514795))) (node (node (lf 26941055131685) (lf 7527109346167288709164) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526963769429) (lf 9372063002007264231514) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523817079) (lf 74768535617544) (lf 8523817079) (lf 8523817079)) (node (lf 119857237147676) (lf 972867685371428900) (lf 119857237147676) (lf 119857237147676)))) (node (node (node (lf 46732801187861) (lf 125358553464916) (lf 972891881070067792) (lf 46732801187861)) (node (lf 16711622809) (lf 119858981978166) (lf 16711622809) (lf 16711622809)) (node (lf 123709890896033) (lf 1130531059751780372) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178761) (lf 101164197167112) (lf 3178761) (lf 3178761))) (node (node (lf 7969822190145161576584) (lf 100065759117336) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 15638143173) (lf 117661971955796) (lf 15638143173) (lf 15638143173)) (node (lf 136905372803303) (lf 1103496268921569316) (lf 136905372803303) (lf 136905372803303)) (node (lf 3350935) (lf 1044931877552914444) (lf 3350935) (lf 3350935))) (node (node (lf 15369347237) (lf 6715425576528734748700) (lf 15369347237) (lf 15369347237)) (node (lf 119861130461395) (lf 8486466160781729382484) (lf 119861130461395) (lf 119861130461395)) (node (lf 62129856913457) (lf 138004682702958) (lf 62129856913457) (lf 62129856913457)) (node (lf 3375473) (lf 1071957876451164182) (lf 3375473) (lf 3375473))) (node (node (lf 4228259887) (lf 8265060173910305767468) (lf 4228259887) (lf 4228259887)) (node (lf 136903762043033) (lf 9372063010803357253738) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114783927) (lf 7010429355525432049672) (lf 17114783927) (lf 17114783927)) (node (lf 125355869110316) (lf 891813892429758502) (lf 125355869110316) (lf 125355869110316)))))) (node (node (node (node (node (lf 286739) (lf 139649520484396) (lf 1044936279760633894) (lf 286739)) (node (lf 4228243495) (lf 8265105209906579554348) (lf 4228243495) (lf 4228243495)) (node (lf 14564368537) (lf 1103464381204840456) (lf 14564368537) (lf 14564368537)) (node (lf 1693419988264484952) (lf 675614713715015688) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 117108525703317) (lf 123159664394326) (lf 1071975470918910040) (lf 117108525703317)) (node (lf 34638576050203) (lf 131953610063926) (lf 34638576050203) (lf 34638576050203)) (node (lf 8302034753247350751392) (lf 1130494776001740822) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326217) (lf 7305766411889671651336) (lf 3326217) (lf 3326217))) (node (node (lf 50031738740763) (lf 9150422813661565763608) (lf 50031738740763) (lf 50031738740763)) (node (lf 15638077577) (lf 128657088397396) (lf 15638077577) (lf 15638077577)) (node (lf 1908967) (lf 134702523793446) (lf 1908967) (lf 1908967)) (node (lf 3342661) (lf 127555697704972) (lf 3342661) (lf 3342661))) (node (node (lf 56628540137507) (lf 8486313007608072929308) (lf 56628540137507) (lf 56628540137507)) (node (lf 1531272257522516036) (lf 8412724220483030745172) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1657386792259289136) (lf 138001460576318) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 3391859) (lf 882787995303313430) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1188963496839159812) (lf 112162400469046) (lf 8781650069469870669862) (lf 1188963496839159812)) (node (lf 3691405331) (lf 7822257255745224917044) (lf 3691405331) (lf 3691405331)) (node (lf 14832853205) (lf 1103489669972656136) (lf 14832853205) (lf 14832853205)) (node (lf 2056427) (lf 855758700152045576) (lf 2056427) (lf 2056427))) (node (node (lf 118209782161559) (lf 131956428636256) (lf 8191327250706466537534) (lf 118209782161559)) (node (lf 69823216672799) (lf 9372062982216054931510) (lf 69823216672799) (lf 69823216672799)) (node (lf 1603338648727339076) (lf 137999715434522) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3162391) (lf 720657306387382284) (lf 3162391) (lf 3162391))) (node (node (lf 14765260957) (lf 8633995044390051610648) (lf 14765260957) (lf 14765260957)) (node (lf 42336231399437) (lf 131956025983066) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407546245347) (lf 138000520839210) (lf 131407546245347) (lf 131407546245347)) (node (lf 3342673) (lf 972858889278275604) (lf 3342673) (lf 3342673))) (node (node (lf 15637880999) (lf 123155772080156) (lf 15637880999) (lf 15637880999)) (node (lf 52232775720983) (lf 8486484176279750525014) (lf 52232775720983) (lf 52232775720983)) (node (lf 974931) (lf 1130517868967493702) (lf 974931) (lf 974931)) (node (lf 3441023) (lf 792723697592205338) (lf 3441023) (lf 3441023)))) (node (node (node (lf 385055) (lf 128655343566906) (lf 1044953867785797674) (lf 385055)) (node (lf 1499191) (lf 9150503893848021368884) (lf 1499191) (lf 1499191)) (node (lf 69825364451407) (lf 137999446966284) (lf 69825364451407) (lf 69825364451407)) (node (lf 1720444884563640382) (lf 7010501413119470108680) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10330573015638421454868) (lf 6346382606463792283672) (lf 999913472794427466) (lf 10330573015638421454868)) (node (lf 14295867589) (lf 9150539925943575281722) (lf 14295867589) (lf 14295867589)) (node (lf 61029808136231) (lf 138004279394330) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244321) (lf 82468338319372) (lf 3244321) (lf 3244321))) (node (node (lf 18143888220177) (lf 9150548914451132366872) (lf 18143888220177) (lf 18143888220177)) (node (lf 6375989319) (lf 139653412798566) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 1130507971886301232) (lf 1957999) (lf 1957999)) (node (lf 3440987) (lf 855785094202769428) (lf 3440987) (lf 3440987))) (node (node (lf 1044936280432230536) (lf 8634058096983858167836) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 9076798002144061571222) (lf 8486511200076538052698) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056403) (lf 1103509466014089296) (lf 2056403) (lf 2056403)) (node (lf 131951596797976) (lf 1071957877122252832) (lf 131951596797976) (lf 131951596797976)))) (node (node (node (lf 1812127763) (lf 119860458373196) (lf 936856486981271620) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 9371972909123995729972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690018337) (lf 134705744510988) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162371) (lf 855758700152176648) (lf 3162371) (lf 3162371))) (node (node (lf 101715094446217) (lf 9371720692151699734552) (lf 101715094446217) (lf 101715094446217)) (node (lf 15637995717) (lf 9371999934020294885434) (lf 15637995717) (lf 15637995717)) (node (lf 1908841) (lf 1103509462792863776) (lf 1908841) (lf 1908841)) (node (lf 3178801) (lf 855774093314916364) (lf 3178801) (lf 3178801))) (node (node (lf 6644080675) (lf 9372026936926361485336) (lf 6644080675) (lf 6644080675)) (node (lf 1728595) (lf 8855464088253328293964) (lf 1728595) (lf 1728595)) (node (lf 140203907735787) (lf 134703329247300) (lf 140203907735787) (lf 140203907735787)) (node (lf 3506533) (lf 828753600967917590) (lf 3506533) (lf 3506533))) (node (node (lf 3020251149) (lf 116559775957036) (lf 3020251149) (lf 3020251149)) (node (lf 12691792317210438565912) (lf 8855473106447699329120) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 8523800663) (lf 855758700151930888) (lf 8523800663) (lf 8523800663)) (node (lf 131951865233436) (lf 972878685588357156) (lf 131951865233436) (lf 131951865233436))))) (node (node (node (node (lf 872488965) (lf 112162266251316) (lf 8560145025396877279270) (lf 872488965)) (node (lf 1450033) (lf 8486511174787770613804) (lf 1450033) (lf 1450033)) (node (lf 136904298930329) (lf 1130491476527284232) (lf 136904298930329) (lf 136904298930329)) (node (lf 141303956300009) (lf 7231799291609604079624) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 116558702772373) (lf 136353804124246) (lf 8191237178713918963774) (lf 116558702772373)) (node (lf 483381) (lf 8633995060882726027318) (lf 483381) (lf 483381)) (node (lf 9445746396616225063072) (lf 134702523662358) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3260685) (lf 8560145008904202862600) (lf 3260685) (lf 3260685))) (node (node (lf 10404369013426501148690) (lf 119856968712216) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1044949476048404616) (lf 119861129461846) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16712016101) (lf 1103490771497566246) (lf 16712016101) (lf 16712016101)) (node (lf 3260743) (lf 108856617779212) (lf 3260743) (lf 3260743))) (node (node (lf 1324114369164197927) (lf 9371756723147742019612) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 119311307530389) (lf 9371954912317672259668) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507191877809) (lf 1103503967247908926) (lf 132507191877809) (lf 132507191877809)) (node (lf 3408249) (lf 936831191234461718) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1253513) (lf 128655075131446) (lf 1044931877552914474) (lf 1253513)) (node (lf 102266796671155) (lf 117659824472116) (lf 102266796671155) (lf 102266796671155)) (node (lf 15101305037) (lf 137997836697608) (lf 15101305037) (lf 15101305037)) (node (lf 2056429) (lf 999873890375385096) (lf 2056429) (lf 2056429))) (node (node (lf 117659959230615) (lf 136354743648356) (lf 8781695118660283990078) (lf 117659959230615)) (node (lf 17047216314) (lf 119859250413626) (lf 17047216314) (lf 17047216314)) (node (lf 9003074085041039229124) (lf 138000520839194) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293463) (lf 792714901499052044) (lf 3293463) (lf 3293463))) (node (node (lf 2214846487) (lf 8412670144302153367576) (lf 2214846487) (lf 2214846487)) (node (lf 120960239378628) (lf 128657893703776) (lf 120960239378628) (lf 120960239378628)) (node (lf 137454927306978) (lf 138001460477994) (lf 137454927306978) (lf 137454927306978)) (node (lf 3473749) (lf 828750302298767380) (lf 3473749) (lf 3473749))) (node (node (lf 15637815461) (lf 131951865233436) (lf 15637815461) (lf 15637815461)) (node (lf 103367511432038939215151174) (lf 8486511197877514797142) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 679987) (lf 1130531063107223622) (lf 679987) (lf 679987)) (node (lf 94568200896536) (lf 999890383049900058) (lf 94568200896536) (lf 94568200896536)))) (node (node (node (lf 1140957193) (lf 1671244) (lf 1044936280431722544) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 8412670159695316156468) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 105785658223678075989245982) (lf 137999849668620) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 140204310388959) (lf 747672307753074696) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88520954929301) (lf 8412417942723020161048) (lf 1071975465952673866) (lf 88520954929301)) (node (lf 125358554316997) (lf 8265123232001670463546) (lf 125358554316997) (lf 125358554316997)) (node (lf 131407277777063) (lf 137999447048224) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162407) (lf 90162369609740) (lf 3162407) (lf 3162407))) (node (node (lf 87046200935750735069642768) (lf 9371927857734559154200) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 62128917192781) (lf 136355548954736) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856929839) (lf 138000521052208) (lf 62129856929839) (lf 62129856929839)) (node (lf 3277151) (lf 882786895791685652) (lf 3277151) (lf 3277151))) (node (node (lf 58827831894059) (lf 7822230229749414133804) (lf 58827831894059) (lf 58827831894059)) (node (lf 1777753) (lf 9371972930014716657754) (lf 1777753) (lf 1777753)) (node (lf 1728691) (lf 1130534362850115672) (lf 1728691) (lf 1728691)) (node (lf 98966515908636) (lf 8560145022098342395936) (lf 98966515908636) (lf 98966515908636)))) (node (node (node (lf 15944596496403) (lf 128656551526476) (lf 1044943977549987910) (lf 15944596496403)) (node (lf 101717107974297) (lf 102266795671606) (lf 101717107974297) (lf 101717107974297)) (node (lf 1585320401457315872) (lf 134702523645972) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3252619) (lf 999873890375516168) (lf 3252619) (lf 3252619))) (node (node (lf 119307817394313) (lf 8264952076524132401176) (lf 119307817394313) (lf 119307817394313)) (node (lf 14027382921) (lf 123158993305676) (lf 14027382921) (lf 14027382921)) (node (lf 66528037642341) (lf 137999715483684) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309873) (lf 1071947978161569804) (lf 3309873) (lf 3309873))) (node (node (lf 1351717) (lf 94568469331996) (lf 1351717) (lf 1351717)) (node (lf 5839151171) (lf 9150621000632472748108) (lf 5839151171) (lf 5839151171)) (node (lf 1144046262788374758) (lf 134704134553680) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3391851) (lf 82468338483222) (lf 3391851) (lf 3391851))) (node (node (lf 11812577444) (lf 125355869110316) (lf 11812577444) (lf 11812577444)) (node (lf 136903762043093) (lf 9372026976508780085344) (lf 136903762043093) (lf 136903762043093)) (node (lf 7986667575) (lf 999873890375270408) (lf 7986667575) (lf 7986667575)) (node (lf 100067101294636) (lf 101166210170918) (lf 100067101294636) (lf 100067101294636))))) (node (node (node (node (lf 1409392645) (lf 123157382692916) (lf 8191246172719034187814) (lf 1409392645)) (node (lf 1369155862660481040) (lf 9150666019036560490540) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 52232909905995) (lf 1130494775062216712) (lf 52232909905995) (lf 52232909905995)) (node (lf 141303956185273) (lf 7969669054559328321544) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237015) (lf 126458467762266) (lf 8191246185913173721150) (lf 1237015)) (node (lf 434205) (lf 9150548930943806783542) (lf 434205) (lf 434205)) (node (lf 7181492323) (lf 1103489670912180246) (lf 7181492323) (lf 7181492323)) (node (lf 3211535) (lf 7969885227341442498568) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 128653061865496) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829979623499) (lf 128657222615126) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974505) (lf 1130517866820010022) (lf 1974505) (lf 1974505)) (node (lf 3195211) (lf 5903633724897170210836) (lf 3195211) (lf 3195211))) (node (node (lf 11879637157) (lf 102265050841116) (lf 11879637157) (lf 11879637157)) (node (lf 121510330671253) (lf 8634112170965712289876) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419117745) (lf 1130534361105285182) (lf 141303419117745) (lf 141303419117745)) (node (lf 3506553) (lf 8560262110191096102934) (lf 3506553) (lf 3506553)))) (node (node (node (lf 42333143932933) (lf 1523770) (lf 891817184522125354) (lf 42333143932933)) (node (lf 1387137825643986964) (lf 126455917625396) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832738461) (lf 1130522262853320712) (lf 14832738461) (lf 14832738461)) (node (lf 2105565) (lf 828750301493461000) (lf 2105565) (lf 2105565))) (node (node (lf 13745439023113) (lf 136354877866086) (lf 999907975236239430) (lf 13745439023113)) (node (lf 5033730115) (lf 128655343566906) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041038983332) (lf 134703328296986) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522841) (lf 891794094777597964) (lf 3522841) (lf 3522841))) (node (node (lf 4228112411) (lf 9150539907251877609496) (lf 4228112411) (lf 4228112411)) (node (lf 1062970472298815684) (lf 126459138850916) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 15906726061) (lf 138002668585002) (lf 15906726061) (lf 15906726061)) (node (lf 3408215) (lf 7674566191972782178324) (lf 3408215) (lf 3408215))) (node (node (lf 12416589961) (lf 8486457122796149047324) (lf 12416589961) (lf 12416589961)) (node (lf 122610110881991) (lf 9150611998930776129622) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007267) (lf 138003205521482) (lf 2007267) (lf 2007267)) (node (lf 112160387203096) (lf 891817184522125338) (lf 112160387203096) (lf 112160387203096)))) (node (node (node (lf 2214731785) (lf 1835104) (lf 891809488209231920) (lf 2214731785)) (node (lf 105015777091751) (lf 9150539922645040398388) (lf 105015777091751) (lf 105015777091751)) (node (lf 140202699612375) (lf 138000520839180) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881521099733975230) (lf 7305658325498614562824) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88520954929289) (lf 9150287705672744402968) (lf 8560262142076933308496) (lf 88520954929289)) (node (lf 1468220762757849154) (lf 9371927876426256826426) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 135805726941351) (lf 1130507970812559392) (lf 135805726941351) (lf 135805726941351)) (node (lf 3309863) (lf 108856348983308) (lf 3309863) (lf 3309863))) (node (node (lf 10805805208) (lf 9371954879332323426328) (lf 10805805208) (lf 10805805208)) (node (lf 12396716465226540220432) (lf 8265096220299510841420) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 61030076833871) (lf 1103503966308384816) (lf 61030076833871) (lf 61030076833871)) (node (lf 3408225) (lf 999881586956779542) (lf 3408225) (lf 3408225))) (node (node (lf 10994736881380318609451) (lf 8043600165833586163756) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 66526963769431) (lf 8855491117547673960538) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007253) (lf 1130534363923857512) (lf 2007253) (lf 2007253)) (node (lf 112160655638556) (lf 8560289137286418513952) (lf 112160655638556) (lf 112160655638556)))) (node (node (node (lf 46731190542357) (lf 117661971955796) (lf 122058139484234) (lf 46731190542357)) (node (lf 12416622745) (lf 112162400469046) (lf 12416622745) (lf 12416622745)) (node (lf 123710025113761) (lf 1103496267847827476) (lf 123710025113761) (lf 123710025113761)) (node (lf 3514795) (lf 7674638242969750470664) (lf 3514795) (lf 3514795))) (node (node (lf 7969714099905612644488) (lf 8855247886883911794712) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 14564335813) (lf 131955086458956) (lf 14564335813) (lf 14564335813)) (node (lf 136904835916005) (lf 138001058660388) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359031) (lf 127550328487948) (lf 3359031) (lf 3359031))) (node (node (lf 10773132750418740527108) (lf 8264916049926136627228) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14430150867) (lf 9372062994310682837068) (lf 14430150867) (lf 14430150867)) (node (lf 139654017663206) (lf 138003608961118) (lf 139654017663206) (lf 139654017663206)) (node (lf 3285391) (lf 972878684648833046) (lf 3285391) (lf 3285391))) (node (node (lf 129754184655012) (lf 136350985551916) (lf 129754184655012) (lf 129754184655012)) (node (lf 123709622509721) (lf 9372026979807314968678) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712130743) (lf 6124985639985762959368) (lf 16712130743) (lf 16712130743)) (node (lf 117659287601196) (lf 1071947978161602598) (lf 117659287601196) (lf 117659287601196))))) (node (node (node (node (lf 4630683653) (lf 131953475846196) (lf 1071947978161864742) (lf 4630683653)) (node (lf 3691421747) (lf 7896026217641687826484) (lf 3691421747) (lf 3691421747)) (node (lf 137453853442267) (lf 134702523547656) (lf 137453853442267) (lf 137453853442267)) (node (lf 9445854497302812229816) (lf 747672307484540936) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10256632915856673923090) (lf 139652607492186) (lf 1044939574134521918) (lf 10256632915856673923090)) (node (lf 69823216705591) (lf 9371927874227233570870) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772475619) (lf 1130525562327777302) (lf 15772475619) (lf 15772475619)) (node (lf 3326223) (lf 8560262102494514708488) (lf 3326223) (lf 3326223))) (node (node (lf 1946329101) (lf 7896125281440327368728) (lf 1946329101) (lf 1946329101)) (node (lf 12175328519692063694914) (lf 123159932829786) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 58830516477995) (lf 1130531060959739942) (lf 58830516477995) (lf 58830516477995)) (node (lf 3342667) (lf 81366679240724) (lf 3342667) (lf 3342667))) (node (node (lf 12416589991) (lf 112160655638556) (lf 12416589991) (lf 12416589991)) (node (lf 9003002017000365523092) (lf 9371999948313946046548) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445818464107209818288) (lf 1103503967650562116) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3416479) (lf 891800691847462938) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9887797121270329483268) (lf 119859250413626) (lf 107757106135082) (lf 9887797121270329483268)) (node (lf 1098979476296319140) (lf 139650057355316) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825498701911) (lf 1103512759717183496) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153058959936815324) (lf 8191075019440519381000) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 18143619751945) (lf 139653681234026) (lf 8781623065464292442182) (lf 18143619751945)) (node (lf 55531042021443) (lf 8043699252721969889338) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029942616103) (lf 138002668584986) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277083) (lf 999880487445102604) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 8412679151501408124952) (lf 6375858207) (lf 6375858207)) (node (lf 7449747535) (lf 139653278580836) (lf 7449747535) (lf 7449747535)) (node (lf 15906676941) (lf 138004279394346) (lf 15906676941) (lf 15906676941)) (node (lf 3227993) (lf 7674584206371291693076) (lf 3227993) (lf 3227993))) (node (node (lf 828759099600830600) (lf 9371900838335818137628) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 122609976631495) (lf 9371981935014948159574) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023651) (lf 138004682096714) (lf 2023651) (lf 2023651)) (node (lf 123155503644696) (lf 87965896622112) (lf 123155503644696) (lf 123155503644696)))) (node (node (node (lf 5436088337) (lf 1966192) (lf 999903583229689918) (lf 5436088337)) (node (lf 105015642742935) (lf 8855401024664405458996) (lf 105015642742935) (lf 105015642742935)) (node (lf 139653010940118) (lf 16844931084) (lf 139653010940118) (lf 139653010940118)) (node (lf 17249018097) (lf 8191102041038283653128) (lf 17249018097) (lf 17249018097))) (node (node (lf 119309428007063) (lf 7822194189957278826520) (lf 119309428007063) (lf 119309428007063)) (node (lf 15503909063) (lf 8634112156672061128762) (lf 15503909063) (lf 15503909063)) (node (lf 8781695141208057757862) (lf 1103500666699710496) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244331) (lf 855771894291628044) (lf 3244331) (lf 3244331))) (node (node (lf 123156108116120) (lf 8855473066865280729112) (lf 123156108116120) (lf 123156108116120)) (node (lf 16174948557) (lf 9150548943038434689100) (lf 16174948557) (lf 16174948557)) (node (lf 69826438291503) (lf 1103512762401538096) (lf 69826438291503) (lf 69826438291503)) (node (lf 3375461) (lf 7969714098252183502870) (lf 3375461) (lf 3375461))) (node (node (lf 3288703019) (lf 8043618180232095678508) (lf 3288703019) (lf 3288703019)) (node (lf 53332287332377) (lf 8855464099248444571744) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147495) (lf 720650709317550088) (lf 8121147495) (lf 8121147495)) (node (lf 123155772080156) (lf 1044925280483098660) (lf 123155772080156) (lf 123155772080156)))) (node (node (node (lf 83417800140907063963435012) (lf 126458065109076) (lf 1044949475108126800) (lf 83417800140907063963435012)) (node (lf 1116994424628740248) (lf 123157516910646) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 141302345441489) (lf 1103512760522489876) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211529) (lf 972878683709308936) (lf 3211529) (lf 3211529))) (node (node (lf 7969822190145161560200) (lf 7822239225953552613400) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 14564237449) (lf 119860995244116) (lf 14564237449) (lf 14564237449)) (node (lf 16175145191) (lf 1103509463061299236) (lf 16175145191) (lf 16175145191)) (node (lf 3547567) (lf 107764488110092) (lf 3547567) (lf 3547567))) (node (node (lf 15369412773) (lf 98966515908636) (lf 15369412773) (lf 15369412773)) (node (lf 1744981) (lf 8634040113371674230868) (lf 1744981) (lf 1744981)) (node (lf 62129856716849) (lf 1103489673596534846) (lf 62129856716849) (lf 62129856716849)) (node (lf 3408241) (lf 7305766419586253045782) (lf 3408241) (lf 3408241))) (node (node (lf 7449485359) (lf 7896161321232462676012) (lf 7449485359) (lf 7449485359)) (node (lf 15101272277) (lf 9372063014101892137072) (lf 15101272277) (lf 15101272277)) (node (lf 16577781975) (lf 7305577260705321746440) (lf 16577781975) (lf 16577781975)) (node (lf 126455380754476) (lf 101166210433062) (lf 126455380754476) (lf 126455380754476)))))))
set_option maxRecDepth 524288 in
private def p32676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18946978d350c8610645ea5221898e46aa90fc51d15a545c68b8818c850b1474142521d8a3a34ba90dc005005148663cf87878f0e16c253ec6290c4a18ac53e8b29053e2aba90bc6810dd548568b0802ca4270e8c231845aa423004c012520f8172015c0fd917aa41b080c0fc8d46a41713642bb52098a3a36e2903c015004d48161058d40a33f18b431785790b3613646998d4d1b0a080c02c8214a2f7467c3a886d70316001c001917aa33f1a14357919ea2bf0d2c8af5181801a01348c0866a8d3b1a740e986e38ea21b8a8ffd1ff1991480e38682d6a4030ee405551ff850e3502382c78b0e091c4e37e8712a3fb1a5c0265183850e01348c18108879701341e58354a3f701341ad83cb87961a528fccd27050e351a8fbd1cf029930de64e8c36a3eb013c01d802723e71a043464ce1850e074a529cce1009926261478ab691eb1c9c37e86928d231b8c3a8869091a7234c47a8a5300ee2622469c8d300ea01e44dc48d3926601f44694ce18eee1a6a64ecc9d190603146044c9d817a02ec6074c37993a338405c8c36a3e3163c2b9515386d60f848a946778cee1cc28f7c75908dd47ae2ee86088e8b1e7c3a247918f261e428e1c69d00991cee39d875d0f551cae3cf872a8adf47ac2b791c2a3db14042d151e9837a3652572c57f15c9470e317862703e620022b7d1eb22da47a465a91f123de08642e485bd0ade064c13181b923da331a2b7c6250c4e15bc8e18cc8a3e3189c4f951ef8c4a189c8f7829f169947be3138a84a3db189c2e285b5035618bc0dc84b1033e16f431289f3167208645a484e9168215cc26e51eb852247a6313862b156d479e2f3843f0c9147966c383451b2d478e00a8028a3c313ac87d51df8c4a189c2c485728f431e8c3d0914aa3bb32ac28e8cbca20b44146054a0d941a111450451db8c521894316862f0c4e43fc2d18572a3b317142de86250c4e15dc2b9850109c1475e0fc81fb1a0547460018028a3834704640812d19051b6e3cd86da989747446258c52a3ab45a40c784c71a65474e3c586d2a3a307ac0f08ceea39f1b1c340c78b0d01473628e8d12a3970d1468951c9809a465c05251c780c201326d7c4bf098e36ba6cdc2e91b354716240815ca387189c3128b41233215445a651c1825e04d465251bf8dba466c1094c4b83ba312a8decd13098e36928ddc79d0d1545968b28212a37343ac3af51b79b4e468c6e2519398ba468c6325177895216c48bb875e850b0a145694ae38f3a1b72367c62b0c4e1894571854b15bd19c61a283491b4919a636786d70cd219c433e8711232546d634c804c8cdf013434a86990cd219bc33e870d2327464c01451b3809a0b6434c91b18f161c328d7c6d70ea21c428d6c2b91b6946ae0b4818ca35312fc2638d5d05ea35328d3c2b905b1469615c83ad05b9468e314862523430f04230519f804a000404f519d80760844345919b8f3a1ba28ccc6270c4a2d445a485551685465e355878b0d311bbe33886eea32b04d409c8c9ea327001416c51918f361a9a8c7c02522c301348b0867c8d7f1ddc35f518d8c56189412b82aca2f345e4367518b826a027a8c4c79b0d9d461e3ce86baa30b1e6c38451838d7646063ce8696a2ff01740a6917d809a4584362517b813e009435391798f3619f2350c79d0d4145de3d18784a2eb19c436b51738f4a1dbe3cf876ea2e31b5c02686710d3945be315862504b20ab28b6c62b22d71894157516982d2062a8b3c21122cb01348b1c6e722c31e6c34a515f868636fa8aec62d0b7a16d428782750c391e061ca80908ceb19d43c0515b8bba191c876d0ed0c0d43c62ee90f0a2b3141426e51578cb615a432a46fb8bae0b1c21983988cf319e437d51558ba61014281861aa2a70e248a8c7310c1619de33b87968cf719ec3d0514f829211ba8a6c0a704cd452e2ee86488de31e7c37851498bb2452233dc67b0f1a182a8a4c2290481451e2e9865f0a2a187227ec5d30cbe13f28a2c5dd0c15450e3968388a28317a432446f78f461bda89fc46d227b1cac3cf8756a277175c1bb83f1086a021c1cd5139805e0c4a89bc519221544d604e824e8e5b1e4c39646b58cee1ad227ec4fd0c35144e2e985130c3519ce33986f9049d44ce39487358f461cd2898c5ef07b244be04e83b0a25b0dac1ba912b85860034380879b0ccd1df632285830f421e8c3be51298c0e11b43acc7910f261d62893c5d5095e18f41cc4b698cb218725b3c369070d2d965b28b6709d213bc5b74b6796e613ac5b64b6596d22d9c2768b648c471984311428d8c560a32892c3c108b1448e002800106760ea416b80a122431c3c88fc7770d594476115823ea237186c2f985f505c144662df85cb078d445e00282d7220e0d5a88ac5f30c410d6619c8358a227105431290ff220944462178336a21f102c311510d8a8618fa885c5d30c4544262e985f10c3d441e38483cb8f361c821e2c3cb0b820f12882cc2f083230ea881c5d902fe12da880c2e3078943fe23b845ca1fb10dc31f50fb8c1212a487cc78f0ec31e7c3b050f78b8e16e42a190f5885e18fa879c5cf0b8209cc0c98266a1e31824877c64721db1e34875c7a30f4143a62f083db0c152e2e8748b8b07a62ec2874c3d707ba2e02873c5e30c1543964d782931571438e14c89f4a1c342b484b84c72019437e21d836d0835) (ReplayFast.packedGroup 6 0x147493e529d8c52189463090ff199d162e2e285bd0c4a189c2c552398d761b7491c527d85a217142de86270c5649f468b4db7a54e15ca18dd29d050e04dc0eb86290c4a0c6c23083a324ea4aac6d291a3076e32646db8067017a0284355878b0d7a0424956920b1b7e0cfc6da90ff19b6045462f52ad9932080c8bd8d12a5574a7418d82872553189c3158319108d49d614382d106820cec33892751b690c6e94e8203026e075c3148625009a1a5c34c879d0f161aec36e86ab06364aa491c8da523463264230806707460edc05080bd1b6d4aa618d929d040604dc02686990f161aac34a879b0e421b9c14d81d70c52189423083a31946467c64392a924ba36948d18c98a33f18a4312845d08c6189c2b985772556133c8cf4ca38c52189423083a31b66328c1db8067014202f46e752ab841e1894313925b0ae615e41ad52a98c52075c312845d08c611841d1929d040604dc02686990f161aac34b879d0dba1a543cd8721050e10e4313862b190e05a40ec831724ba328c92f856d0af20d6464d83611551326e8db8c9a994736cc8d18ca2a4bb04dc92e51d18c4a189c93051958532074a18dd29d040604dc02686970f3a1aec36e831b24724aa434a879b0cfa0a1c8e881d3232a077c6a75195826e013434c878b0e1a1a543cd867d24360b6425e9194a5530c6c168929d040604dc02686970f3a1b7435d92391a2646f49175239850e080c09b9238a54f15dc26785a286374a741018137009a1a543cd8721050e075c31486250c4e0c6c6df857324ea11742bc8db5254b118c1ad52a3862e211a2c5c5730aee162c270431ba53a080c09b804d0d321e2c38686970f3a1b7435d81d70636346294fc6290c4a0b5c9098354a53b075c9499247253a082c09b81d70c52189402686990f161c343558d35253e4a8669991a31912118403383a3076e028405e8d38a53f0ae468cc6290c4a4a7a643c6290c4a34448d18c8708c2019c1d183b7014202f468c529f88c20e8c16b529b841604dc02686990f161c3431486251a6a340c94f8d3323464a6c644529f8c52189415c84c705ba0e8c230529d83ae4a4c6a0529b88c2019c12491c987464722949c1370c521894313845d08c64a4c90585731a664a5c2bc928f0e121c343cd878b0e421a641ad804d03fa495a949c6290c4a118409b928b252a4a4c94b91a3076e340c69c8c89253302f48bdc24922f54a5e69983411a694a560fe82071a094a4e09b804d0d321e2c386928f1a664a46314862508c20e8c09b91a31a064974644528f8c52189423083a31a6a4a3615c82d6a51718a43128461074604dc2e285bd0c4e083c2b985770b1613848d18d351a06495c64482070672497603382492391075e92e81d7009e3192944cd1b1ba617142de86270c5636ac93ec4e522df131c56f41d7a4ba36e493e916f24ba374c1a281370416013434b879d0d761b7469d851d050e075c0ec800702114a1e6c4918d1ae14a161578d84a507189431582af1a1549ae15792269b2f45b46cb5263801e00fa92ec41922de34d49348dbf0c4a18ac143864310992b666da86310c4a18b4315848b19b611a456c5195834636f28b7d26b24ba36e493180230c4a189c31585730b1e16246ac8d3b250604dc8ca8d9122de0acc12f81c6a50707e402c86250c4e15dc25c92811b56482c68d8169235645c436983190f161b7c0ec528180b20d04337527f8ada15e40ef9164a4d749746e286250c5634ec93f813724d549fe92e8db924f649f68b68d90a34f0ce48d3527b8c4a189c2bb84b90672016c101804d0d2e1a643ce878b0d761b7438686d306360b646d5920b2356346a93cc059009e315a933c04d0d2a1e6c3908356a4bb189492e9266a4ef11a442052758c4e18942b9858f1a9e18bc3159274a4bb106493186250c5e189c315925d0ae6163c69a8d4f24eb317c0f981e10fe149ce62f81f324e3078491a525da4ba080c20c81390c4a189c6da805b067a013434a86990f361e2c390870d0da615cc2bb8579097249bc6d2920b2356344a937c33d00b60d6c21d82daa4db0e8c932c0b30155498e93186250c564994935c2af1b21499e20c9266a4c7498c20c92698c4a499e31582af1b0d49961438d3aa3bf17142de86250c4e18ac8ef82b30aee097c2705263850e490a930c57724bf12e48b8525d883234d292dc6250c4e15cc9058d4d0b1e369a92cc5c70b7a0b441e686290c4a34bc6448d3b1a820eb43218baaa4af349c2c78d36a4ab328c6cb806724a70a1c0875251992a3264927c31b2479482632192088d3f1a7c02641d7850e14740eb4c9f993e106464c524d9ba610646df524b99460d1464c52499a66482c9235205a40a080c1028d852416365a902cd2f1a66482c90252479a6a0d146a05241a40a4902922cd910832361a921cd35083234ea920cd2f040a365a91fc0b90141075e14c81d6a3bb15bc8ee8cc8a47b147418f5205840648128fdc46923f548ee3408724a47314740ec81d7000e0a64084520b8c4a189c905431b84060a1c004800b021e0c6c0ec46718ce236cc1a08dbea46f1a540265235850e276a919d20d03fa34ba918ccab245f05a48b8522d868632f28b1c04d22c608526aecd5d099a3532915c287159d48a61a18d86a44f489c104820b1a15489e69182071b2d489602686950f3619f401452238c52)) (q (ReplayFast.packedGroup 6 0x1c266988d0b0636040c314862508c211742e383a308c6489c6cb8d8d0c5217142de86250c4e0b4412f84c709ca1c245ea8bd10f36152c390835a9b4f1c2c6aec79d0e2d34c618d81031a620cfc19c8ac91b7d34c609b831b020618a4312846107462b24913804d0d2e1a643ce878b0d761b7438b870d0d56097c6988ca3190e468c92e9251253534c6314862508c20e8c0818ac9026e013434c878b0e1a097c34a879b0e42117423183551b4a0c9462e4ac98c5218ac94586e1850e20fa18dc1030dc20c6c6c88d0b0272361c56492271b2e013434a86970f361e7433e87172436441a564c6250c4e15dc25c8d2f04024632370c33d067236e218dc6e102062b2491391bd026e013431486970f3a1c5c35d86950f3619f409b81030c4a18ac6ae8d31050e2b5c086810f0222000401380b3063648f46d3431b82ae0c6a698c69b0eee1d3c34b879d0e2e04dc0818d411a76190c22684651a6a34e418e82e5064634c28dec6290c4a18ac6d58db30c862b5c1438d32959304dc08186290c4a189c315858b0ae615dc2bc84b9237a346c6818203050e013456b869505be1e6c5648721087e0d6a8dec137040e463602686950f3619f4014800322e1441e91e8d2e9b4f190c6dc4da38c86113a6aec6950f3619f490d46e1820618a42e285bd0c4a189c168833b0b16489c27286e11b22342c6cb8139098e01345ea8bd10d2a1a642a5879b0f161c84386835b087e097a370c2d10b16489c19d8137009a1a643c5870d04be1a643c5870d0d2e1e7438b85bd05a21714272833b02061b8416c8d5d237a131c91e8d029abb1a643c5870d0676040c2de82d10b8a139437082d90d2e1e7438b8dd31b7e348c1d2831d0982373c1918dd705fa368a370c6290c4a0ae41698db91b7e190c5ea431b869a18b4318848b020618a43158dd319d23504234922a84bf0b4416b82db057246f46df41d7826e040c00482b9021e0a1c69a41038c4a18ac0eb831b0206015c02d82af24d5040e312862b055e097c3708103063636146a3920b24664794883425f8dc23574081862903ae189422e84610636008c318862b133a477c8c682b304be369c2398c3701fa1ecc09381050f59369e318862d1b4e0edc24751df841e040c3708d5d24b60c6c8f2927ca3af1b140a946e1a2da1b842a3831b23ca477a370c31b1b2e45b40eb831b0c521894230845d1aba485408184630746008c6858d851b12351c956926b234643fc8eb8c9d025a361c64a8d2f220e0c640338169247e1a9c356879b0eee1b14370814f020a076290ac6310c4a18b4313858b133a0edc2b9858f091d35768b6831b0206357490a8d97067e49f69029106a42b1894315920b2509357618d8d5d1b2e0cfc8b691dfa44e441a6c6cd8523460edc64a8d8d00ce04d405e9197809a465c0504d5d869a040c0eb86250c5a18bc31385c723be15cc2bb85a309ce13346ae81fb1a21477e18d916d220e0ce46c351078206075c314862508c20c6c6c291a3076e32546c68135017a48522e3c6290c4a1184313858b05be15da081c1d70c52189423083a308ba0c6c0819107253e171c6cb916d0692351c956926b03fe04b4062804d0d2a1a643cd878b0cfa1c34013800505ad171e168862903ae189422e8461063616f4316862f0c4e171c2b9857724fa12e426785a323b611cc8e083c923be351c90692811b0d4a7e88381030636075c8ec8d970692346494f870d0f161a64026812d22da49ae314862524d54ab66c484731b19476616891d8a50f013434a86990f361e2c33e870d24360b5a935cd8921fe335a934c6250c4e1c24388879b0ea21c8436b835b031a15e425c856c82070b4431481d70c4a1174230831b0b7a18ac2e38103220e26749348d970ce249f410291c1009a4a1c6c3926b1b694706312862b025a470466b825f05654a1e15c83a30d324a0e3c59202a4fb18a4312845d08c216f431585c71a6e34bc935c4730566097c1e452698c4a189c2b9858f250d441e18d92690636075c314862508c20e8c22e8463199a365c19d86270c560ae416b87090e1a1e6c3c587210d320d541928317220e01340838846a20f08146294ccd8676189431385730aee15e4367c4b9220d040e168831b03ae162c6cb83490d9e49ac68c870d0f161a64026812d0206336c4cec6290c4a43fc8b68d8882070c6c168858b1b2e0d24367926b03ae3464386878b0d3201340818107025a1c243cd86890c6218a431286270c56333494e800f007a0c5c93e899d21fe049a68cc34905a218a431284610746346415c92aea4d71894315926a9a330d2468c46cf86360b442c58d97255a4acc0eb86290c4a11841d1845d08c60c6c168858b1b2e4ab495883490b7a171427292830d9d4ace16891bc8d9f0d24367910785b6441c1ad52b186920b4434c878b0e1a4abe8de82daa55b0c6c168858b1b2e0d242de85c509ca18a40eb862508ba118c23083a305720b5c384870d0f361e2c390869906b60d5418b92a72507041c026820925054a9e2bc86250c4e18ac573855115c318ac3678ae0a53f07fc1048d048d17003c15c8325007a1a34345878b0f3a1c34391929e8637075c18d8057009e016c95352ab8492147453952a78c52189463090ff188d333616886290b8a16f431286270c56162c27292a721fe336c6748ccd0a3a45ba953cdb51b92) (ReplayFast.packedGroup 6 0x40c31486251a824a6c6c68d188d9f01a428f868b244e013434c878b0da61b3c3cf82871a1648846cb479f82061da6314862b107d1b3e6978d03020601a434585bd0b8a0b44272851f244e013434c878b0da60b4431486250c5635048ea84c715a20a7c5ea468b80d2147c56445c79b0a0b8c8f18d808a3f04dc096926b0e11082e8b681010206351c09b851f1ac2082c02686970f3a1aec36e87171a9e493c693455b89ba2f5228fc1011a8e04dc034855b0a3e496a2adc1011a8e04dc08192951a0a013434b879d0d761b7469391f90b8d147e5eb8d2680d30404316862f069a01a428f85a30a2e147e19f83390f0e36fa266c287049229c2035c50709c101a68b6834d020218b431780690b3e1b3c08186290c4a18ac03592410a3e04dc02686990f161aac266857f03ae2b5468c828725411336034924102060d34080862d0c5e167c035851f026e013434b879d0d761a543cd867d0999147e31486271b2e34bc2bf868a899b47fc2ad41d78c5218942bf864317b501ae1a681010c5a18bc034859f0206075a034d16d069a040464386cf0c5218940348137026a1c246c291a1192901a6367834d0a3e189431380691a1607ec697816924c101a61a686cf0a3e151c08081030c521894316862f0c4e18ac0fe804d0d2e1e7435d87870b46139c3cf828715a62b5c087800700d601a42668ad1092e179426492190ed11336266925f1a211e7e1a686cf0a3e07f45e947878c4a189c2b9451f8a8e040408186290c4a18b431786270c56351c6a681371a9e482c69391f91a0a4a540b48ad315ae497c026851f0ada2b4434b85a30bca1e7427384c90d761da4087879f00d601a43c346cfa2da0d34080862d0c5e32342cf81030c5218940eb8ca3026e1c246cb846108ba15fc64e83a308c61b3a651cc8d020604041a6862d0c5e167c0eb86291946365c2bf889a99473234920804d0d2e1e7435d86950f361c8433e810302020d34316862f0b3e075c65182870ab5328e31486251a8215fc5ed835b0c86118c22e8d3a993b15fc0a94c8d869a0404312862d0c5e189c2b991ed0aed321e312862d0c5e189c6db4ac9820218943138ac9241a013434a86970f361e7433e86bb0ab60a1c685918d097215da5ebc101241a013434c878b0e1a1a5c3ce86bb0d2a1e6c33e810323f2043c004800100ce0b5c013926d19192b260808ac917ae4a540fd8d0a97af2b245e9c04d0d2a1e6c37386250c4e340c8c684b90ada15e410a4ac98202349a345cd870a3a2f5a2adc1031591075e31486250c4e18ac8fc8d6115a62b5c2a58ad482a718a4312862717b62f5c2aa8bd28203040c31486250c4e083c0a9810103ae1a2c924925b133a365c44f855b113126760818a9c8d17075c16883411b6a097c33841d786760cfc19c8dbf24163692080c1530202075c09b91c122da267438441d78c4a18ac15781d70202054c107810324b6481402686990f161aac3628da90d162a76314862b0dc11a2e31486251a82363469742858c52189431582870c862b5a0ebd16d0202040c0eb9241009a1a5c3ce8717193a2a740808c8703af083c31286270ae615dc12f9257097236248d682032365040608186290c4a18ac0eb8137026a45b43848c9508c20f0441f8d8518b6361c080868a83af45b40a9810303ae481402686950d321e6c3c586e70e421aac1428ca30d8a36a608186290c4a18ac68c84610dc234c61d18d3307820edc6448d3900ce02f40504d198c52189c3158d3b1ba60a1c90f8db89947482c8cf8daa850b075c08186290c4e18ac6518c870509328e0a981030c5218ac9058d850dc234ca0ebc10303ae328c920804d0d2e1e7438b8c9d153b1a643c5870d0d2e1e7438b86bb020618a43128d1908c20e8c16b8a9d0012494a68cc1031ba634ec62e8db8994733646518d9099b318a4312846108ba0e8c2318ccc994734ec93d8db883af040c0eb9241009a1a5c3ce8717190e32766978d9718ba361a643c1030c521894315883f113e190c8ff41d7869a040c31886290c5e075c62d83331b0e0a86192886683af189431385770972040c314862b107e227c0eb82a10099320e234889298bb0ae491e42859a5e365c1428d869593043c0008028953b1a643c5870d251d1c2609b81391b21075e34c878b0e1a1a5c3ce86bb234e0b640eb8d8682a7189431582af02a50c6e100916882a70c6c0a98d890206097c362cd971b0e18a4313921d1131097e312862723e1054e18d81030c5217242de86250c4e04dc0a9825f08c2117456484630d8a19c48d183b704d6492c38491cb04922a7c2ad8a9c8e13008c31486251b92328c6e790ff0d4e3274674879b23ad1b16168867084bf097c8af8dd3068a36e212fc6250c4e15cc2c78dc5068636d20a9c13702061c245649227009a1a643c5870d0d56097c68c8c870e120c6c09b81031592489c02686990f161c34355825f1a321a543cd86c50c52189422e846308c20e8c21c802324ba326c87f847318ba468c6418c3702a5317666c8da9018a053c08a8c5c84bf18a431284610746097c6514709826e0c6c38481030c521894313862b1a62441c1438ad324122b5a883cd3b020618a43128d8d8c86227a698c1030c5218ac3708d408e13189431385730b1e345c69b820702d247422e3c169232a043218dc31b0e120cfc19c85c71b7d))) (q (q (ReplayFast.packedGroup 6 0x292356c5c90b7a09ac14386ad1052189c31586e1049206dc6484829850e18ac411479f8f3e3092370cd230a3a2ada356c0490c4e18ac60b8c0925563102355c2a123ba17242de86c504d60edc02486290c4a30646978d031912350403382490d5611841d180a50d5a1ddc36a81ad19de1b3e0b0818a8d5718a43128d3b2486190c54f42a18b9216f4362826b0c6218bc12f82a10ade32d465e8ca9190232fc12486cf0d550a8636286290c4a189c370858b0aee0a8416f84608543097c2e485bd04d618c4314862f066620a46c392451b120a8462d48298c52189c3158287104620fc4238839193e0c5c1248d128f3f06dc6b244cd8b9216f413580490c5218ac60b8c09184a441426646e184be17242de826b0c6218a431786271a5e34d46818c89049220bc41486cf86660c5c41346c58c6218b436286cf23ba1b8454e91a31582035c3cf83bd02ba0bbc2424ac18d8a1b3c8ee8a9d23461b841db8ac11b0e49146cb851d05de364466b86310c5218b4313848b1b1211a45e44ac1a34647741438ac1159236e432182ef15b12b2614391a305a2025c31486270c560d1428e8ad3083248e4672879d0d2e013402f82ef19352b068d1924d05de374c318862d15912a7637085c90b7a2a7406b81b704c602a254ec5bd0b8a13943708627153a361c6858d851b2e131c28e88b2953b16f42e284e50c560a1c54e8d131b4a36fc2638844953b0a1c2de85c509ca18c431486250c5a189c3158a9d08ba11841dc848f03762b0428e8adf1b5e344425e8d1e958316f42e284e50c52189c3158d231b66375c2608ad115be0c5c1ae8ac0953b0a1c31286270c562a7428e8ae70c864a2254ec5bd0b8a13946d98dd3083206ec54e4ac989163724314862b050e0a14567846919d12a76314862b050e0a145688d230982375a370c0490c5217142de86270c56305c6128c2f18820a1c28e8ad3220a468c272916f18551b3e36280490c4a189c367858b0aee468c54e86e118152a7616f879e8dc30124314862b220a1b84612479f81ae17242de80af036e098a367c25f0c6218b431786cf0ade32f465f8ca50b16468c355848b19860ccc18b846910d11b3e12f86c5076e1894313858b0aee468c25c86cf1a3636e46728dc502d20ce402f91708d9f097c31686312346122c31586cf248a10641438db524ee336a367c25f0c5a18c48d1848b0c521da41438d891906335a353cdb500be336a352c049181e017c619444d9a6a35041a286290c4a1a6434d878b0eee1c343a7844d0d4a34ea226c0491832035c69a8d41068a32ac69786290c4a190c20c86a7089a113c4a783d905e634e2362c049183206dc69546a79a8217142de8d3309ca1b1491146a5a346118469983a305721b1416e43b7876e080c1008d0a876f1a9c69740698eee1a92024c62b22d6012465a80690d9d096e6a78d270a3a3582034c0490f3e096c3cf8069076d29c628b85a2876f4a5402486290c4a32bc65d8ca900b229c423083c1076e3204660813b253129c60248cab02d232bc02c86250c4e0404661922d24be49fa4cec47507911e7e03480490c5218943138caf197a07f48ec8c870aee12e49408131020243fc6524717a41a48cc693406980d21b3e02491dc8d8b35042638d0280d3097c0248cbf00d2097c02486ab8c6218a43178c4506660a8465e46a7840e340a034c049196a097c0248cbf00921a9c034825ba41632ea034c6270c4a097c03485770972096c10180490ade18c4317862b195232f41998339062e20e443a82a324611a9e313862504be01a42b985790aee12e412d820300920cec66c8101009a1a5434c879b0f161c84386926f198519be8c2867c84b701246554101827e330a024d16d0092013c0808c5a8207342c6cb86290b8a16f431384e51b0a131c5e841018c5218ac08186e10092013c62d8049009e015c02d929d0202441c6a0420ba30e1c2a080c10104be49e40244101809201a602d804f18c101268b681030c5218ac12d86e104164794080820b009201a401186290c4a19bc35592291b223614230926b21fe0f041db83a3192a30dc033923f0d4e1e6c33e8025002a2b22355c99d04b51a2e08881568cdf096c10583411b0e49d410545c783c2277a080c25b041601a408081030c5217242de862b1b12321c1438d170b8e36d41a18c9b236e09241358a708b8f082c03483411b69147e8d1826b14f9096e1059247041634bc69a8343252634ea105d16d020619bc1058a9d0d89082e33780690a3e082c0809233009a1a6c3bb874f0d321e2c35581030c521894316862f1a8234bc69b8d2b04b634cc2e384611a32190c176859b1a7e15f45ed45c79a82040c1d18d311b46346212dc5c700d234bc337851f04160404919810314fa18a4312824704b64964644846100ce4722337c0690a3e082c08085c724661894313868b133a15dc90584b90cde3612345c6250c4e15dc90584b90cde34ca2e3c0690a3e082c081868b244e013434a86970d321e6c3ce878b0cfa1b9c35d87170da61b3c2e3879f1b1236146cb8d87247a0adc564c2e31b011e7e08192270c52189c315828715a61e7c8e68d228f3f01a428f8103050e043c000862b0c52189456b9169235600941238ac9016602a492a45c78d9e01a428f868b244e013434a879b0cfa1e7c2e38d889593154410a479f8d16) (ReplayFast.packedGroup 6 0x32ea223c44d00ba04c48b141538206054465a9295196632bc652805d0262330c916804d0d2a1e6c3738049181608542bc8787199206f42be8cc682a3040c31486250c5a18bc0a88d871a16351c2238141096a365c8f2815321fe49ac2cf806109ca162c6b244e59b2e342c2e285bd026a32548d184e51b0a3274263810715c1162e0248c25036233e40b081fb22e212fc8f4415382a612d60a08d0b1a8e012461284b524d6162c67c81b11ac9162e314862508c20e8c22e846300c20ce40fd81610b1604d464a91a31b0a0ae493482d68b170584030833903f6474225acd0b0e1236441a184191aca012461285b50b8a18bc0d8858b05f6360425a8cf91a8e012461286290c5e34bc0f881dd141612948f4458b9a8e012461281b103f636246a3806119f201246128d2f03ba45942c091e8888f05440818d87088e162c6b28049037a30922c5cd971a8e17142de862d0c5e166c26e8d950afa46620a9c049184a364420c8153037a35920a9cd971a8e17142de862d0c5e166c26e8d950afa054a223cd0b00923094223858b0c52189435d845c8b17351c66b805d025a342c0fd8d8906721aac34a879b0e4211346c486290c4a4a9422e444d8c4a189c2bc8572888f335c0968d910686351c02e81fb009a1a643c586d31a5e458c0fd86250c4e15e42b684b92355054608180490c52189409b9295088e054422690ff0b1630bc6a78dbf1b6a0cfc030857f009a1a543cd87210dc21a76952815c8b8f189c31586ae8ab716041ad44cd8092189c3158c1918660a1c28e8ae4889b111c0818049089a30bc6df8db90c861a746df8d4f1a2617142de86250c5a18bc2ad444d8206111c266844d0b8e34ea226c419089a1b12142c049050913366ac8419099a1b122adc59b09ba36f42be84bf17ed13366b08d590832190c0248c1d1ac2341431485c50b7a18940de91a90ab51136081844702a21ab44eb8345020605443568447252a04dc26685c718a6014c226804c93af0124314862f0c5631046a091ff1ba606c420c81f11a0225b60ee89de8d5b012460e86ad1a4d096e313862b04b647e455b41518206054434d48298b02375a3b4c0490c4e18ac6208c190d5f14741438ab68d3b06f46b644cd82061a742e384cd0d5b1abc356469d8c5e07cc2e485bd04d601243148c191a4e340c69d8c890832092436289d70362312a223c103252a04dc2c58d131a6a05a414384470d391b860768d6c8daf1aec0ae469780c20cf402644479a6a353c0248c2f0c6218a4312862f0c5607cc62f81e100a6277c0e989e30dba1e7434b804d088e36e487f8db506660cec4ee8da50652366a34ecd35050e012461786310c521894316869d08ba11841f9848f0d7717142de86250c4e0bbc183836310511a76314862b155e189455e86310c5a36e4222843d155a2ac41f984888d3734d46a7862f0c5649ca2c5c1030c5218942c5815121fe1a6c35785c7850e040c94a81370c5218bc313862b03e6171c36b81e100a6277c4f084190632346c02681690d39171e02486290c5644142e38c028d5f0a1c314862521fe18ac6ac8419107d1a6e314862521fe4a5409b8d271a760d0c20c86c50092306407686290c4a43fc69d8c5300a6013434a86970d361e6c3ce87770d121aec3a786af02b2118c240844b1a720e941778d328d5f014c088810b03620004625803a82a3040c2c592950c521894357845d08c618c431781f3024e0544370896d050e1da4318862f0c4e18ac55b83171552294e17d833492db0124315927118051b8614380490c5630746698c57022a25b40f286e119e5054609b86290c4e349c6298ccf022a014c0a889ad134a1b2418c8a5293371a6c02646af820618c4317862b03e6049c357828713361da420c927118c9266e314862b19a6315c6ac81150832266a357c62918a6333c69d8115083226922c5c1030b16340c1438d051a06345c318862f0c5607cc1998c4f064a07844ee458b8206162c35786ac93f70ce48e3482989c215b2370c1b11a891abe314862508c20e8c22e846308724a54318862f0c4e18ac0f983330dc20a1c3578d5318c207844f089df062e2772357c137067220a462b8061009a497434c8c430f161abc8c94829867204dc02a832507951e7e39083548dc318a4312846107464a5409b8d2718a634dc0298339009a4a4434c8d330f161abe15c92028d5b18c4314862f0c5607cc19986ad050e1b5c3578d531b8a078420c89de8daf18bc0f986290c56315c632841913be312c0d886c58b9216f41318a7c8d5f18a4315832513ba2afc0f084191ab11ab631781f30c5217242de86250c56349c6298d3b1a6e106419289fb157e2d84625829f0362098c54646ab86720134030805f19a5162e94a81370092305c6198c19183a018419c828702d2013434b879d0dba074c0f08c02876f01246208285a20a30ec1428c188543103424741918c5a18c424580490c5218ac8828c3b1866303c2348ace820717142de86270c56064415091dd026e04d43848d871a1634bc6cb8c95234614742728d850206131c0838ade85430edc65a813b02020a8464043b7826e04d43848c950543468c2c5419180921b1415091dd0d561e7c2e485bd04d60edc31486250c4e18ac14386ad1a2632646df816900ce092453a8a730c8615546dc819108c21b5c1d187510d5e)) (q (ReplayFast.packedGroup 6 0x14b2539c3ed06ee1bea369c2b505ad15862b086d30db1282e24e852c93f71a8c34649e3893e13824f0c5310a59277e8e7814e93bb433c1a590ca93af19442ba496d865200f22cac46b029d16462ca85910c7d20a61c280808f4705a48c486db0316076412387688f3b0a34155479b80521e4e8bc831a8f17004c01447898bb2174c13f4787856a0b623c2c53703e11e0e24990fa8ef70d8c2d1477982ba10c4094477786be168a3b9c1f9237e07523b6c5350c7d1dae32882b08ed30a04155476582721c1a326c64d05611d8e32c91088e8701640fc801303ba058c0ea87430dbd1d7632f910a8eb71c0c2364753812210d4093475183f609a6029801903d646720c7c18f22ea1a14014426184c2170c134474f831e1d2e8d782d88e871a04014437386e644b23a0c33b222d1cfe02d83548e7307f410a473186864692393c5d32235040609781008e4304bc907471f8ba6443a38bd0e3135d0ede2e983b68e2b1e4c39c46f98f261be2386c7930ec500363c5800c8e131e2c39f46a38f161a8a383c79b246d199e3cd86668dff1e6c38a46b78dfe1ada381c75d0eb51bf63ae874a8dcb1d7439846e18f061dca36ec7830ed51b5e3c187648cdb1e8c33646d38dfa1dea366c6fd0ed91b2e37e87528d931bf43a146c58dfa1c9a35dc6fd0e0d1ae63a887788d5f1d4436646ad8eee1d3a355c7770e811a9e3bb86c88cd71e7433546a58f3a1c0a34ec79d0d9516c63c485b08cdb1e142d8420d8dca0832006c66d001919ae335800c8ccf199c006402580ae009234dc06723151a6611e80e3011912d609684b48d2f17cc8aa46958c4a455a338c5d316d1144e32f85128c47174c31146578ba64452258c5d50961090e2ec82428cab189432a46538c4a194a318c6250cad186e2e9861a8737175c1cd452d8c4e14b220fc629083d10863148420883b18a420e44af8baa12ba25bc5d5096d12ce2ea84b28743175c1d0439d8bae0e721ccc5d707310e7e2eb839e8a57189c295452f8c4e14ba294c6270a5109062ec8240848b1764122423f8bb208fa30ec5d30c3918862e986208c3f174c30f428b8c560a2a144c62b0511108e314842289fb17cc27e45c78bb24472024c049185516d60248c248b17197431f451f818a053a272c0d9015100968fb8024899b033c05444b580ca044c084444d81ae02a2223c54303e10ede1fc85f50c350d661ac811502263ae21accee3022e3cd218cc1fd00ba0842151d19b0db90a162a1832c84bf11dc22c425b88ba117c1bd842083af14dc0f941a98dfa1c7a0a9c35f065905463cd86b88207014c0f580190075040603180b5013d01360248101009a302c0d28cb2809b04040248103009a0404317815102a6075c0d481a5033607c46b6825b23b6097a12dc2870c5218ac6a28d770832277c0ee8cf683af054c1438151009a040402481d704b60a140cc8c20850b012460e86290c5e18ac60981f112d9096e0249113190d075e0248c1d185e18a4312862d0c5e310414290ff0b3e13320a9c101009230640d28d2a82a304040d08049033e3082026c04d02020124081cc25034a3592026c1030d36040c0808151009a0bbc080810302a2054c0eb87170ce20a1c09b85c50b7a06a40cd84db054618bc0f9862b1ac2312c91a41d7826e1c5c6938d41199e0d1402e81a91a7e15f48b1404d82a6013419c83451b910136080810302a2066c0d281a902a6075c09b8717009a096c2e388291ae10a8e026851d254d097e2e38d7c83af18b4317859f0c56349c6a08d370afe0a0c55c41538202040c0a881370e2e1894313920b0ae615dc2bc8153050e064c0cd8a7d2552013602681d719a6014c62341d780ba014462b404d809a1a543cd868903ae334c6798c57022a00640f2803a83af312c8b241539a4e333c94b805d22c5054602486290c4a189c3158c19050e1da455b8aaf190e15cc18b835f1551040e080804902a604040248151020604040d0876883230b7c1e44103820201240a981010c4a189c0818577097215cc2bc920b04be18a409b81911a6a36d43538da504060cec02686950d321e6c3c587210e1a0d6c90982da832304dc08086250c4e15dc25c920b04be06840248c190d4a30cc615820306720ae48d94103820201240818153834230920a8c1a1185d040e080810303420eda081c10104be06840248c19050e0642080c6290c4a18b4317810302a232d465e8caf252a054c08090ff197e0ce403081d71992167c2bf8cb3199232a40248c0b0b8a16f431281b1037a329c26e8cc702c212fc5fb917105462b820ebccaf0c52189487f8cbf00c232d494a845d08c2118c1d181d713f604ec64091a3199a32ea0ebc6290c4a43fc65f80610672012460586950f361c842268cb301da1a72080c15302a2040c65a92950202330c2238cc90c86075c6598cc9195e012460585b50b8a1894316862f03620c6417d8ca70b36331c2588cb90afa12945f841d79992190c65e8caf0092302c2b786310c4a18b4317859f197e075c03086970afe0c5c34a8b750f360cb439082ff06b211946604447888e32cc0248c0b01da1b5a223ccc3245a32d40809295195e01246058cbf00c21a5c34a879b0e4232cc0768319198e160434e4319809206f4605415382a232f40818cb5252a32bc652815323ba32d42b785c90b7a111c1a083190a3e) (q (ReplayFast.packedGroup 6 0x365405888371b2e133427281290c6e187c4304d97815236540588123024e021406986370c3e0a3c410461f8bea187a6cac0d501b6048a6c8cf2102323b526c6c113022a3aca6c4c1171dc9361e21e883e9b0b0d0415c82dd1b4e0c7a6c0c47508bd35f603391969aef0d0c3834d7180a601746ef4d6d82c205da6b2c5e50c8d1e863d0878c9ac343e43044c3788620fac1bb8c369ab312542554d45864a0c8c75a4d3b9a7609fc6a2879c9aa730ec2914d4f8b0a353633a87949a8f1e3c39583889a8b08ac1554d418926125c5514d3f9d7a02f47514d3b82ba0fd43308d3a8b531b2434342539f163e3425f8f688497092c2d482529a7717d469a4d39801e0c9401e469183c200ec34881d29a6f13640ca4d358a32186a699c6bf0d1e00f2695c13500ce0422414c01f1051349e02d80269a1710ac0944d05870a0f9a681c66b0cfd340600880268e93058c0f281d2854707e410882a303a507560fc816303ba075237ec349097a0b62308c6fd0f561d24370854b0a421694322460f8396152c81e44c3845a0a22095c437025512ee2e185f10986340c680828f147e12ec148828f0526170c68185f70bea17cc2ed85b30b7a170451b8a2f12fe286c4e68a3308620a7c111840f0cc20554244839b0c7e10e4516853722820da451c87a5092e486225dc5f10bee130c2e18d031a020a4c1478291147e17d42f985db0b6616f41568a37145e25fc50d89cd087e0a7c11191e70f4a1e9c3d5872b0e8a1c543818d05097618fc29e85430a8228ec5158d2b146912ee2fa8a2f0be628dc2ed85c10c1e18441cd8a2d06d20f4490c83af097642a2682c435086e10ac5168a2b1a0a28c2680c5f10b86130c6818abd144a09f46858ab10cc23402685c29513b60a5c4cb85f714de087c2fa8aad0be62ad42ed85b30b7a170421f8d270c8a1e943d387ab0e561d1438a87031a1634cc31f860f0c220e6c555836907a248641d784bb210934ce29e85430a822ae45548ab31a5713a46954d278b7e151c2a8855515722adc29e85289a1710d421b842b15562aa45578d0586d20f441c390df064611b2680c5c30986340c512829513b60a5c4cb85f1157a17cc55a85b30b7a10c431f853d157215446804d0384f60902680c661081e17cc55a85db0b6616f414b8295132e34144ed44c38bea17c42ed806d1a06342c55e84c31a020a5c4cb8aad1572021c2a88aab1a622ac43308d269a63346c21f8d2f8e5243ac3224d279a0617c46858abd0986340455c8551052a276c14b89970bb616cc2de840f1a0b10c40aa8d050c7e123c21c8541069a349c5594d019a02342c51244c39a02342c512865f0be2342c55e8d0300da17dc2fa85db0b6616f414b8295132e276c5378aad010e14f410f8aab0c7e0da42158431155e2ac421d8d1b07a21ca487587350cda191426183ae9a5715446954d0b9a02342c6814d2b869e1df2685c291051e0a4c03685f70bea17c42ed85b30b7a273450d897f147e28bc14f8087145a342c519840f0cc210c40aa863f0912123c29e854108720d3451d8a350aa2349e274877c9a03170c13d8d01047e348e6918293052205ec4b74d23932e0a640bd89da9a3f124c2544d1b86d20f441c44d0b86d2342a688c49322ed340e2f985c31a060a4c1488d1104f6340411f817b12f1346621f91e71a2f11bc689c7030f5534461478a369a170f448f383890e5a1e9a682c40f08621222681c5f31569340613d8cf9810a090267bc17b047d33ce216863e99df10b41cc4ce98cbe1872672c54b0c8d336e1cc85cb095d33661bc839899af14c431f4771894e1c36386877099a714e42d14ccf8c3616fc2584ccd884e0de41cd4cc984560a32663c72b0ec2129c2d5838699870da4395838699830de41cf4cbf8456090a65dc429025132e63018264996b0b2c659c377073932be0bf81c899530b2c1d04ca78cc618fa652c02f01fd328e3318363091d327e1bb839a993b180c05382649937176431f4c99893a14a264ac29b05113246214841c991b1cac21f875708d9322630180a707e20f1a643c2cb224d320e01783148e8f450c3a34c818d4a1c8a632c78f0c1531861a6846c866f0f741c4838700da0aec095833702820d342384c5b8116090a62bc17f047d313e1ff848498970b8c1cc4c4781d60492622c49d0961310e1158288988310142894c3b8f221dc2292c4950a4930de045839a98670d143834c2f88521082615cc2f026a30aa617cc2f1eaa04f47dc4c2f827604dc09f8f56985704e409b8f82984b46ec3854c218572307616c8c198cde00a260bc3ad0e6244840524c13802a303e02c8028981710c40954c098b1e15c2601c37b08392fde2a1833497e3127c2b9448d881a121e2468637090d2f5e0988024813f04ec124809e97a70dec2128451083900fe02a801b065200fa505c53314152f462c7821a97932f2419e834721692f26863833b216d135626984d50ba12da60b48201050e076436f91d316d12dd625085d096d3092418d4b61886a18fa573c45509092b9638982d695c3080c8c14adf82c248448bc818a95b308a411f4ad788ee057256ac5fb0cba11543184ad3801e0ca4568c027159f47cc01e4ac98a62165e2b3852a8b27165c2c9863e9583013c0078026957f10cc31f4a9f855e0ac454ec22d05192a3629e81f494fb15d42b98a75893e) (ReplayFast.packedGroup 6 0x2b4a670c20319c11ce602e873898bb0d0462e4f9d885a3e728fcc33923f10a1621b82849f4f10bc7d351058bea4412478c5fb11e135c602c8d70a45b13a468f4c038856300a915c04f24c51c7e330871e993314cc64c416d8cb205b230fc6610c3d457e042915e9dcb18ac7725229836e06f42ce5227898e19a2911c5cf0519488628b830e989f18f431a8c4ea43f0d3c23650e9a2aa19dc874521d87fe123a90dc22d04c5455603c8dd2a2030b8c8809155099948561f6839881070e1404152139876182a907c5cd09c1307624e8533096119a660e8668a41b194422e520b88ae300a904c28f11d53e8e55582931341362614989a29ab30b046ac47c987a60da41d9447f88fe36247d147bb885a0e6a3dcc7c90f720f4c3dd52058bd617842f38bf8a3eb003c8fa43bf877e1182901c161040e062a8ffc0d1011d43b62ee90ed0c8947e615b832306390ace14682b2a3ef008425282c4a37b10c433191bca3e71a743684c818652006c02a833b056a3204369870b23621a9439282c307be0d52640c329003601541ea83d9058632041aa4b8d87aa0f641ed8b8c9f23177c2498f910c1147c68bd86089f27131c7c951ed8cc218fa8f4c5b90b660f328f2c53f0baa478e217858b8c4a162a8efc36b070d19ee33d8644a3bb1b440c551db8da2063276dc41508b111fe08c81131db511ee23f847b0c7d476609e83ad0141475e0d584b089c704ec27151d582d219aa8e8c435193d473600b8117010127ee00b805113f5472e3ca860ca393172c2df83cca38f178430551c184021d228d5c201235546fe3d091ea8dd31a7437451bd8a7a18fa8dbc2ab1d0d05b62f8861a82d705b40b5866ca2f719b43c64f9f893612c2770c5cb0b7e0f222c9c5d921f9138e103917a89bf138c2df84de8b2316442c981c693f704644fd4ed79dae3e7c08b8ee09daf04640898ed6a35f177432251ada3de18328d4c2b9063935f609a8d7c81eb024c07a51a78e0611ba4fdc03d13f6020260ec00b00063072338c5f10ce1469624984a6a34710a464d4099813602648c051a1984a00f28cfc5410c7d467690b82129a6b17c469a519b8d4a0b0a5f8c4e117e2138a69ac6591a69466628c86209c1739fc05d8e0aa1bb02d47054f1ba1ba02e405f8f1aa1bb3cbc05b8f5a9f8702e47e15025a182409480b84bd204d430686e90c1097e430a86ec4c1098e43728cbc6490eb71d6c3d547558eaa44c28cac53b157d464e21b8158a31b17c428c8670a317126c27047558e6a1d528c1c0751bbd45e61b4910d226644c2886c0791a3519a6334818c9f7305847c9c2090319312e048808d086a0e62360c5470a3a3ee442388450d23127c2974001850e078436081090002001c34846c18d821afc371868f19c2000c01d4a4f8832043a348c1f90d21029609a8067014926d606780aa8b430b3c1ca83128b3b167431a85a0930b176488648f188aa19741f5848506ee312c1e148cf91e2261446780791369261603a807d125d23c6478898500ee293a7c8c78f0ec2129a765c3db013a3b2c7c983251f2145de315863ea2e717e4329516f8bbe181a8b5c2e106211bee20286faa2d316b411b5163892a129a8afc26f2291184621e86110b56169c29091730c89184621e86112285455e2ee8606895716ac1c184aa89f3126c27c51558c060f0a3b8c4950ee214828a1c43d083544d62a484970a4144b62a181f2a24f09dc01780faa23b3fbc7ff851d2011446e2a0818103e9445e0bd8244a22b0aec1ce504fa06a3c1c0f0904e9f7315442aa88491f72211a889c5bf0be617c485a44f989f212ba34ac5f90d29443e410807d0fd13e2614888009d9310ac20f4ec59f123b241918ec49f130c941938f88a21317cc30e48ab9156224c21f889e915710ec22288aaa20f02747bc4fb385223eca882c5c10be2117c21150ff85221fba30fc3f50c3d3cb62178f2c9f4f14d47d350e38b62437e3728386a19f14e431f50cb862e437a863c437066542d6296852f0a6215d2819c02f0a0e0fec16f83109fe705fc2584fe1884a3c527dcc5310a553ece14987cc9e5b14ec7964fa786ba0cca7d2c28f103d3e761ff83989f1b05f40f74f8b8c7a07ca7abc5ff03213d5621683eb193d3cd614f90f09e63178c2ef882c9df307940ee8ef89dcf3b9c0f08fe09e5b0d841994f21892a12a278fc1cb1b693c56229841e9b6b36d478a8115022e3cb278acdb51d5a044c76e4ee58c4a3b4e159804c9b8b041401c8dc51da607747684edf8b9a090a76ac31708353b3e1b583889b7f109c6df48119d9e20443d8807d0f71204603b807510213b3e3d687cf00f21f626efcf151d46045478b4dd78bde44d26e9c36907aa0e226e7c5ef013a0f5403b83b122660e226e4c1cb062e40e47b782491fe51d4e3a981229b8b3b3c7d281e11f4d36fe1bc84209b7b18f40934db984fa187a6dbc53d03e536d67688f9b02323c7a6d9c825053e218a6d7c00f18430d046104679849e19e43044dab85221f326c8c17b03e936366c88d8d1e62045c76f46738ce61e9a6c8cd911f391e6612786798cf21e626d2c455091136566ca8da3906e0a4c3ea4d9b86f610826cbc00f004e47cc9314d95906e02a40588d951b36365c1558da3227636946d4c43102aa049a6d2c85707ba21426d1cfb320660a1c82e4d9b81b2034c0914d978152))))) (q (q (q (ReplayFast.packedGroup 6 0x4c0615d93008e771cec1d8538787da0f1a933c05f24cd1dfe3bf84a8a70b07f40309166a2971e34875914aa7070fb464f53818a76054a9bfc2df0615356616092b31ab14df647a8354a3970a54664880c8eff1b5c8e5470d8e1a1dfc3b0876f1e42078c9b04c658bc631929bdc5bb051943e630390f91e414de61f083d312794dc63b0872b1e424dc41c45377813a28222d8c5ef043e16c29bac7a50e56374a99ac4051a692f9e5f3933517dd345e1f78c9e8c93345c324537387a24aba6dcc3fd1b714dc6036816f0485144e2fa83f90a254dbe0b7823ea6db0fe4310470d892a16140ef81e90e1a4d829b5c27923314da613e8620a6bb4d7451d4ba9887a10fc5d4536785360a2a9b2c5e70bd2287a9b1c43d087e24ea3d4c7a926c31254291535f885610829aec29513e9463613c918ca6b70b1c981535987164a5c8b152c5a58a28d29abc27d0ce10e36036838ca6ab14641db53538b4606b418753518bd60da4871534fa67a28ca877d0ef0c154d36664934ba67a20323aac75508d94af63ab87a525794d260bf84b298870a6c621534784f218729a2d13f23bd4d0e17f81c4a57b179c21f92bca68310fc93d533f88720a6c920513186da10ec898533d852a1fca99dc2750c414ce60cc84e0a66f0c5c89a4c4781e2311a99ac54917d14cce2a585e90c894ca62ff9328a6630b7c189400d82c6003436f81d2a65f126c259532d85be4ab227ac53909e94cae29c84b6a6530b7c270532788ae300a6a9cd530c114b4e9698a3ca2f7177c24b917b25254ae695c8a2c9523178c2ef8a90a64b17a43235323971e0f8c49c50dba1ae3f5423490daa64310fc8bc531f8bba178c2ef8aa4a63b021c094531b810e4c4298cc4970a92148a98bc57309b54c560458128882f105c8f848efa616021c045931091db23b447783db14b523b61f183d711d9434621e8555062e4342989c8e507b22822988c15d0ea53f267e490a308d63f327e4c46708ca3f22987cfcb214211a4853530d8bc6178453d494382ba049a48fc943062e247a985c43502514c262a591aea42b0ddc21a92148c230c5c30853078332187232bc27d0cad35962aa8c951ac94c161bb9214a60710d4043840707414c061b38398a5ff0ddc1f78398a5fb15442768582a52314fc94850ed887e0f5c87652fb8a0a187297cc3fd25ef141432b52f582820492979c22d05520a22978c4110cad4bbe21f914e8ca7196432952ed8a7a45da5d2c43d17494bae14a89f0a5d311145d652e78576437a972d0f90c0d4b8e2ff85d0a43709cc90d52e1880e0e6a96fc29713514b762e9862b045a17dc2e852bf85620a2286fcd6122c51d9e86f8766939b273414b92be939b27344bf46b98d721c4296dc07907114af632292bd08d94b6631590fc98cb087c90c8c64a5af0b0466352d5830a138290dc1932435452e64a914aa5a70a544fb52d1947e0a544fc48fb80ee23ea967c5b30b6e136a966c21d05194ace9598766a59710fc32251e18926177c8f045ed843e17b433652c98b9a0a328ebd1d70c394b1e3008266a58b0a544f752c38cbe17dc28a92c184ea1872329c5f10ca54afe14a896ea57b0d342a38598a563177c95852bb87a60f745d652b9852a279a90dc60124354ade14b89cd8532273295ac21925554ace372838c9e77178458e4f299e523cec08a8ec289eb126c27a84b0895712ac1c352b189d618225f0c2a90bfa18c25dbcbe107a22eda957c2c116cd4ab62ff84daa55705f40f84a39931228e2954c02f0119493692689a8974b10fc5d252418cb24902953c36b254b0f7419b860ca54328b41478aaaa53f0a3c558529d843e08da8f6c5d323d94a6e03c9152866f10dc3c787970e561c0c19b52998cba45ca8f8c4970bbe47c294bc6e50ecd484e2ef921322694a269448a3ca52b13b493d925ba4b61e9a949c4ed22dd4a4616484f8895f0aec257515b8aa213b48ad528f8b5e0e22945c09707894a2614b89b0a50b13bc2c25281a4e628ea93fc78f0c1149f63c7860ca4e349c451f44f789ee126c93b527b8bca15443225279887645e291bd237147149de2f984daa4eb06dc0fb4b49969215445a05273852e26ba938c29713652f9e2a5855517cd236603e807911b129a62a5855514d12ebe2228baea4df331c3c7526d80fa01e4465526b852e264282fc44520bd49a60309266a2a345441c6526387ba0e32930c0b101f91d663ac860ca4bf152c27790eca4bb10fc2374f4d86ba102c2424f4989f612c27a3c54b22b51ea637087a90c8d190e7a38f4d0c863d2292dc79123d549662a88d64a4af28cc92ac297134d494e28584b0919b01e403e88cca4a305f425b470d8e1a12a2927c5dd21f548e63c786069f2348e47c8524d8292244a925c29312fd49265169247852e2682922c50709bd490e01780f6a48317c4318492b87ae24aa91fc5170eed48f66738dd108d2371a919d23308ca11ac6715239852e0a3c4cb5237852e26b291ac5dd0bc6288a530c3dd07a22982919ccdf08d2372a7c8c97f05262892000c1fd00012b8609b8ae08107007c0414ef989d63e42773cef91dcd147e02b851e9a63179c6984c17827a305a918c5cd05111f262f087c8a39b01948e646118a961842527c139149d35b60098d6c92db01544b64dcf86d2373a6d2c65d1b491dee331877a8eef14ec3bb4ad380aa) (ReplayFast.packedGroup 6 0xf2405389c094bb01b431d85d30bae1764094910f110927062dd89c0938b18ec2ea85d70c720ccc16749c1851a36523dcc5d3163601b4a3383e1079e17543dc9469005e270407f80f704e602c24e0c5d528ce0f84a3483dd0bb2271427792bb14ba055403e89c0938b2ec452f815500fa2712a34c93f09de25123dcd46707c20f742e985d70f72139c2ea85d7005e221c9cd8f2d059d519e2eb8afca8cb0f8449f546380f22592a30c63b0b72253e21084589297252c4a789569aa7125c2a484ed1aa55006107940096c3175c5b0545f998e48e2a2ec49f05be15ac28392aca8b715ac26d545982fa1504258545788660b341cc52c18bee4b02a2ac3ff059d514e02c81f902c6004c0ee82110dd205da8f3c603014e0f228d7c43d235d44a62f0843b22511cee1b485e723ce10fc1e8873a99130ddc6444ed586da3b52a28c54b0a45336624f8cd8a89f474c3758210896f14fc25b439f886a0e7aa26c26d15b11df627485510bca1df2a25c3612221512631d8124a88f505c4b44bbd977a25841ea8b9aa7c317049f0474f8982081c3a754458692489a869c1e5064e1fd285cc04f005130762858c1ca03f10cc1d0501d8b5e0eca809c6610802186a799cf2b203a42e426390d29e573cac80984bd203d3cae26084bf21753c8e7918eb69e3b3c7475549e38ae6278c2ba4f279d7a3c9c08a8f389e473ccc08a8f229e3b3c7408a8f2a8e970d240b082b50e9535366a68586904322bc40281731041510e3f087fd03ca36d2705ce0b018a02e47bb5441801e00eaa1fc067014150f6033810a9d031064740543b9d32106474a5439825e02e40125217a42e0842a1bc3a907cd50d615c834105b150ce0b181dd054550c60fc81dd22cd4c3e35d8692a33317dc13a91988b2b017c2ca4fc99f924c3a278c4bf1f721b6436684f0a85f24340a489a2a3b70d2c19f846c9e93126c7a451d5a3aa476a229c42508a61072a16c0d3015950ae3959154a853029c07e5427811209123c1c5df0f05509602c919d005119de5b38677238d508e19c835687eb19841fa536d8bea4db2a10c27902fe08fc2e185cd0c3a18d4258539b86c64e6aa0fc089080e0e72a0ec08b2291506e2ef85550c89280650088e307ba237a9ddca0314220f7c4724a0187c60f8450049ff93fe4eea79ac55109da3cd2a0cc20f038d4e1619e813f2709505e92c91b9245950562069362a827018419e9166a803125436b94010951468e31491a2a72b19849ca50c986860cf41a590c8a8231d8439584ad046a0e2a8a6c10b229a009aa07c3470da54a361a0928c95a30c9c568540d88ce04cc28f4c45826a0282299c5330a223112a05c5670b35502611a922ca80f060c0e15405893e4ff2339c5e70ce6479a0c4c18909953f0e7bc8fc31d014b8621a808725c133362038ccc9a9b35343045403843a19b2681cd030051351e6a38606a80305bc0f853ff8ace3262918d23127fb14dc29453fb859613e29fcc26f04813d362178f4c9df702d49fc43f58bea0fd25e4c439179133662988efa82a710cc0a948f1884e33623d1c42d11e10cc610087a2865f0cc431e832e8e97131c3a58f92a7f304bc71e43f587ea186a3bac5630eea46c416c53f787ee36929fac02f24c14f3e2bb85989fe7126c7f9531b805e029c1fd80fa8f431e848ab5313887a4502929ca9f051548166ca80fca2db17342df8264a29b461c33f50dd886a4c6c094502d86d24e62814d16d00993f8e116914c9fbb48149e74e37a62628426fdcf1b1c6e43746fd4fdb8c56329a77dc5650a513bd629c92529dcf3b9c8148ef103d63f6a774cee9205a3bec0f28fe29dd33ba40ee81eb1de93ba677481e11fb94fce12d841e92db006c4b64e3d80c6028270bce3d1c2e02fc7af4e3d816a02dc71e4bc986862f229f8c0ab04cd3b862e68ee119f202a26bec3ad1af91e662ee879922892af61488abca7df2af40e58b4ca7db12c42e6823ea1df1774877467b8bba19ea9f5cabb053e2a229f4cabd051e28fa9f3c08b04894efe9e193be994f10c4653514d8c0645329f2c0a704c14f8e0428244a7c3173c131536382aa121a4a5d3631296111449e494f929e4f7e21d8948a7bb2aac14f8a78a7b710c48f64a978bba2a5a9ecc12701ca04a29ebc43717ed4f5631b8124a7a73a7c8fa8f12a7a3057409153cf8bbe2efa9e6ca1b053e28929e5c17d03e9496e92d91ae893b12749e4c5370a594efe9df8b0aa7874f0c1e993c307c2243264acc9519c94f1e14a8a3aa78b0f6c49a53c395fa0f6c48553c1974225941ea8bc0a77f2c6c1ea891a93ff27fc1e983e111c127fe4ff83db11bd4ef631a8488a777280c50483d511c94ee605483c8a76f2a1448b809d162d4ece163835d27654ed631a832ca76710c419753b18b820e629d7c4950a4144be222912ea75b4c7c30353ab813a3dda9d4c2df07e60c429d3c3f326fd4e962f190dea7470dac1b48b0ea743152c6a79156a25f0db4897539f85763be2651c40d19454e762188420980702440944ae78cba2b9a228c45118054e6e2068314a733179c39d8644952f179c2f48a968e47357439153978be6198428293958816186a9c9c40b1a691c3627485490e194e464a883db17594e3e1eb83e3127d4e361eb8b7aa717022c21a938282a714ec1638152976b0f4c5da5381886e4e029c4c4452295)) (q (ReplayFast.packedGroup 6 0x387c7158e0306820ae4124874e85bb139c3d98823272e0edc34b8841107a45e441d4001815212e43fb87ef000239c473a8e231c12080c09b828706820ae48da87b3104646c404e82dc800312e43fb87ef01524e5c34b815d0122048c4088df11be637d46ec8dfd026a045400047ef9c4239ac7338e6306820ae409b81fd23651dde27388610ce209e4406425789ce1fbc12b8671117a399473e87770a3a3a123bbc2571cfa389427386710ca215a43bb8e811139095e12b8860841738847038e6f0e62082c52747f78fee37946b88061238a37b23fbc05300aa014473b91c51c691e766f1805500a239b43fb8e3284af139c2fc825709c217343ce4821900622ec0e588488f3b09d43ce425784ae06640cf82ab03de4d323fbc0f123891dde3bb841e8fdf17e424f945a8eef10946df842903cf0d94167830e8093139c74a8e691c52079c02488af1cf61fdc31e8a75106222f428e87771d361944a1d889d1b7e10a43f788848fef222441085f90fee19444184821911220ac2108e291cd211842ff882110960abc1438e8690430a342e6822b09c206640cf8e4903de2082415c5c10b96173c3fb84e110561944446482b9c5239a474382891055223612b82b291134b9471448319c5239a4743828b10570a1c42547f79cd23a5474d84db0a3a127c45e47ef90e6519c9cd47779cd23a5428e8e9b1d32518c53e40499c5239a474a804909ce17cc3bb86710c3a18d431b86610cbe29d453e825b1d3650ec20f92068eef17cc73484e704fa09e413a87ef033e06643bb8e7303de39240ee87ae8fdf12e47148e691cae13840b491ab0b9a1b4457187ef1c92060c0ed828d19c246da3f7ce6902d238a46f481e52382338414091b68eef09d413e80a91c2209e473484e7033e066473981ef1c9207743f787fd013a12943fb8e9307ea20c40ae8e3a83cf139c42d81e7239a1ddc415827d04f209d40548e110f6a20c471d946302b920c605a80bb1bfe1e0474b482ba39a139c418827d04ea1f0405481951056384472b8249013a12fc743931b111120c68e684e709d209f413a80a90f8e06544188e111cae092404e84bf1d0e223498dce9b0c9a0eda3bbcde91d2a3a4c193931b0eee129472482790356060c7c58bf68eef139c188841107f209d43e080a911121ddc415531b90d613a4438827d04ea144c05487b7104e21943bbc09d1c21079e6f48e691d2a139c45784e911824c6ca318e99159222f40f38e93061e0c9c1af887283cf519c3bb81e71009519e43982cf062e36fc44e546386c63cb41899455061d3a6646288af009222a474c825b08ba10a46df8873059e22149cdc2c11d253a667148e99287610fc44e888f06f6108a98dce29009218dc32d866304b64b9620f943b113947367148e691d2a01242738671239a187431a86370cc2197c53e825b083e3a6c295943b240f147444c51cda22617dc2bb819523433a6c25f8e569b8705b42b984fd0aed357e5058e691d2a3a6c28e88bd09ee22ca66ec519258132de0bd93e2994b4b948b14c85858e0cd2622c3fb19492e6e160916295cf25541a78928948f291c52b4a6b8ba6175c2ec8a6b28c62e8247fc185037d23a61f98ae6919323a447f807d119129c6319863914e1291e1608a469727016c02c8d50938b461439e406980d2297a43ec02b0f7319bc94647778a2e08643bb46ed846a1e0a36ac20903f6357a127c66f005503e61e7923301f2337207fd1850e0103e6233846b1b8501a6017806901fd028e17182ed1b4101a61e7806d0b6616e44e2887d00d227041e4408380aa4a3419291a080d32e6c4e2802f01661ee41e08069070a020c008802b0cfa46440518ca100c6311466240a3802200ac33e919105ce325c0318c45196d020e61e82e7184d01a603480110bae1764516802f00da0f3c4e28b9b078203ec2eb82df10fa02cc034802b0d061aac1f48a910f7218243c686f70cfe1a8433e9191049e018c05180f90105093e65081b3046a321207cc13b1c79020e10f824f00c60a5c0404069805e01b41e789c517360f0407d887d01f202cc3dc8c3d180e0b9c17681a7036606e40318c27186230546088c1b0daa01a4414829701051b56030816103f617542eb85d90daa1bb40c5824918461dac61f857f172629540b98212973727141e7802f01661ee42d985b907860f1c06c8b9b1af2307c6ba82ed002200ac6b7868308ca1aac1f34b9b870a35e41738d66938b175c57e89c50ba62c441ee8b1a94bb016c90349c5879e05543dc863b0c66175c4e28a5d090a2e6c1768da118ce33141c281170fb129760aa802f00da18e42ec8477062a0c3428382e1078203ec0d981f5139927161e7815514ba27145cdc5b30bae17642dc83c310261f6c03e8876938b11dc4e24a5d85c6271207cca5d005e145c1b189c5273503de07b81bd01f129763dc80b300da18ec0178517187a0044015867f0d4204a452e8cc518ce045c8e683dd0fbd03fe1e7806d01fe03dc13989c08f731ee452f4b8997120f8c49849bd87ba0f844a9498d937a01e44c64a5f80da18ec2eb85d90252204243fcb95174213a45cd487d84e64c6a3dcc7b900da18ec2ea85d70bb2297452f82df025221fc275887d103201f43f0487f80da18ec09485d70bb221fc3f1807d1035443e27684ef17212e665c984eb1731297e1e785b30b72) (ReplayFast.packedGroup 6 0x15dc9e7859d262214f40ae81ad1022073a0e8c09909ce082c12b8091080a310421a85c1222607441cc42578ef2048a105c1b7036207bc0d280990a2615e42738157011a073c408840518821704889839d03a3370c17d9228839f023405481cf0fa21f843e787cd0f5a1f6c0b9809d1e31073e6da8f1d1e4613048d584f30d9a1b62087c08d0152209c43287d70f6e203c04e91828133139c04c85f102da19c407981b7036209e49ca8405060a0bfc0f7815d01220cbc0918811039e043c42741cf82463cf47a784a528863ae2087cd45065e043a052c5c103a2441204cc4e7013217042fa81cf014a117c0e8c4250841073e04c85f5016217cc0ca91130ada170c15982890b82139c21181d104ae06dc0d8861304fa09e40f781cf1e9a0b6c799820b078a0c5c44a84e911350f1645684e911750b6e0ca8897108a20b443688b31b921ffa0e7c5c10846444c2f9856d039e057437d80910246204442d82db116213a446142db90be048c27485511e521f8212bc5c10846444c2f984e70c46442c0e786350c6e294c19941d18b82108c2f981950b86444c27386150e3e139c0e781d10c7a150c10d81c1030609040748943080a023a0e8c137086610dc0e881ad03e6060c12080e9011d074612b81c0839f15b40e740999dca139c04c81d10c3a18d431b866114fa14ac12d8137083e073c27381d10c3a198431b8635013204dc53e852b17e24c5c0d0819b0b9a07cc11f82b105163b9412d841f005e10144a180911022190c426889f10ea201c6e287ea83a3026427381b7036203cc13c81a503de2fc44f19395080a0c1417f815d0122048c408885b065e139c799820b1a8a043e79f8f451d76434c7a8409989ce0ac42e98ee50c42186c13c81a5013218d431b866117e2278c12d828b0a56107c1e2822f094217441be8c85039d0126000804910c24b0c2fb84e7258209d431a862d0c6e19843108a7d04b614ac20f810f026e073e0e781d1041721ac274887083a3074446188a71176434444d41d189d222c445088ad0c2222520e7c8b5114622cc45c88970c2221b209bc3050665043e0c98bf08093139c430865925810006000885b0092216427488612586217a024c001009204dc08781d1006900de158828a806b06547278e1f006a15dc85a85cd056639541448287106d00d60ca8e590682378470f8e4f09ce00dc73084bd116e22cc295852f0c6a14dc29a85cd0c361ffc43682b3039e00e401a8ae11ca9043e0ca8641021e082c7278e59006e39841a082b9097a08143ba420b8c82139c26088b7105a19640b6820b074602c420887c3013a381c7098e1d04020d0415c851d0ac61ae437e420b8982139c1db888a821f043c0e8c4c110b5073e70f806500ce37dc70280d50151043e0ca8e1f021e381405481cf00ca37dc0698e52839f06540878e0501620e8c6ca82811c3e39640e786511cbe106409c81d0839f065408780991c09043e0ca8e5905720d046f08e1f1c9e19040338135039e397c3288e5504060a1c10583a30752397416d8459082a043c36186bf0352266c18f805300aa146c7288c091cb50b6e23984751cb638c402a811515c1082e7278e1f1caa0a1c101813500ce39641a08de1251a1c2c38791b1230e447c8da81090142014408880b302ae38c20e8ce5905720d0470f810f25061af20e7ce1f026a396415c8341075a106422792830e9904de0ca80330be217ec45b80b1111e130425e8e051cc20eb43278e5e806716fc2e1819505660a2400390b5105e22cc45f884709820a7c72a40079b2a065428d8577000e00cc01b84c1021b20b445c829f108900de727851d1cc100ce733851d1d21001e0ca8e891c2639647958249105900060038001153d00c608a814e800f000425c804909ce218409b8099039e00dc61580331c06376c7038e191c26106410183470572074470a800718ba0c7c18e8e1d0a360c9c6e182f71c1d001e1018419050e1c7438d81a90dc61afc34f8a4f021a00c40038ce083a301548d940a588ba0fd4230403389ce04dc3608099039e04ec25c80331d3a37bc7178e6f06820a1c10180a50e1646c45719187236a1d2469580511c9a044408b8e3f0d323802052d4351d3900ce09d85f309720d1c1d680331c5639ac143820305b639ac6f583470e1646c457191b50e92014c72581ab1ce900ce25c87310e16461c05280331bba0a1c0338a4e814b1cc438786ad223e0eb41a3813b1c42019c20c80a504160a7c227403389721cc48d883470276080c01991b500a601547118e2d033e137c2c789e2839f12e46f38e891c4e399c01b8e0d00663a3204cc28b1b2900de9cb804d09ce096c22f8637076d00ce09a806705720d041d68419182e1cc46c2870b0e1e461c6ae911f149e042c18e80a1039e0744019803701311b062f9804d09ce187431a86370cc2197c53a8a7d04b60a2c93b84df083e36542e583cd05ba065c0f986c11cce3a44738857d10411b06732886310a622ac74e8e2f1d420a1c36042dd8392095e0fa821a826f17cc2738275026d000602482570eee00044304137832613842e6826280034904273867102da1964145827504fa02a421c8231097200040cf81ab05ba1d3c7108e6b1cce1e747278e45026e0d040b0820722e11d3e3a78de71d12389c7068e551c8e0ae4033820102d200648ea474f850e))) (q (q (ReplayFast.packedGroup 6 0x210c308c4ef109117c600088c309de22c22b1c0010fc613ac3f044fd8002200c27787fc84cb055c6df842b180600040ae8fe124a63b2423c847508ee10ac21085cb0b7210e46cd8dbf0c5218fc2b1826509fa218c2f885470a5e184429f93c310b2217492f885e8c2302ac2c788530f6a3b2c427458fa1fe208a27ec265085610842dc86291d92139c000815d08f218fc7f0847508ee173c21c8d9b1b7e3cb429c82cf0b1e13f430881ad062913f600084e7047e13f4308c59d0a8e17c69e1867a8b1f02ac41a87cb10ea3b2c4484265885605747f09253055e10842e785c11b3602ac132456388561084764815d08f211d423b8dbf21ee446c167856284cb09b413245638b9e139c0bd8cf703de13f60db831489a736fc047827b8856049a000c00110c1043e10c818281eb0b2419740938c524fca000c4e70002043c17083b701ea024c31a936d04f627340f983fd835607d213dc4e70002043c170827926d9024e2fa8093041718dc4a1409387fa44ec30d86210c6e09ec0498128838b18d40fa410f8be6139c0e2810f0c6e4d1a087c00101ea0b7c08781c504161044055815d080a139c093808f04f219c422f841f2292134c27e87ad0fb6441c3e844fd855e13dc6c644d391560b766c4883c841717cc9b541c5821e17cc07a84e705ba36fc34b8405188218d431b86590c42071453a8c8521ba134c046839b1952172c8ac819f055e07cc10581831dce09d427bcdb3106d134e16e84e7080a195a16ec5f309ce0b74211c41126d1024e04980e3024d0b7608780f502ba02440918f90821f0b7420a8cc900020b7c07a84e70846134c0e282eb080a1044172837d02ba024419792dd0246204408784f7006a48dc18b8eb91ea60ca47a744f782ba024409189cc8847000416f80f505ba105422c865324a50b762f984e705ba4d3454e828b051a0ac42e6867122b2067c0cc81ee85bb472c10187f3006a0a2c14685730ca2173c21188548407103c3f941c58be605b430d84fd0c6a29f207ac00109ce21841fa939705c1029610c859a806b14dc53a4033858e2fda003c54321f90006019800110c208a413684e70bee12c41018265229203549b680aa800300cc66488370066001c000802310c2216c66482ab032a139c13c8671038a071c6d9817b01ea086c32f861d0bea444c05284610aee3ccc01a90e10832113c3fc400780663324000802309ce12e443082790be6001c338861d032618d432f8a7505ba05ec42e8837056236cc27b851383961fca27bcef1001e013c81c8c21206d13d60bd8cf7033e07ba26dc5c30b9a136a207c2191b6d00ce000803310c1102653e852a84b70234054827f02ae37ea12bcfc101723dd207acfb709823eaa01bcfa5109100ce273802300664d5c13e825710c600dc41b82af1b2a209407a829f0bea0294230885320be215207ac6210c3a103c204863727b2056c07a4037806e080c2614257882212c2019c2570ea6139c0ae83f50cc202ac960825b09ea494c27b86230c3617cc88980a5032a15dc230803310a62154431885b088a430227bc15d0862100460144f582da11d4920425b88620ac42f890131805095e0ab84e704ae204412d80a901560fbc258425b880a008c3da80c31c2d095e04682570f6a096c3ea44b18bee4cea12dcf27017a03146ef8f2f04ea02a212bc08d0faa0e7412b82970f61095e12b83f90156204c78d8ddf04ea0274404425787f2101420580ab10a6214442b8f1b1bbe0eb48bc82751049080e3388137953a0aba019c5f30bea444c30a85770066405c7fa900d204e3ebc14384bd108900ce2bb80331172225c222888a806700d4795834300663bbc80c8fb11eda4044811804f040602f46be4033897a14747d684191131001e33885f319d22fc2000c033000e000427388610bee4b048ae8275258618d431b86610cb2188412d8a9d1f1a139ca1082af083e0f1450587f10416104409b82c904ad113e41f81cb11310f16148883685b7072c41f83171071082e4008803100e1fec3fc86110fe900d601a84bf097a3fc201ad04309823fda019c0070002139c43092c1258618d49e5821a800f00042738035000e126ca2c821b006613d40cb820a8067086c34a82db10c1001e01a8001032a113c27b80070a2606ac42d83c5006612c40f287f2896339242608e42806739a42608e4e800f12c41558001006a113c50585770066001c6af44b1800213dc01a821b0a72139c25888610512197c2e185cd23ad12c600084e709ee00d410d85390562144c0d592c90961144e0008035089e06542738671116e394c2608e7a89ef13cc000444f889e13ce2a093ca889f06b40db84e7043614e425885bf19d221821ceced71e4500d601a839d05550f166f484c11bc10e760008cc9101a0ace7c6933c8417462c0e785f9056500d61058000806700045058577032a4684019803485b7282c27b85730a72197c16d40078002282c0038033116600d6260803485b7126c2f984e1260e3e7a12bc335086610dc04888111bf237cc1438dfc84170a2c41b8f8d01330a443f94049834a1382000c001009202620e8cdb70305026604c8860839f170c9074099805e026432f84e7039e09e48c6861d2216170c2f99113060a15dc2ce81ad047d073e04c85130cbe15e427381d10ce21874885871f0be6444c2028305032a) (ReplayFast.packedGroup 6 0x1eb604791488f3b0ddc9c3477996560f7458143bb95020a7c55943b587760ed42e8477793aa276c14f89f88eeb23ac3a7c29711951d369f58b528e9329fc14f8ab08e8f2c3459a83dd16a51d0602c805b1ee11cc650093ba8e3b158c49c471b8c060f1a385c70b0e3625c403c896a8e3701d403b89ce8e17237c463807d11b51bee57f8ae91daa2bf2371c43706591b3690489008d830ad437e46bd9baa36b42638d1c8d73013c6cb46ad8646508a087c10f03e91a6634c84bf098236c234ccd21097a343a327c069180918b60758c1e8c2b23d41ab45f180120b5a2b7c8d1136e01e44c3456391b223ec4c7453f82de1e1220dc36b0e8e106a289d29f146513f6049845c89a70a3c3f9911b1019078e14681e2889f0ddc971400180020e263f98265852a203466483c484b710c40aa8ca281eb022c9854001881e193c279800109ce4d3407a864283c709943f94123810a04a207ac21b005e09dc65740cd8306043c6db409981320f4c1ee8886813321dc1eb887a80730d3c238403386d20f4c1c440018002139c019825b0072078c50580cd01ea026440a881f103a134c276812310361f3c24d8db528b2072c3f64099819a078c01c80330002139c04c84d3089e226c27688971f3e4cbc6de82cb011d02660f1911b01ea0a040668a0b007200cc00084e7013213b427e817f1fe618f412182db8b9e0ace210885481eb18b412d880c819b00cc20a80f5019a0aca07ac2db03c6282c01c80330002139c6648849108e13b4422817f25223e7c99788391b7a0b2c18b87d3011e03d216dc41505b6144c159c0330246078c505803904b61a64159451380660b6c09181e322363eca27ec1230fc622cc78f87fe85b7078c01c825b05b6207c88d829110050b6e14981e304b600cc00084e709da0b6c04780911b7a446c2278f9f05221ffa227c17f03c50b6e16d87cf103636f49fd42db81161f8c0bf82cb265d078e01c800103c6332430a82db09de113c14987e6889f00e40f18cc90c2a00cc22742db8072078c664861500660b6c3f0844f9b7a364414884fc85b700e40f18cc9052618520f1c03904b6000440f84ef1031026609187e7104236d201cc2db0072332404c8a0b223604167c48846813300e40828cd910b900e601c803305b6049c21b8cc90246022c269806d000202640f1829105b6080c3f941e3859e20ec3d9883f1072210c1f082c11ab20c5c81f816f03c62a343f8409985b6332441b82db2236026216dc0330ea600e612d880d006600e426982da873b09b48a442db8faa36d4664883705b6282c88d851310b90b6e6648837040604143f98cd903962172132c7d510ba215442781d1106d00e601c8cc904061fcc2b182910fa5080e29e8d9083a3072c227410580022164275885a807300e40e8825b006600040468819056613ac66c881a8073074412d8033141600e404682b28073080c29c8a0b03a200cc664911b073a11fc664803300721fd440087af0fe20c5c0828cbd1f42052416d87fa80733324019853f0be200e413287b3108e0c5c7718c5f02920b6c4204265806604140e5856f1d9a1f140a482db04c917c641c81cb10dd14fe664844f10721edc0828cab1f36052416d8868889f00e47798ed1062e0414423439d99921ef43ee88670ff200e42278edd18a6052444982db8cc610b464d42039416074412d8033011e0acc664911b04061f743fc844f1b69080e019825b03a2023c1598cc904061eb43e987d70fca1f3418b81cb1e863efc05a8f6f206209b40544203999200cc6da80f504060b6c440886f108e200403b8039020a3a9216dccc905b60c5c3fa42b3902a1f3c407881d062e03d20e8c1d1081e27320e8c53b00020d7c19984330566158c0e842b386be0cbc796853b066610cc164808f064215e401980010c0a14fc3de87dd112621e444a814900ee0acc07a84eb1e6e3a9c17282ff082601541ce8df507461d04610453f865e0b2429d83330866139c31b859905763cb429f856399920a4c41b453f8a8e00043ef87d90ac6477c2b487290fd643ac8d7447f9b561f4a1acc29310850ace23f8f2684b70a5c12d4265800222945058cd9114213ac451420380021ef43db83170f8a282c10140f586b203d47d081191db1096e019825b02461f5212dc23100660332101c7c119b213ac3e141d18f5a0f843ec40f586b23c92066c753011900ce15980f503a214fc10182b30d320a5440180cd110610cc01940cd8566074429f800104061a643e3826511360a544018543028218141f0836b00f20e2439986e50d6e1e5c066828f228a008c30a85f1051a2a742dd825b26221a7e218858a8a7f0acc00084ef10b203d629f80f505920d748c983348d33000440f84ef09da2064948881a8567080c40681d10c9e09941598855109e282c18b885c8567282c42e81d10566217a34bc2cb26090ace00081d10406181427384ed0566216c24d945904361fcc824902b04fe072c54e88368567083c1594695907e4a8c41c46438c86195a0e8c1d102b9195e3f682911015190e14782950fe1074610181d10c86043c546934a83a3190c10181d1040607bc9a5465380c250ca321c1570a7210c42ea858b0a7217540ab8fdb0862198c157804d0c7d080e321862d0522080a321c6430c9f000442c84ef10bd190e88d80990c5b332441b46158002)) (q (ReplayFast.packedGroup 6 0x1b4a528c5432345293e13e92f88acf196c2b349cf89b215c24e2c277196d134e14884d2937b034404649bb8a76512a4dbc00f217126761d2940e93370fb465a49838c0a260a4c7c50f2841262e2f3912e930f016461049838bba3f72028c541256900c6028803092e304d4a1f496b885e4ed424747d583c2510200ccf0502c23e4c8c4867d23a6131c1048349003201543ea91711cfe25ac8428887037641324b5c0410e4a15ec1ab832520e924b621684010cc21212495c917029226b247dc2c107ba517a35fc0890d7d1d661f18759229d23d621a8087080e32a2371c46d069a1b8a479d26f0c19237e1b4833691b7083c1a6858691b3124c9b984e9252e1f8a468c43f232d231e29e8b6091874d3445fc54325b11f6604e87d8917717548674673813a19ca45ad1ef238d22c617083128ce70a7c1118672915b0de497048a7843a4862452c2231bad228e6a7860891430b2444fc51124a1226e16f85ff06ee0f0a44cc0771a8d225e2a19176912b17548cf489387b64eaa448c72b006519562eb8654911b140c978488b91162fd42aa8bfa9117152c2a88bf291132fe45ff854917f9095e12b8e78910f07ac029944e8f4304cc09887a0910717f49f8488186c6104a43dc63704f218742e1824090f3142ca2c4877970a0f844a4487588660e62438c09d04a121be7de8f670172394a138c27115b121b60b791e090d7088c90c486988ae0dec648486786760d5a432c01b05864c3c01e484987ae43e2423c847024d053e097814e908f10ac218920c908b0ee405740a58cbe029225bc2c9096d20fe14c89ec907b3b147c3483b847a02422b7c56f107601dc03e88f2907724c403a8a50906f0d1c23383a505ae27141f342ab855618c2401c803281920d660c928c90630b049ac47e78cc61f9a0c8c3fb032120b62988537043520ae01785070391209e29a8528904713bc878410b8036014408a8d330215206e13b93e29033179c96593991a621eac05a91a6902714dc0fa480b869e160a403c7610de245a425447fb8a76198c87a46558cc633ca2b3c5670ca91f9e3138cd68fcb1594a0244b39dbe12ca3f1c2c1094d09be114826f19391f6e16f819324891f6630680c70d6a1e5a143d061206a0a1c7da47d7843214f43bd47d182f651323e6caaf052626923dbc07700f2260a3d9c7b300ee01e44c547b3937601d452a4787971a1e1c1f083e316f11ebe4de8b88827704ec77e8eeb03ba3bda3c3cb8d0f0e2eca3ccc35d22211e1e5c683df17051c6621d8bc28dbf2e9c21f8bc68db72f2c5d48bda8db31b644aa893707a2251a36cc6d926f224b236cc3dd12550806100922e8d870ddca2b46bf87e2327a334c2c7203d162615d93d68ab70a7c111809d07b61e62267c3d3255d0c662a190c683ab15040be8f4883a702cc04a8dfa835323f448e829f1201001619e8055064a106408586c30d7e06a4347831d000a00f209dc13b205e07947f2413b83d607847ef41078b1204ec083855b1d5602c405582470166074c33e918906363ab20e9c7af1bb21fec26741078b12041c09dc6d91d45041e0e98ebb0276041c75b855b1d56133c3f387af1bb20ef41e08ebd1d7e119418c8eb90e4a0d540ea8d448b1304ec267855b1d5607ec3f391b50f5e3764267855b1d56074c75d868103b23ad40838eb705ca0c620ecc0150fa9074e08385891d6d04ee3ed88071d75041e3e6855b1d56041c75d813b099e07ec3d78dd90fce19a20c5c0db015504ee26384c103a63b0a083cead0ab63aac3d78dd9099e07ec19d87e70cd212e43e88ec302d204ec759818b0db23a8c7528eb9027204b415c8ebf1d4e19443ec85770632146c36f871903b2041c18f46d9826a3a920c5c55b1d5605a419d87af1bb2133c0fd87e70e0e46d4943867d23a60e8c016818b0166027436c413b8ab63aac0b4833b0f5e376426781fb0fce04ec38391b5250e19f48e983a3005a062c05982490db302ac751413b86761ebc6ec84cf0ab63aac0fd87e702763a8c36d818b0db2462433e8c0f005a001405980ab07462b9236dc13b1d46091c3d9458980020bb4760455b8f6e1f5a267ceaf00021f8a198c33b0f0d0c660fd87e70d02474c01687f9016634fc12380a883ab156c1738ec083a73ac476087e51d821f8c7578eb103aa3a9c3f381fb037a06cc6ec8ea9002605841818ebd018a2b7c90882470cfa1a1436d86ef06323acc0e98eac8633031418c829917ad07563f38589099e3ab433e86db0662075475544cf8f5e3764014801505f23ad2198d18923560c6c25c824709ca3a8c1248eb30ae2146c19841d5899e06742b88ead1d52146c0ea47e38fc63b02404c1331aed201e0008eb91d820d041768eb690071b1c34087f68ffb11d40ae47fb8fce00b23fccc0f0006062a3efc1330fbd1fde02b80c5004d1fc636c91890e2619f416c800500551fbe06d91c48fdb092490147e780b21ebc6ec47e5834e3aaa356c0610b021ab23d7c7af0fad1f8e0dc8eb08ed315fc93441d383f207743b481d28fbf0cf48fd47dd826207f438347db86723ae23ecc0db24011f5e0008ec08fab016c014455b80c2156a3e9c4c7069246c48e982d900163e4a3e8c0610f9f0824a2247cd86823ae23d9c7b31d61085634286ef04291ede0d38eb08f671ecc2728ea68f6704b475247af837a3ac21e6c99d0799) (q (ReplayFast.packedGroup 6 0x2ff457e40498a0e01241874e57877637ca72ad2eb146d39461ff87c89c0b224c6d389ee9127381455947c9815e224a2fccb1300662c0a128c5e30446244c5898b031bae0da404e83bb10d61f2412885f909220b4496a46d1a69a37da24cd38f27210dbe37b809d1bae09440b08207031a1b44335849906de19b2727c0891ea9320e206835d1905393648c88931631392e51d90e916312fe659d84eb1685226e1f6889a97032fe45c083e1128939260ea89cc99070b246414e4780da109a52dc3dd07a6296a722c2c10ced390e165889e9c7f0ffc8b54e3b946e0a5c4d54e358b82172c98b4e339eea02f473c4cb387da32ca278c1fb2849129625284f09c6313ac0864bab9d9e00cc5d54bb5851e2ad2361c6c307ba2ed25d7c2cf06291bee37d8b06970f4aec5c34a958bbe2a5236fc6df087a2eba717cb0507c224525f1cbe3135535961158d649c5b44ec7144e2b85222ac2714c5ff05be0fb41bb93b893f34fbc4fc4abd957a27e2712ce2513cd389e46e8291120138961488aaa999b0a445544acb81123332482cacb07b62412711c40711e138864ea817315012a562f085e31529387e2a18abe9c3b05fc40d4bcf979e10ec5dc4e1993ea0a4455c4e1788720d349b14e15846a45422d1c6630b45384e0428bfa913f150444f44af892212ba708c22901124fe26fcc60b0f1e1cac378928f046d2e3e332889496fb05fca264b5b87ba0f4c5ad46c3971e0f5c5c243f187e21b0a4a0cdf928ca2dea498c94116fa0f6c4984db58c5636d24a0c3e107a62502707c363081a0b8489c4e0993e20a4455a4e0784321e12702c2931351380e8af847e9c03507423f4be3853227c25e2cbe3178937fe1f68377260a44049c14cc399861e925c3d38d170d11fe23f82990526276a6fec3bd039d21de43b893987a60f6c49c49ef93520a644f74dfb89de28ec27792729bf30f6c1e9892e9beb37d44d44df79bee2aca6f8cdf1156537de14889ee9beb0a5c51a4df39672339459f4df1851e28d26f7c78d21d6310c67246538ca6160a44cc3e1113137b616090de8b4714ec2d14deb857626361f5898c86c3198c1b0842f091d37a621b81269bcf14ec2c94de58a9635726f1cf811d1602e47e54de1918e4d326efc09d1ef5377631e81f69bb7376c6ee832506463bfa6eed06506523c026edcf0320e60c9c8334dd98a42458a46dc8db05093716045839c9b8710d40438155024936d62ec87fa9a9f05bc6a74ad585522b526d8c547253136ae2a191e29b4f08ac13b8cf695cb08b41548ae49b2f05bc7904d8d84b202ba6c2c20f2259354e2778d5291f716ac3f14767858223ec2d285a70ece129a6bed2d7247135de1f08d529ae308648964d5f8a8607d26aec67528021612052c53d01491dc618b87709aa74b5c93e4d4f84ee171a6a3c2a9243515ae2b59404978714c45e14d458a6e18fa69fc49f0ad614a431a9172807f0eb401f4d33856a0b0a3ecc3db0fb106060c0854127d934861b4886a9a1f0f5c8944cf38116316c2e7839e8f771eec1214ce98bae10b42c54cc187aa2d9a3ddc5cf0f75109e2138cc099c3404c20085c10f75336e8c4867d181d335e19d82d6914713b44514b618a822d8265ec17f0a6532e685790110982426a65bc5170621228e2ef85491145305e60b8f82916b0f5c45a4cb58876487a020c041004d19de1e98676995f198c29e8c9a995715242c14ca9875a3e62651cc171f01327e24984e9094d19363158537051a0a2c2dd85cd045a18fc32693fc993b143416584050c3618d431b8cda992310d41d045218a9214842c14c878b7e17042028c8698bf01dc0194c5da15e427c28e903a8acf0aa42b34c538c6618ec2424c419fae11ac86c479f88d21e7a61dc293109930ae66482ae984b1aa435282c49533178454c4c2187fe10b41d04787853e2ae236cc7870db1305e60b83ad074e425260bd0970752429a5ffc385106d2ff61b68afe909317844244bfb82aa302a41ecec5107a3b1c1948f8e8f33150c3cc4595825e1652291c6090f1e1dbc45181dd0a451e0e2ef854925622f043c188a30f2a50cc33a80610b052f062ef8d528a7f083c29f4ae195c228aa5c5cb8b17da2f041e88ba097d72f9c5f54bf987a64f1201fca53184a00fa404c3a712e11e7e19c805f10121e7a5fac059233a304a5f1d2e917c514861918520957f175c55f4bf3a52630ec98c4bf197e23f4423290da97e3119c86d4bdb86f60f1a47bc09d130123563d988d500fa23da50bc29712e51da619f8768942b285450b84e914252f5e1d4928c979744844b8488b868e2f2a00cd0871fce41f4835801920052226445888897971b4c00a824e978f2a7c6d3928c9787196ca054ba785824acc3f14b8d874a0e9c7bf4b898922438a334c4070cd12de601783fb28512b960538273197126fe1ee8ece855717ec22a82aa8e3b158c38e89bf00ea29624c6c37719dd24de0ab848891f323e44c6807700ea295a47cc93711ae01f447c45a386c2168a571c1a504d52b8614b899e925724ac59743bb87762cfa56fc56b0a5d22ae6df88aa94530a7c8a04999933228a4149898093330a5c14789989533178c2ee8a98954f175c8ca4a97952e17bc5534031825a00c20c8c5ff0321029628a80a4900700544014ad98bce4b2a227c5d7089d2a7e1a091a89143150c4504a538676) (ReplayFast.packedGroup 6 0x458c15d8497152a080c7ce836710d61e0c6648ab88ab3268c58982930f06080c58c455790d61e0a16ac4970aae0b542644189892e15640c4436fa46e05d454a80010c0e1e3439a8b39015a2c5c4d68917276e0dbc0af892b165e3d843ec8f5f22620bf4036842716490dbe0bd80ad03b601bc0ba8a950002181c3cb86b507fe39443dd8f631f2e01b40dc81a71df21f640648f731ed600840a3802903f6485a037c1751c762f8c0ed8175152a0004303878f0ec21e345a087970d6a08c40bd80ad162a26ac48a8b371e42458c15d802100de1f6467981491ca22cb2037c06d00de090c10e836e99e702743ec80c90292051c0118029165a38fc33f83ff034e1a746b68f6a990f27a414a8a2e918f189432d88c6990736144514bbd933e36d423f4b7f93762bca568c0ad052e3ddc4d1809d11952a5e9268b2a9093013c4244a938a22320a498c62b1bc11d9e1ee876691a7178454b47d5809e1f523ebc5170fad14362868c868c5f18bc0fa488783f6221a3b4c1ff0ed1212600d8ad0906b005441a47f983f61fe23eec05d0fb9001609c80048fe724c45de458b813a02b47bd417589f6181413f80010a0e42141ff88ef02e9158e14a89d482eb13ec302827f000205d428390850826158c3eb89cc8ac713ec0ba860504fe025400085071e96234c724860d0f1e1d84302827f012a3d2c4678f21046a18343ca860504fe421420980951e9635e44e68a3b2492354c570842f0a8637942c5856282eb13ec00085070c0a09fc84283ff02be3f1425c8e49125600042fc860d0f1a0a5c92a930d134626a44c888cb109212540ba8371843e0dc463245f992fe23ac0a48a3289f717e427d83cf0fe6332423f915f010a206e6ca91268fe709dc0bd87d1138a369c67b94271f46173c1e982dd1b2a064227dc5f9000213ec664847f020a38748af881b1bee163c0b785e321f113ee2fc827703aa05ec4e28da70406509c7d1889309f64392329c08b23a117e60c68388878b0f143f9455b9c4a0f84713449b999211fa0c6c49b031a36440ae8dbc831b3324480818d1f460f842fc820321c906363e88e290319126e0c6849b0ab621441f087b48ab70634664849b0ab6075442c80010fa22dfc549865296ff1e3c30385e310492a4e96b8cc70576141c9d3835d109d194e0008b0716122dfc32945f999923e8c0ea889309f7354c7318a9289371f44714418d800206342fc8cc908fe041427d849b11de4f0a5cfc8cb16e30a6446e4b0f93220a644ea483f907e269a4cbc9e910870a644d145f9831a181466485f90db223bc42145f98fa2332498681d5031a12e400086070f1e1e343958735132e2c3c5b88b2b1626244c54085f9226201b46858b2096e3063425c81d502f61f44664899700024c34303878f0ec21e345b88b9f22c63c8424a8adb00422aac53c8e5f12152e7e0008b2f160e1d9c6af8af496e300043e8930d0c0e1e3c0bd8afd25ae357c5754adb892a2b6a587c4b9031a07543e88cc9132e000498688931cc62a8a4cbc8ef00024c34303878d0e6a1e3c3b08893124e458c79084950576008416e8933120227cc89889971c8e2c3a4f9ca6f05262642480c8cb052624024cbc6070f1a1e3c3ec81491cbe265a499c9a705262ac20c6c001031a332408284fb1266126a27dc601045227ca24dc47f261a181c3c7872b16ba37dc27d849b26920aec07a8b7105222aac5b38aac96e3279c5b389e896bb4c34303878d0f1e163c23f8ca521f2125415d816f19e62d741488aab15b62ab25aec9e713d234844ed4adb86d2500c9b84ac393ce0a644d049f3832609b49f8499f933e0a644f2425193e60a644d6418d8bb233242ad818d126636ac12849338c0a210c07a93be9087114c1498d8907b6232a229c90107b62ab2128c7d11992156c0c681d50002114c4998ac3261a181c3c687350dee1e3c283884304a22a02561d30d092a0004303878f154610c478a88511afa20e453b93a310d52a8e5498d7d1f4524ce000882f0bc6181c3c7878d0dee1cd4583850715ea35f41288ada88a733242ad818d0002114c49980f51526141c1ff90cd062e1f32549caa90526267a499c0f5124f2adc14989ac8ab714043eb418d99921f440ea818d2786398c54c80010c0e1e3487585070ab624cc4938a8f961235f457b49279cd2194e586865314f1156e0008a990c0e1e3439a86f70f1e156c4938d7d15b6094455149339cae2cea493cb9f12662a4a0c6c0f50319156e5b8892716ba2b0c2ad8a8e831b1f4454c8cc903aa00044498e67031a3e8c28387d721ca4f0c7318e699afa39a2733c917169a2adc58b855b150906360bd81d51992224c3e88a99000206341e784f525ce10b447881c508c224da27ac91707b62c5a0c6c0010fa22a64303878f0ec233240568e6703aa224c3e882ad02f6076c11884b922c60aec28383ff1f3a06342e784f49cd32bec3298a769ccf000428383ff276e3e5a732c53d0ca9398e0bd8d5e831b40848548fed21660584103802102ee47cc0c64ccd999a2792730c4610909365e9ee8b0c958b365c40d4933958a24ca587c5e3161e2abc4878e5f844621ac1b8c37106dd114e1bc845296ff197415546538bc6181c3ca86750f1e1dbc87c84951e8e152c9d09451053e194a562cac516fe397614f88a49cb72c1c6f78b0c9cb3027480e8dd697fb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x141c28b829d086a38ec6fa8ae1092e32942909280853b0fb48428a730bc6181c3c7876f0de21d849c1930500da0aec17c916320fa2cec51a8b3715e20d444519319253a0a3ca19401d803a2172128c1b9088d06269a6858e830f43e40bcc16f1abd05d628881d502fa227c0ca8370828b15246ae414382ee1abc388409b80a2126a00ec82510a6007428380010c0a13ec13f80af1ef602743da401da61a000430387950cea1b743c7876f028a007458a8b19092e06245e08549226a228c65584c9251a018438886ef03be084200ec09b04a205149868001003a050c42d851102fe12dc98686070f2a19d43c7876f0e56125c0ba890b123224242908b6682eb125c288817f094608c498686070f2a19d436e809d10be152445181790996083c7f48fed1eca0614a1681c305fe12ca0a1c0010c0e1e3c3958175160a2cdc48a836918be125465292d710d626ac15d8af302862ad20bac0010c0e1e5433a86dd0f1e125c2ab8175178215244518cab099601840c3829d16060da443582d583be0a8a14ec6070f2a1b7433a8cab114601845e082d50f1a1bdc87c878328620a7445241758002181c3c7872b16122cec1b48c5f194a4b5c43589af05762bdc55c814386ba0a149a6409b828a4c3400086070f2a19d436e878f0ede0074302827f06de050c0568f7b02ea2c544868a2f1632062489a88a31956026c19c8061052a459a0bac09d02e9050e30387950dba1e3c3b785110612050c57e8b15121a28bc58c8b1325ae125c2a4913525362f1c26441438c0e1e5436e878d02ea0dcc2c590f9092a32940b780210286152445184cb041e23fa2c5cb0321d228d21b9ce4b161109460a2930d0002181c3ca8675003a1814209836f04a22c545888b191782152445181df1016083c4f48aeb02f6111a128c373003a1814209836f0462051498680010c0e1e5433a86dd04a2128c0bf8fed10be216c0bcc49703122f042a488a31956058c291806104221ba40bc42518c0a104c98680010c0e1e3c1288557013a02b47cb4373803a1814209836f028a4c3400086070f2a1b743c7876f0a22094424b858b15fa2c4c58c92d721f232943c18bc10a9244d4010816310d613241b98bc68b17125c288801d0c0a104c98680010c0e1e5433a86dd0f1e1cac3b085570f9206f42c58549195613241a682d1061a0aec8b18b671605162e000878d0f1e2c2456d8b3a8aaf125c000890b1232244c1b4855686df0514000860504fe4214288836f162a2c4c5178b19051e1e0a1b7c60504fe00743e48175921623ac48c8369043e45ec48a4145a61a0004303878f003a145c0a287d706de05d40bf853922063bd415d85c50a3a265c3958b67158514762ec8ca686e34d0c84241758a2e05143eb930d0002181c3c7801d02ea2bf458992d7194a2bac15d89ba82eb0074986836f02ea0004303878f160a2cdc96b8ca505762dfa0bad30d0002181c3c7801d092e05d4581836910d633245594175800205d21b7c60504fe0004134858b190d09a6475829511b9051628b930d0002181c3c7872b003a1814209908504fe051429c9103057609a47cb8853013a2d9c485426982fe3bd42e6942d04850516302851700020074209908504fe4c34303878f0e561d8412881450576458c4898b1319822c0a128c78d0f1e2c1459b8adb1629051600e86050826000428b908504fe080c0a28b1302eb4d345ae41458002145c302908504fe4c3430387950dba062410184970f1e1cac00e814505a21324866851d208d051628b8311036e06c482d8fed1e2607ac13489e718be2372065c50b2655007600e82cb113e01bc0a2801d803a05d454a800115062a146a080cb01ea051e4c88293199229ba065c6070f1e1d845408f2102de458c3ca86750ede286c7108a831abe29dc2908a8d150d007600e80cb028b0b2c07a889f2695050e51b83711229032e06588ef0039032e00e8175152a000430387950cea1e3c3b787610c0a0ffc07a93b3015a09fc8428f770a2e4edc72681431ca2245448980cb1211050e58a8b1315d6032e24b8dd8803b0074165889f00df126c9a5401d82ea2a54000806f003a032c4cb89ef0c0e1e5436e82d503121e5c35a878d0e6a1e3c3b08f2122c605bc01082bb028605145b886070f2a1b7416a81890f2e1ad43c68735028e1d620a2c1451195050e303878f0ec2458c15d8f2100421e5436e82d50312125c3cb86b507fe3e7461080ad06ce01b4435878304a2050c5b84251919626bc04e85171f2d032e128801d80de05d454a80010c0e1e5c35a878d0e6a1e5436e878f0ec20dbc0c4801d01963c848b180210576156416a87410eea1d660a28297028628cc0369131084e28c23a0c60504fe0ffc7288ad111d51566517814b852e268a065c00102ea01bc1b78df5003b2a5430387950dba06243cb86b502f602b42ac82d5029626a4489809d0f76057c54b8b2b1eb21f647af8f5b1ec2032c3ac801d03720c0c3a0844124491eee0bd823107fe080c3dd8f63167601b45e088a328a603220a5c17b152a181c3c787611e42458c15d80211256051c46582930f06080c48c41478c0e1e5436e82d503121e5c35a878d0e6a05140a1806d197e090c213821d23e20a4c1b68aae828702743ec80c90286051c9124145813a269c89889a5084e01b43ec80c902960514912492b8ec2) (ReplayFast.packedGroup 6 0x178c00086090f2e1c0c3c7872b0f2a12bc04c869726961ad44bf8a33145e28d451685c5147601ec33b8073092a0da42a182bf2432046c1128d5d116a11c4335854f0a9a11041a991fc895f000420384af08660b1c5fb934a895f178c30487970e061e3c3b08ae1095e1abc14b925507ae268a257cdf5092a458c15d88f1095e28cc5178a3b196a28c2257cc65052e268c1b689a4829702642f1821f248e12bc0a546b58d6a4b7a34bc72b1bea1254386869714651c3610f829724324924374c36913451b8e3c786b58ec208d47904367892a1d8490c916306ce4452357ca3307ae28ba27cc40f269512be395836916ce12bc90c4143803a36a40a141879c5627b20a1c187028613e42c5ce1d003913e600080992696214442985e30c0e1e3c3958b6706d20aec406854109f2087c8f8885a830f050c0c380010bc60264303878f0ec22c045888b2b1afa0da424a8f2115de21ac0b78ab11abe4d320c3c5e30286061c2c546538002194a0c3c0010132181c3c6878f030e4d349a586d11c4a2b6c556829113d1061e0c3854316062c4c1b492a48d2f28b468d8a2e8b1700040a18099003a162c42c85e30ca7181c3c787611589162e00088590bc6181c3c7872b0ec23c8422382350b1517162238a348b172144303878f0e5635f42c2c03315d5050e2f1801d0002050c93f456388761b8a2acd23902874c0c15d88ad0ec21d148b1935b11ea01be5788b2b1626432c590401d803a050c3e2401d828600741f08b070ab200741f18143165e38a4216898d16821a5c0374559803a0f6c58b8143904a1ed400e83e102862142140c4fb1609050e0a1828111ba0a5447580f5173d0a06140801d07c60f6c0a18559085a1a5c4f48295145e03d442145598b0a10d441f4281803a0f8c1ed81430bc60f3c00086090f1e1d842ac828101ea265c4c682bb22c627ba140c5e30c121e3c3b08c87050226322accb11269e194c41f418d92160f7448841438f6a156488d858b0ac600741f0855902862c0c00e89a100020a4c0c687d71c5e1e0c584458b8ab2446c2f18143003a0f6c2b185590002162c304878f0ec20a4c2e2898d0576458c42c45c599922ab22c5c9a30b1626a22b1c01d07c6215a2acc55902861dd22acc143003a0f849248563003a0f6c0a185c5085a1a5c2ac45c58ac600741ed81430002178c2ac858b1be9158e00e83e324ae050e3da801d028603d41f0885082871ed400e83e10ac64a847218563028600741ed85e300021714357860909661e3487586b48287087c0a146b596262cec3d18e568d5f175c4638ed3237917162b1801d07c6144a2c2c6971621158e00e83e110a218ac00e83e307b6158c5b0817d0389158e2f180010ac6161410f8a35145e162e6f590de8b0b2164259c6090f1e125486f9219057612ca2b1cb2b16224b9c90a45578c52109465744c98b564a9225bc6070f1e1d84790816f151e357c4fa44b386ce3e72223ca2f1456133c516438d91b6111a16ad26b14350a0615d9163258905d62b18a1a803b0074412409b8a964e847a39309270a160a00ec01d10b901be9cf8b38803b01bc00085e30136181c3ca86750dba05d427d801d0bc611fc38b8be3050232ac451854900c20b52037c06f0a8236440ba409b803a05d404d806e83bf2ba418b8afe828b23543d98934803b00042f181450c0e1e5433a878f00de00740ba84fb01ea446c1c6934d1c3238245f988a313f2077c79a89da871b00049a685e31c32389470484970a922fcc2c281df264e276c4f5836b10d50dce929864285ab125c5f984cb02d20b520f6c56d210d05d69a5860504fe00040ba806e828b01bc285853903da439c3c7872b028a05fc8818ef5057617341c6824283db051407a8850828b01bc028934a80df051403786d08287088c512406f828a4d34037801d074600049a5823109f612542f18e091c32181c87c8ca50e1a1e5436e8675028501be0f6814500dd07b60a281ed0bc600041b984fb096612dc303878d21d62cdc59f8d651bed12de0f68145269a178c00086071afa1e3c3b0916305764e0466644b389661b449a685e3000235f466644b38cb618946f34373828a4d2a0a1c0210a922f0465584c902c6050c5294145828a21621b7c37b26bd05160a284fb003a07b41d1800102f6080c14ec4950bc6181c6be878f0f2a1b746af8af715e61e0c2a49213099221ac1b58bc6828b07b42f180010c0a09fc303878f0ec2458c0a2829d06fe02542838f4b24da0e0c475889912fd0a7600085e30c0e1e3c3b08f2102de1cac6be84951abe28ac484821f00f20a7490c41458002178c303878f0ec23c840b781ed06de2a342f186070f2a35f471d8ae10a860514940436f8bc6181c3c787611e4205bc395878d1afa12546af8a2b12122bcc03c85ed053b3b3c1b3935f15d907b60f6829d269a389214ec001053a13ec0f6817b0bc62c0c58284950c0e1e3c3ca87610ede19d48b18d5f15d2080c2908b0883db0a741b784fb0bc6007400086070f2a19d43c7876107da194c4f783ed0ca629cc8b18f21057626340af81ed0a2e20fc38b8be3133e0dc62a4880a83db3f5478981ed023a25ba1b7c5e310b2007400086070f1e1d848b182bb260a18f46c8429d853a21421a8cb050f062a34584429d8c0a09fc00e80010bc6181c3ca86750f1e1dbc1f68a73210a)) (q (ReplayFast.packedGroup 6 0x74019800d0002178c304878f0ec2046c1b7822704b705e479042278a862cac9538b2083c7178c304878d0a860af46418b23254e2cb208dd13b044e2c0a04dc29713490036006801d0236026c709849a8237026c4e6801d0066003404d811b02aa10c49fb83f70bc60004968935d062e182208dc09b139a003412d801c821f14f408781f28137026c88d811b0bc6000493f876110a2213c5cd88588137026c08d800d15c2078c6fa81d51c761f5c94083518a82228c10792aa83c749242f180011bd9026e00e89c5001a00cc00e800103c6026a18bc78d21d61e5433a854b2666385c2c142bd853a2c220f1c3f7086205546d285e304b60754304878f0f1a078c3b790eb14562bec57b8af317a644d4999821f082e2bb20f1c25b07ee10c40aa8da50f1e1e543c6876f0cea43ac5e981e3057a0a742a5831726650a7651d8b27053a2d0a15ecb2916a24cdc5a3409b8066007400683f7086205546d2811b03b6178c00082bd15e228ac5748afb0c12437c24a821f0f1e1e543c692190cea43ac1c0825b013612da15ec00d003a046c019800107ee10c40aa8da50bc6096c15e8b3f167618242a5879524b619d418bc4390b060d34a0a42bd9ac22e6c113411b801a00cc4c682bb003a44ec7278001274a0b2c6fa400d80660074000800d02360af42f189cd107e0f7456183770112507c4cd82bb21be27ba15ec11b001a00cc00e934d22760a0671283dd030d046e1408317001a007408d83dd1b4e24ca08dc11b00f50a0618b800d24ae0f7492482811c8637d2140c317001a495c1ee924900660f3c00e80010bc618243c6878f057a437c15d88f105010af6147924a85031d84790876f15c20af401082bb03b640cc71d880d092a0a5c2f6828113490c5e00e89c5001a0074019913b0bc600041a8860906de07543c681e307ba28cc18b8b2c86a3178c3bc8609092a1e3c3b0822707ba1f8c5774227892a43ec0b790df057640cc113429d892e0dac2f6400d853a003424d8350801b00740068e1d06a34d2c14ec00d2236178c0008607001a390c14e8033001a075471d801d07f62b843ca86750bc60004924817d00a2227c2888fed05763854519837114750c5e24b85ed06d62c7a16ec28f15510a76019800d000200741fd811103b602cc288802f27a5078e89d8850801b007400681e30da2178c000829d133e11fc41f90f90ece05bc5618089197d0a762f1865283c7078c006801d00020a8c2f1811b1b4e2a8a0f1c1e3001b4d2c019801d0002003442c85e30746329487c82bb02de40cc1138a8d0539089e516828f06a100360ed801d006644ec2f1800115c237d465282bb1c46178c65282bd21f20084303878f0ede12543c682dd052e0a4c5188317001a0dd4113866c85bb178c65282bd21f20084303878f0ede12544bf89a5051e3194140c31706ea0032121c155010a0492102c49502f243ea039c27700e500369d78525040a00320f1c9c50039077e3f08cc906b107265ab83d716a90606450934a8297089c03f414391ea0072037ca5b14960f5c52640338066077c037801d02fe09dc01785110392060410d406f83be00cc0a1800100de27342a081d502fa38ec0f8820f1146052c51d406f803a050c037803305962a4c711889f1f3a173c0f141df803a01bc01981df09f6142c70741df8066050c02889cc80e712543b092191e4208749b7403383be2c4c2018b03028600042f183d30c0e1e3c395803300da0d4c00e807313dd077e24a840306a601bc0a185e30002182487d878f02de077c1218281132e22440368cbf08fd0a062f18495000243ec58489e70a46152414042438c121e3c3958bbd132e133c56141df86a6178c24a800121f605bc304878f080601bc0a181df197e090c10e92190882155c23882dc83bf0d4c2f18495000243ec0b786090f1e437c20185d900de050c00e836103be2bf46c48b19155a0b046f78aeb1b562c720efc01d0bc601bc1a98403000218243c7849521f605bc1b0806d081a437c15d814308e221ac90c821d047e038c223848d000218243ca86750f1e1dbc3a2872b21be12540198ae916122aac0ef86fb0a42396c9d784391b622c12246c35d12d5111e00086090f1e1cac019844688e311041b48447961200043048fa31fc2396a1b0c06d081a1d14395849500020d8c2ab84412432087411f80e306c2123421c86fb10621612220d3a317f9100e1a9806f003a100c044842d0742178c15d800121be21621a9c35300de050c0008df5139a178c304878f0e56125486f82bb088211c43cc844688e3178c371860888831cac2f1870d145e00cc516435380de050c1a94367892a129c980866c86a700042f18df50966087c40642bf803a046e044807384ee445a037c06f00e6050c88d849a80df01cc0a1801d10a600042f1806f02363812151cda71125046e04c85e30c121e3c3c68adb158601ee6d38fa280df18243c787450ec202242038acb0cd201bc790836702de087412140738286178c00e800109f218243ca867500e601ec04c811b2522052c4bf8a33145e28b451d8a3706d20a646558bf3114647c41498353044a0a8a0a5c21f249238ec14b86e923e1046e04c85e30c121e5c381878f0e562b844e692490a82052c4bf8a33145e28ec68d811b0071052e288814a80f700740a184f900e60b2c44f89cc80e7) (ReplayFast.packedGroup 6 0x206c03581cf19f217344e280fb13c200343a68e1d055a08741e7802f080e0fec28b832f04b60afc469836903ce0aec87184950209079e187834d17a20e2c00081c481f701ac0e781e701f600bc25940fba7c602140da8d9501f5079e03581cf1c3a125c017840703cd125e03581cf19f2173428390b50ad9073e25b8203092e12dc67b817b094e12cc0f781cf0ae912de0358497096e145c07a84cd0db23b844f0800d10c113360009084896f01ac24b80f5094e12cc25b82fb043613340bf82ce899b01ac07a823f0b9e170c9dc86d91dd20ab43bb909d21423c2419287f4896f0d9418544b386ca0c4a253c5070ada129c0da823f095f173485a44a78a2201ac24b80f5059e0d94186449780d611c64778d951286104c31e842b14fa1174430800d239227821b0ccf90b8611c21a9c6d11c4a04146ac8ccc807f0ab409d87771f0a429484c9091215600fc786406b999201aa0bbc36106a501ae035847f19ee170c0bb847188224daa0bbc06b08fe05ec0ed82ad016608c424b800d151a1d340178471111215b47f58e91002600ac33f869d02ee058c81e4471855a11fc0bd8497001a2a343a6850708e1125e23f848d8a6e3642197c00d065d11c600088bd0ae6317220bcb9917410fc610d882a839720140e5884a857f2b341488a0884b71234501425792ca2584a23895a848b38cc82e41a187761d348f0810c831b13a44b2406b834201ac0c641c5a076414c0f08f0c83770eec718874c834305ec24d406b9992348c11f85cf0b8601ac1f881a1085a3e746df81c502ae24dc247846105c64ee20d0c23f0b8e01ac1f885cf0b864dac15681a1037600046c890610a6e11c20ddc301037637741cc41a1855a36fc20b406b847e09141ff840507da0e4c05683f10406057c1e785c7055a17243328c9b130a14dc006874d04b6125c12b906105e601ac0d081ee80d70034035856d057d125e4b28955128e25a457388d311a1096e184825704b50afe15f8b44891b0a445634471801a1d32228c6270ed9111e3a6888920c5105e6ca815f08ba240412b8fc31b6621046c3884c880714543ae43f18b8e11fa1acc35903d90ed604c888511520f44447438b941228444ec8a190bde2342035c5cd0b8601aa1c0d16f22ae22e21bac5750a550dc61f0895686df13bc27689591722454c5e640b99d063f1405c8f7a86b30d641b084e9174a2f3a1b0c6df17aa10ec5df435986a613a45e243538dbe2fa21a8d021208e3e5c7dd8b6921510cbe509829115b90cae26683cc862f189c2ff849f076a138216aca0d1431073e0dd81a1039d0b3680180bd1ecd0afe15f84bf098241c215fcffd097a402215ecfd51d3e02e47cb42a39fb23bb40f28fee853b00440078106840b0cac55f41ed83da081212dc8d70526241a113c1cb140508165d88bef088a1b6a0f6cba90e321b6a0f1c08f0481075644481ec831b023c12241898a321c7a0c0c42d08160fd41bb85f525fe0b9c9dc414789d2124c5d341438be609e497d411b97720f6c4ae405195de0b04580403986460ca4788401d831a0f8c1f08b00801b0074006882e803b0074006803900a2384c0a18b0e80a3007400680391b520b5201cc051001a046c01c41439b4e27ca01cc0510072003400e800103120afc53f8a79028e150c04292a5254e169c1028cbb153501460288181007101460a1800d00a2078a0a1c00d0072050c16681d527ae4d2a0a1c039001a00040a1878f0c1229cc98641e380720034000860d0f1e050e3b08a8104b64d2a08dd11b031100e601c811b001a050c88d8b0e828700e42c5811a8073050c006803900a329fc1ee8a788073003453f82d5000200349a5811b003a044430687970e061e5433a80b314ee00e40288a868287046c006814303ab2c3c88d82d482370754006800103c6046c58741e394fe29dc540876714f1046e15f811a83ab00340c4801d138a046e006801d000229dc5408a1b24d629fc3b38a79227629ec98683d70ab101ee3b0872b094e16ac1c5407391f6504201cc34f101600e490f858723b607fc099917e801b003442e40338b12477a006c00d006611fc664811a806700cc2c5811a80670034019847f006600344f785e3003a046c00086090f1e1d846a78f208067003400e811b0bc60004304878f0ec22b14368400d8236446c00680330236000410185d90a86478c2f186090f1a43ac0398b3b1cae310c6f940738bc6089a019c001003a00cc006811b138a07540f1807b138a0a8c2f186050c121e544e281d50a8601cc3328a51057a0dac14e874707ba379459842bd964e379459440738bc618243c7807306d6369c43487cc83c7078c006429d8c0e1e3c24a88a726e1078e2f188590002437c15d835f065d075621986be82374d2c00684f902360754940929106a238ea0eac01d0066003408d84f9000207541fb91e507e2178c30481e308a2178c304878d053a320c18b9291168d0a76948829c83c72c2418b8b0c83ab181427c800d086e046c0ea862906a62e3a0eac001003a00cc00684f902360af41f881d503c50d4e0068437241600ca15ec3f11612320c0ea8b048237003401984f9003a000408d85e31bea4a042a1860921be1e5415d8d5d0a9240cc71d411b801a00cc27c801d000210dc08d83f702aa36942f18609044e2cec18b8b3e844f437c15d87988237))) (q (q (ReplayFast.packedGroup 6 0x2f47ae408b811606ec094863d14e906ee01a849a836b2aec14989b0811700d412b803f04f206d4045823900da127c28382770bb2073c1e781bb034a0bfc18282f3062e012426f80ad082617042ed854719924e74113824121de182c3c7872b175638920ddc1cf04ae06d4045803f0a0e09dc13c81bb038a3324167808b0c4e1764187823b08260d8423d423b893e4ab49d484708377095c0da808b059e06d401f827904ee073c04585d90a0e08e418b8413047a06ec187823b1d9211d413d42418b1e333448d829126ee20f20e7c257036a022c01f823d093e146c283827704f2332415681cf034a091417784e10bfe0902122c08b059e0ab4045851b26fe09060568001277e0d420e7c08b0a0e2ebc0dd81c5059e0c420e2cd370d2106ee28381c317a21a420dac03f047a06d466481b7039d06d601f8239047a127c313850704ee09e42ec8245048206d40dd82d507220b8c2e88035038906ee2ec803f04f209043138cc903750b5624f8627089e23c41b2842d14ea055c23093bc836b0d7433281b484af14d453a4245807e08e431385070bb2090412282c70722168426a8690848b00fc31382411992141c13c85d9062a06ee1ff83930cca06ea120c03f04ee023a11dc49f0c4e0df426a852e84372e049e041cf8f0a11fa0e2c1cf038a070a0e7c49f09ae14ba0e2cbd109bd06ee31f853708fd06d6219845083430a444fb413b85c24d4a05cca77053e2aa2035c1cf0a5500fe664806b017210c42ec803f0fce003433182ad027606843fd85bd228e1d342da81ad247d068601f8517027606d40d080b902fe01ac21885d90fce0d8c0dd81ad0aee16720ddc51706c60b849109455062506d603580b9086204a401f80b906c601ac21885d90fce00340c4874d0a2e03d409d817b02fe0ab40da827b1d9211d45d78001100a06b40e241b580d600fc05c83630342198c2188e6100d6176405c803f055a04ec0bd81a1036a10c43f3800d03121d3428b817f08ea086c0d69455027608ec03580f503420df40dd421b80020b520ddc06b017210c42ec803f0fce00340c4874d0a2e0d8c15692210b6a135420341b59b7a013465341a1817200fc79680b9007e0d8c03584310a2e04ec0bf8c370c3e17643f3800d03420b3c9d3413b80d602e401f84310bb21f9c00682ad047e17243fd86631176170c8a3874d027506862bb840682774f9c1b185170b86451c167800106ea21ca01fccc9007d03ee8428fc501763dea01fc03f01720ab407d800d0ada062422340fb81720624035836f0482022c036823f02fe05bc67c8cf7055a00fc05c8431037602b40008fa7216a086c16785cb03421084230813b01f60b5209dc06d027605bc15684e7036a0eec1228257277e0cba1ddc3031bb633320ddc06b06de0904045806d047e05fc0b78cf9055a00fc05c8431000236546cd8fa7216a049c2e585bf06560fcc09d81bb048a0bd483041bb8f8e1f2c3e194170f8104ee3a6931f0e9a06ec6cb81a907c204ea1b7c03f095d0d862408dbc81f74efc1b7403f999202e40bb80fb00d60ab401f8cf719f2090462b808b0a0e00040e08fa704360d843a681c510090d8600082ad20c22a640008db31b2e0eec9df8d7d10710a461488aba85ab071416a90aa848738642778df6844f1d341dd82270277181c1b0878e807f02e403584310486141c2e780b902ee03ec0358431015a03d40948421024e08ec23081c1141604ec01f41c1801a15cc203413b8d2200d469b821b038100fe00085cd0b860ab426d931714fa00d47d3882d059e04ec01f877713fe1204854422789de38620bbc661028503ee66480b900d630dc21880fb047e090462b8507024e0b7c2ff832b0b9638d42708fa703360b3c9d440fb80d602e42ff82df0b9e10c46ca83cd024d02e6664806b055a03ec00088ef1b2a048c31e8637086e3644295800d044e05dc2cc84072216104418291c5017206a462e87c4880f000415688bd0e9a31720bbc0fb00d623bc09184370c7a3644295800d044e10ac31b8d9506ca101c4c7936d0286442c16782e1079e05da203c2ad117a201442588c511821d343074227855a145c28385190a2222243a682cf115e424c81e8407173a089c5634407858233320f6c06d02de07b21acc4bf097a402a0f6c3cf06a505de22d82ad0222101c036849702ee0d6484b90a3211e42b478584bd0af60ca45b6417788b642bc84c90a521223c348558f85069201544b6817703da04f434485530e0d125e1dd8d97021a124c24b84e91c31125e5d38ccc880f21ec094438b8a0a49da1bacf0d214a0ca4848436fa63e0cbc1b78e1886c31cac1dd8d9725ae3b3c576432fa75a1e3c6fb8e2525ae333207dc06b01f60afe21b812281f701ac07d82ad1b2a34dc091863d0c6e10ac53e8d910a2e0afc0068577028622f444e8873100a212c6e48832857f048c215845d0c7a29f46ca800119b22784170911907f60bcc0ae80b91c4d048e091894283cf163419940fb80d603ec21b81e684b710dc4a141e780d6048c4a1806a81f701ac07d898f03ce100c8a383cf0b8616fc67b823f048205bc036808b13c20d4a0f3c0fb00d60d8407d82ad009a01ac28c825b03ce0afc2e0861d0c6a14b42b941e78b7e079a15fc5d90ba217cc889857084b7170c0f3c20b0c39073e2b6852706e903ee03581cf010a) (ReplayFast.packedGroup 6 0x47ac8f08a370f1e1e5495b8f910ec219d43f29405095a4a042a382bb0582202c95f924904ae28ca0bbc17704da05bc00689b323c226ac2b589cc82ef1774136816f02ee00048f590fb0f1e16ac24a87610de21d1440e8995095a4a7403982bb00da26e42138cb31842271c4e189c91a1e0c8c8a1417784da05bc8f0817709de4a044d582378fca27320bbc26d02de47842ee91eb21f61e3c24885ad0ec21bc425682bb058225fc14a823700da26842138c21196609e40bb856527fa25ba0bbd3c902ed09e69e4897884ef19fc015426d807e09b4138ca9d1f2109be2fe856682ef25dc0bb834f12f509b601f800d1026273212dc9d10532260212bc5cf1f3909161398b788487143464e42418bde396211fc4eb0dd908f602f87de845710e45f8410b825a042a111c547101501ce3b08072840f151c11541eda62646bc14d8547246101ce1608072838b07141c441e78a8e14a20f1c03f03a34bcc7c841b5807e49220cdc19b101506861ee83708337151c64c418787b24bba029c0531c6d05a632d856909fe05a20bdc3c1061905de4bb89751a1e25ca0b4d173265a11620a1c5e3044619e2045c08b120901360268b6282472edc5ca4105885230bc20f85cb0c96209a045c3e307ae240a029c05307c60f5c470405391c60f6c503404d87a22d7a01fc03f00a6041413c814302ee293c97b865907de0134114820b03c5014e01f810504f2050c2f992f70cb201341148193258e452406a93f0807f014c01f85f526d6014c1fc803f9992014c13c803f02d210dc045822922be09c4103812282d3066c045413b880a4662045c053231a0132029ccc9007e398c045403f999205ec09d803f020a17dc9b5817b027600fc0b4944d073a1f445be8dc500a607b209dd18d0209014e0b4817b00a6061c0d081b5007e090ca26860302760674105861d10c106d624681d08343061c0bd80530c3e079c01f87d10341061e0b4817b030e00fc8af823c830f2b2411f81b500a632f48c68186847f05a40bd805303ce00fc3e8822922be51340d082078bee198430e819d27e1079e0b485d90d3e14dc0e8c053231a06820dac0f502d333240bd8169007e066e3e8847e830f2d3c59e8b4515f22c6c59988d9161505fe45e87e91096201443981d1113905a68c6816882f7014c13c886082d3014c0da410580a62182045c1a100a7014c3e8848d0019014e0298b7d00a605fc299800c80a7022c0298cd909f5014e103805304520a32029c08b00a63cb4103805308fe457c12d4053840e061c7008053040e000411f816f02d205ec23f915f073a01b41a98df7157a38941408e09020a33341f08bd30aaa0b043b8890e82f705a411f816f00a6081c000847f22be4f0c4c18df70c0e1e3c395876121f2347c5dd8b6b255e2e5a0b4c23f02de014c103808b02d211fc1ce806d033610c40bd419b85020d4a0bdc36311d105a6103823f0452022c0c3860502d211fc8af8883059e0b840cd830f11020c420b4c23f040e08a40c3819d1c06220a029c05302d208fc120808b0a62189c103818702f609142198aa703ce14aa122c13b033a065c2d182bf0f5905ee0b48241040e061c11e4053999205ec0c3820704820914029813b8452180c615826280a7022c11f82cf048a05a4000860504ae14c428d85790a2e1dec09d86d900a5095e0d681af0a6245ac09dc4131102198c09d4245999209140bdc17b040d0916664823f048242d4248819d032e05bc04585310ef60a0400083810f1e1d842548df682d33324701820680a74084789904720b6014c0b481e10ee5090e615826e84832b24045423fa89a081e0458207001905ee0c38e008117061c045817b283a126a11ecc2b216a02ac8b6423b86020e620bdccc902f5080e58e83d3161905ee0bd855b1c06022a0bdc08b0452061c0bd8601032613ec131849f15be30aa0bdccc9011608a40c3823f02de000493e87611c3237dc9168e0881173324026817b0bb211fc70980f5011505ee664849b04060afc0bd420795920132101c0f50935061e664818701ea11fa0c3c26d009a061c564800c830f09b4664804d04ee061c2ec808b8cba003470c8df71c4a022c6668d5305564f0a0c3ccc908fe0afc664817b8486061c6fb8e250ece3332045c53523c5013601f827901163324026817f183a00340bd81a0809b022c10187d719920ab4045803f04f2068423f800d0a62013428e42039992022c01f8279040e003410181a0840f022c101820684731d2459a42278a0208e2103c03f04f233240d0849b1992089c10342398aca08ae24f932c840f081c24d808b19b233246fb8e0909d603d4197422781ea0a02103c03f0116126c13b85310c4e082c2c9417b8406022e0bd808b007e09e4664911b040d07162a081f482f732f4045c03f04f207140068b4f007e09e40e2800d16a6022c0e2800d007e09e444481c1055a1d342b6820702f63fac13c823116962d1459e85e509d21ea485781b9037a4154a298e90840f00340d041c5891a07120e7c2bb0719071601f827919920684664808b157a073c98f86090f1e1e543c687610dba19d48758e191bee38240e2922c839f073c2778bf8839f2cdc2768bf8838b124c94a855125fa496409f92850996081c0f49412838308ac95f408b807e09e40458cc90a0e07020ddc1bb018a02ec70641bb9c72)) (q (ReplayFast.packedGroup 6 0x97c4da90051f523d9c1d38bcb13390596190837f000a0c141ca8e531ff600541758ffd1a661aec343812195823bb2060c6350866321205fc15d1f79001605f8fbd0182394c09082cd2006030c7a089b5000a4004059816508ee11f46ff815703b300fc6014165817e3ef4059815c8243001480080bf1f7a02cc2408159022202fc7de80052002120477680c11ca6003c0278d071a1205940908591136e19fc8dd803d06420d920b2c0bf1f7a03047298f41016e3d9c00287ef2001058e01f808c818300148008067860e0fc2002c16301823fec0b281631ece3bb405f8fbd0166055c0ae811108ea3ea48028067000a3ffa0b3c03f0f010596166844f1ca5058e93283a3017e3ef40608ffb1dda02cc1f883011ffe1a2c72980551a721a348d882e7251a3ff208ac44f1ff5042e02a86150079030677680c11ca60ca40ec867f237625b414c922a8213062c7b340c19dda0fc418482f5200632047fe40bf817e394c0608f67017602d480182f305fe0c147fe8ffb20020ad419d830900be401c7d480671dda0454194844112da111c085810908d21a4c20d8ff90d8a1ab2084c0c11ece02fc72980bb20060bfc7fd830520020bcc7fe82b500be3ea40338309200e0cec097820f035a3f6401091f70e021c148c281510e0e199c39286c114a60cc40b2816702c60d542f583ab0292486408482830419111e1948864818302fc72984471e820304801845186120fc2223c0bf1ca6111c227c30107e1111e059803f011a024490a80aa847708ec1f8c001200d02fe0a080b3004603144379003088e02fa16ac03f012902fe0118141018a400c1f882d51ffa02fc7a0886f00ae02cc05583a3007e1e047fd801518321b4a223c3bd01551106194937d12d910a61798ffc884f0ba47fe411d823a2b4a210c9df1581101e08a8fa887ef0ba472943f385c63ff21f8c0b3240221ba1f7cc7d18f618fa1b7c5d30cb2230a1b5c56d21190d261b5891883470dbc48a40198372068c00c42c985924f5a18bc0f102bd0b6618b8ca2849f10fc3ad8ad88197334c32f80cb0a720bdc667400b8416057a001c349098e1fc47c9800b0006093c16c43e3882a116a1ddcb6f16e649ec5bb43af8002493a1cec3a5075a3e5a1c0c8ef02b50a7614e8026809b01345ac437da02a0e9c7b44375868246d21b9c1fb0d9d0dc631e927486df26ac0a48b2c86d726bc0a48b3086c33364006860119b200340c9850106c213742b4803f09460334546837286c300fc2e684a3019a2a341aec28d0c850b4e05d80bd1c8109ee13d927a85030a342e693c882030da42f2843f07a22b6414093990f4a1e9c3d5872b0e2a1c0c68d83af08de007c08082d318490d4e1e8843f06d220621a8c3370e4647e20f3c78d21d6079a19bc33906461cfa197d191230a0eb41a385f123b106ee0dd8de2862f2e3460b431388ce24f2187c1f70e1508ee184823a8523170414842d59ffa0d1c80242d1828a1c742a8856e8397072c45e42bf887a44fc76740078ba6189432c8006855f44cc76742ab88da344c93d41879a3644f40c34293807e0242148c5cf27e10a1628c936c8503330c56c427ba372327a13cca6514c2295a0e4cb5b039109461ed8a2e83db177479d40ff81fe34ca0a9c6271a8904ae0c9860307ee029c9f28fe321e60f1c22a82ae820b10c40aa82a0805704146b8802a820b00ac1af802b1e5a04140a9802a820b00fc08281ed007e04aa0f6c0b3005600bc0f685170af200041908e9f21ae016c01686870d8a0d5c19c90cc83db00040158517012600bc05984370642311c2bc8e8320fe016c01686870d8a0d5c19c9078805700ac7d3800c805700fc000802a830b2ed451b402b805604169888092805702cc190800d0056076c0eb8813035606bc0d6810482970f74289402b81264d6c015812ba69e0f7495c402b801a189c0498605005619940a5800703b602cc088802f030a07b4095414b86e600ae049935b005504ae0ed80b3064204449e9812b020900ae0598093022200bc015814b03b604ac9e981b304a104ae07880eb0255052e049860d0f1e003429a84372572331c15d8334805700bc0598321012600ac0ed810503da39fc35c8f04820b3a0c35c8f068057003413c8105005605bc306800d0a6a024c3bf934f257216ac19b402b80563fa48f085071ca900ae017860d0f1e1cac3c680b30126044413d83fb210a39fc2838013005605d495c8e550cfe178c24986a1050228c41b58ecf029619b2140c60d0f1e1cac14a82351d9e27aa13dc3f10c1a1e5c381878f0f1a003429a8093269e05d495c8e55198e124c15d827b145e158c518427b888217b213cc0930c86095e9bd88c2846f0b0425592628343068499141ed85fa0c0c1424185986a47d46314177830a0b4426f4093807e024a04dd099098e403a049c0931bf6003411b809309d638ea049c00d012627342b5881310da38ea049c00d01263e44938928101364d9c411409b939a151c2a894051c75024e0068ac9139a095c04981771f224954145829b24e246fc21e809a82ef48d4304878d21d63e449388a33001a28c40f68a1a812705dc049825782ee273421786631f224bb42dd92be812710a404941e783ce46ba0bbc03f15c200040bb8297001a095c0bb826d02de28fc8f092b70ad628da12bc17704da05bc0068641052e) (q (ReplayFast.packedGroup 6 0x1ac488f86c90d060f9c1bf80ff1ca6038416a40ff800a0482072c0150fed03460a790030112118c00280e506fe03447b383a901fe50da068c08901ca02844c68ffb08c600144da8fbd1f5202ac0688e53002a015c01380318d061a9c0188eec81cb02847fd80d5000a3bb47ff80e51ece47fc729884905060e8c4da84071f7903967ff834101423fec0a79003000a0ea407486d28143053c801808908c6001408a8ffd014240047768fff01ca394c56082830d060e94353900508ee11ec7de40e581ca028608a8ffd01421c9413c8ffe814304547fe833b0142394c1498ffe8143045410280d501410a4e044846300b60a460bd835484f3053c801800523621a0494683a30726048472942059ffa09e41028e53029e11c4801420586fe3ff40a790030112118c0028393040909e61bf8ffd029e400c0448463000a0e8c102c3e701ff1cf48c280fe822b0fdc08a82e320010456776811502cf001456086870d8a013c044846302ce0d520a7c08907fe035420682d481ab0354776413585f6394a08ec2f72005035606a80890862049a06ac0d51ca6003c0888089000a3ea408e8f67136a2f4c09a814f200104d60aa800508ee40147ff84190f7904760028135040a11dc2409005200620243549187023a50f2102ce532002003c002814f818204561928ffe81ab035408a40e585f6400206ac0d500aa013c80080671ca50356088808908c6039480180d51ece053c18282f320023ff419d8440829f044423180051ca62b4c80084811f7a09e40a740d581ca400c044811108c6001406a9201200a08147298ad3200212047de8133084109e63638681158108161ff80fc81cb0aec044843102220f3c0728f67040a394c07e80d1131a02b41488398840b00144248ffe81cb03941d483a71ffa40147d48089003604442318005040a00f4344868f02a21a9c695814f1f7a055401f9208840b006c088832920020bbc23b8e5328723ef2072c01b02220394347803d064e3ffa072c00501c903fe9468ffe81832b040278ace80df01bc13c40a1805e0b52047c02f0db1022604480ff0142400c06a808f01823fec04480ff01fa394c00a8fff000a04447768ac1009e0c9c56740a187e2022407f80fd1ca603047fd8fff056e028400282ed1ffa0d047768ac1064e0a0c33e83a3074a1bfc8028edb063903fe7ff80a1000a3d9c1f8830305da0c1c8018ffd1ca60ea420d40e98e1e039688f89711f5103061d580a1811240040609003014211ac7de80e5019e0a4a072c0e51ff6030480180051ece00047768fff200e0c041738e5305323ff2050d001000a03a407f8f670142059e19c8ffe81ff033c3df40a181ca3fec060900301420ea407f8ffc8143059c7fe80a1026a3ea20bdc3251dd9059e07281599ff603fe17383f0814303048019001000a448c050867d01fe349c72940ff82ce03a607480fe814346148c882d70012028207fce531f7a3bb40028ac10d061a9c23d40e58182400c8008089000a03948028465067a03fc7de81591ece03f47298a5d0d0e1b14234873e82b3017c19e8465000a3ea440486b10d8a11a41aa40ff9f52039480280c12006400407f8f67074e0cf423280050272202435886cb0896047620c8ffe81ff022406780fd02b203fc72940e581ca3ef408e816781c2057208ec08901820aec0728fbd023a3d9c80080051ca603fc52e81590cfa46447d489710d360e8c1238394823b26d407e817a81cb0aec06090032002022423580e51ece03f4729830d224a10541a88ffe81fb034414940e581ca394c074c02f01120a4a072c09720020304801846b00be050404480050046297407e86830d4e053c08882d48183059406080e51f7a40040748e53000a3fec08e8eec8183400406084511ca50306102800502ce03047fd420581120b520b2c2fd07e103fe00280c182222b4c77640898182400c044900106fe0fc40b2847d1ff623c41028ffd061a0e4c07f8eec87270ea41c980d11ecd081600282f51ca6297434386c5040a0cdc7ff420588ca081223ec16507e20304801808920020c041738e531ffa11c6776800515821a0c353847107523d9c4da8fbd08d611ee0188fa888e30014238416581120fc40b28ffd074640041bf80051dda03fc7fd83011ca611c61418ffe81ff294c00d832901fd0596800837f000a0bd41738e531ff6005452e867f1ffe376c3528164872b056c9304393875202ac7b3423b924624a42758924831b13ac0c640c1872a3fec044900106fe00142278ffd056a11c411d8e53002a030452e423b87260e3c11d4471872a3fec234c3291dd9113e17883f08183466c33f408987563fec7ff82b706fe001422d9003018202240438eed00360c9c16187010d7646143438ac11ca60bbc4de8ffd17ae3d9a060c3ab1ffe11c422d88f120063fec0608005089e11a43b1847b1dda0c9c49083d7125111ee48f893a88e33fec15b837f000a0e8c776801b064e0b0c38086bb230a1a1c9468ac11ffa0bbc7294469889e2b241b2445b86060fc222cc3271dd9113e002845b1296401220dc2831dd90eae17c83f081830304166cffd041b0bb41f84165856e0b0a060c16520060dfc00280c11f7a0b1c7fd887511e20ad41bb8837040b116480240c182ca0304684820504190a661d482838f722b02106d003000a3fec43a88f106ee) (ReplayFast.packedGroup 6 0x1974216803f0c4a2254102800c80a700fc302849911da071414a817d00a5022e27a80012786022c10c85e1007e0034517828f153a2ab210cc03f085a12541e7860921f61e3c3c6876106ce08cc12887b0811700fc476800d153a022a106c03f103d08169798642839b36fc9e1408b851e022a0c6c03f102d062e20b910f10fd05ee1ec875482e320740008f2082cf2f9c5f24159968a222459e91a50ebe43ac1dd815902cb1dc45a5415997b209ec5ee415184b234ec6c6414f807e09fa0a6c0010c1104e601f86cc826b0a7c992412d8bc2181c3cb87030f1a43ac92e90ed268210fc3d0855f0aba499c23641218dca16c202ec13100b90476277858280d7127c03540ff803603fa08cc01319b60dca08ac00123d5032e0be80ca80671cac01941138ce20daa084c5fb0f39032e284865f0432032a077c8e513a601e450140e991f2024c46740e58a96093a06dc22d2712253206ac42f112d030684f8f851d1e3c3484c8299215102fe5f08f90814302841a1834b2175028685b83452185020e45b88c50aaa22f2040c2471d063c1c81a8017000901d6006928880cf01dc03a8a1c80cb2a740064055903a010e00090de80834f240c1403188561932011cb7b127e0f7c5d640178f2626da004c22b1882436a002c00902b200c47a080171ca60044002827700623d040209003070a005c7298fff056e00440114041889e002200bc00905ea0fc2004c00900ce394c0188f410022010c7ff8ffd000a21f2004c017022200247764017802e3ef40ab80171f7a010c0208ffd1ffe001406b841b1ca5010e00b8fbd0086056c7fe805520060e948028043002e3ef40208fff0682118c23b90010102394c06b806481033ffc0188f41000a004402d80270d0e1b141484065802e055c7de40558746005c7de818b0081010e1d180171f7a01047ff80311e82001408880431ca6004403280db00aa3ea404084750902401480081390832016c8a64081802e02fa032c3a3008202c41d180431ffa400c1d2900500ca394c088808127c23bb400b8fbd1ffe3ff415c8341000a0024560825f08be19f420a86510dfe447418f40819ffa400c1d2900502220e8c00b8fbd1dda00249af825e80cb005c7de804102aa02aa021c3a3002e3ef402080d7015501067fe80171f7a3d9c0208043075a0ea4802900301de1ff2021cf671ffe3ff4946800501d101067b38ffd1ffe00c47a080051ca6004402180412519010e72980431ece3ff41d183ad0752401480180171f7a11d40188f4100223ffc7fe800508b6400402d80270cfa1bfc76d8a9e80873ffc02184591ff5017e00f86d300831c3c389911f0d0e010471e40439ece010c8008ffd1dda04d47ff800505ee0a64801404382f63ffa00bc065002e04cc7ff80311e8200140408ffb003e010c02f830505d6394c7fe8057004e1a041ba405fa0063ffc0408ffb002e0d0c099804300be394c0188f41070a0adc00282ef106e3ff2021c043002e08347fe83a508b6400a021c0430106394c0188f4101023fec00f8fff002e0d0c00280270cfa1a0c8c286ab0da63ff4175900308ce3412041cfff01023fec15b801700623d0400282ef060a3ff45ff9002810304740408017026600c47a08467026a00443fb91cf0a3d02060188f4102263ea202fc05722c20392011c6a508b20b0a00bc0311e82017c80180171ff60e147ff80051dda0c9c09089fa802f019409a805700623d040088fef00be400c3fb867f23763bb408c803b0faa0a8c7fc8023002d01960328eec80bf017c802407f8e721f74373406580623d0408c800880bf01947fe8fff00623d040b2805f01020e8c1dc928d00fe3d9a02fc0311e8205947fd801f1ffe01947fe82b906820014231847308161034800805f064602841aa8e530e4a0c248d88705200e0cc416284b9094606344dd823a8103116c7fd8fff000a40041f883091ca6297433e86ff1db647e2032cfff00623d0400282e51ff6007c15b82eb2002017c19c82f31ca6297433e81511f52019409684b5231e340c0e68fee80ff448477d405580623d0403181088047008c72982fb0011008e2738009000a008c56091f50cfa076c8c294191ff22f448048fff07e60ae437e4017835e401a004c0311e82048403f900100aa00c47a08017000a3ffc192803d0d1a1a8c0408009000a00c47a080172002400c7ff83250182394c02a803d0d261b1419c835507a2020c213407f80fe394c800805500623d0400b8005053a03548fa407f85fe00268008ffb12da1a34351800515a6394c0188f41002e045480180090706053403f842912da1a3438291b10d120ca407f82b514a60cc416286670bd605c427482211a2105360188f41024301947d4400992da1a343518055002e111c0048080822b25b434686a300aa0e144148009088d03fe19d83290215035633f86a1052a01fa068c65f0a02442202ec05d0299028652e923b066d022619c8323079500c604480d5029e02847fd80d11ffa00c47b380ff200211a408a91ff02410456216898d073223c44da8487091e19741df40ff81a20b32018c0d51f5203fc0188e53007e4aa2018cfbd01423fec0a790030112118c002803101c903fe0508ffb01aa022407f900508ee400423481150243394c0b38eec822b03840b140ff9f52053c80180d50112118c00283a71012))))) (q (q (q (ReplayFast.packedGroup 6 0x6d40d0412b84e604aa0dac0a7035b43cc7ab419795aa06120c8c66b23b9012e0258d72831f1e1c5a8418b8946043a0becda9180505965908165155e4bcc0284165851e00fc40a414f829e07940f58d24829f33b40f08cf0809701a4637404583b601140258bd106860d1c0a782eb20ae41040f08f0e829f0d0c82c904503c23c42025c04506860d1c21c804a8143091c0a7404b93ba0bac050404586860cf47c78343067a43145e490c906860cf483982e5077a0d0c19e80450096037c0b284b909b242c480d80ad002a091c0c74165877a0b820b1c16320a2160484041638af615f48254159886207620a1c03306321d5c630411580f22c02028c11500a200ac132814313ca39144f34143805600340a182810201050e0068e4502860a045554143851e00fc516411591de024a028c8530063024c132803100b6485471682bb1df227c2018c03100a2003408a8b35161a1d9c27584ef168e089c5a841158062003413281151602279c0a18b0909de47ac3ca867502b2088ca024143822a00341138b0523c205bc13289e71c0e003208ac5dd0062014400682c11df204540a1816307ba45143c791510ec21cac036823702de08d465f881f044e28da0b1cb2d044e2cc20a1c4ef0ece47ac3c781c100e6205a08ac03100a20b0477c800d022a29fc5968ab10472089c16f8b3109de354c8df8143079e10e4945411585823be42ee800d0a361d9c1ee84ef228a1e3c3c691510ec21cac87586f7046e0e1c11a85af010604545418227150d045608a84431451045614f8647049a08242b08fb880630144015800d0126099457d8aef13ca016c57483dd228a00c4080caa9051e00fc51540318a6e00c4576843d03ce17348a5408d89de0832028c02b001a5174046805b0202014477c8b2c82030034080808d00b6517408a800d0b2e05643b384eb09de2d0a0acc00d094618145488b0903162c141a791e10a7e353208ac02b007e203c0158a770202023402d860509460034a2e802b0b2e2d9404985e30c121e3c3958ae915e64c9c576823f137d0236046826500562792046c00d28ba045401f808c822b00ac049826513fa283c77c82bb058248545804101801a00fc1328537269e00ac01f800d28ba14dc4f2808d9caa024c2758ef90ece0aec90a92b8810700fc512407598ee31b42bf8c7e80d715441a9405b810201d4714810101060b2c040811500b601ac0068b3c80b7023408a8e650f46040403a8081029e020c1f6837f00b601ae2eb842d02a60234732806a80b7118c1d1800d03aa22242b68b4507ca1cf438491850e4a41ec946907105ce0b8c174908d21023a14274805b06720d6a08dc03f021d04560808075007e020c1658081021210d44a14109a512024c6fa4101807e01d4040818126aa18dc06d9382818b4334789832521ad020e01f8cb306ee01d41f68c4a80eb031404193050c6e0ddca0f913b010236e403a40c5810626341f68081020203140eb8381050206b490240c581060314982410181064c1431e83fd03ad020e0808397085a020c29b81d703ea0e040d58c4482030b2c35f810f0bae020c0a9806b8a6e0204140852b0a5a01ac6ca864b0211020e080808d01020b2c15d83ed14e60ddc6df828b1b2a3d5c08a800d010504561bb85d70229020e00085f50bf6020c43988af02ca227208acb75007e08ba080d13b07da0204080803f1a6a01d2080c081056102367728081a05204040408e43022a046c30183770bae2dd4046938b086a03343ed85730f46250a046c1150bae04040408e430236180c1bb83ed16ea29cc0ac803f0f46023408793830a0e0d947c581ad266105662eb81010102390c08d860306ee2dd46df889b08ba058c7aa411b814e390c04081010c060ddc2eb819120522dd208ace430102040430183770bae045405381910235045672180810202180c1bb85d7022a046e250862f0ba1045616f81152716390c301810f26221e8c3ed81930a0e278a08ac1632706031631e81f4810308a40628001022a1d4c04693830c7a3e2c04081f4822b0914062c3810b92031470f85d7131a1e8c21682bb0c7e225429e811b087204042b98dbf000208b4114813b0fb600dc08a8158823710b46ff8c4e822b4fa4000925b252a152c45940c5845a08a408083770c6a0e041f58f5517a6120c23c8c890e36023412e8255063207d40f981af0189040629b81f50002075c040c1ab032e06b40d7808081b74c440464067857a0b4c03340c580020a1c34a90788133025400088111e95022e6378c710c7d021e17085030e4d019e70d80c51ec101964648067132601e44be4053887e0f4493d855105561e941a7876128120402021c053010e010c6e1800d00a6021c70880651f21021e006803f010e0f4c54e92a0810f00fc02180871b52014a043c999010e014c589808b02de09b2045d237092a00348f083af1c76351c9384087811609b404c803f010d026604583d30369022e0298da900870264021800c810f05f412d8295142d010e01f80530086021c1384043807e4d2c02184f30115010e01f8853079e0f5c2f0881724aa2cbc64882bb0085022e59583d71625014e0458053040a036c92984d308a5036e045820502364f0c21681cd001a077c98a8115162637c41ed80da83bf077c6fa420581164f0c0298205007e003454e8df0840b) (ReplayFast.packedGroup 6 0x75600b8d43036607460008d5a839b005c07580d301c63554645859519a106e608b85d70bb202540dc81cc822f000c00b8d5118362e4c01e85d70c72176463681cf022e00043d88d5b052a350c0d9830e822f045c0e7c63b025107362e985d5021106e600b82731a85045e00b85d50ba617646a182730211030e1e98068807b069c33f91bb002e00f463680c31aaa005c6568c6d18aa045c000896d1ab60bf46a4403d8166005c2ea85d70bb202540888c55001e25b401e8d4906420b3a0d3c017136e31520cecc07025e3032091c003024606740008dc6833b069c6b74123833a06e409181a70002066e00b8d5b19fe077469e41238372069c00b8123033a00046ad8d3d03f2066c67f80130e86146ca12857f0ae237520dcc19d002e066c0918d4319ea34a40dc87431af6146c2b841cb802e18e40fb419d833206740e2c0011af106de0008c3c8247141c00b8123000218e46bc819903ed048e0db80010006066c09184d109b2371c6ea81b919fe06646bc41b9802615fc0ff81e92849048e0cd81b7000212e42ea85d90a0e36b40c1812319fd066e000819a836f000400b85071ab506ae00b814f18aa31240ee8c50833730f40d38c1e824701643c5867d230a50d46dd404f809e00a2001c003024505f66138c2918221d2c60a404f802e01640278c548247005c2dd85d903de0d72010c123184e008460840038b6e06ac00182e302fa06cc0cc85d30b6616dc270819b168a15c40d7c6990d79066e0be8003033216cc0d985b705c6138400b85d7010206bc000856d1b5a36ec61e8d5b1a3a375436a834100b2489a0c3c5d50ba6176408440e998ea13046354003800205f400b863b0c66175c31c800305da0bac0518c3d1ab6373400a80e907de303c33e883b2322005c6ad80d31942066468e80e319ce1c8412380590166138c6c9812f03f6061c4b88cc4830f0e9c6e88dbb0ed630cc6ea40e980060bb405182eb1b9a175c1c28850800705f431d86330c72061c0cd83111b4200540db83ef0006328406f8199002e356c02c863b0baa174c2eb85d91a3a34f43cd824709ca049c07441b78bae03ac41d40039b5a06dc00181991a39000e05b80171ab60164680867d065e37448c880630006027c6ea89d71b2506de2db85b32671066e0d9817c830f05f40d98c3c82fb05f460f8d67030e06746bc82e31ad2066c25c84bd1af615c40d7c5b7035718e4296419b9ace0b8c6b480171a86016462c8daf1ad5061e0be8d67002e0be40e3417d82fa005c6a18c1f1af607fc00a81871af215f4a128c5903c234a20c3cc1f02fa067400282ed002e350c02c8d7b0f9e35a20bec017030e071c0be85b30b76350c60f8d69002a303c28383030cfa35cc8c2899d1aea275c1318d73183e005c6a180591ad620d41d183a90162323a0c3c19d02fa061c0ca84b9002e350c60f8d691ad600544c34187857618ec31c83350baa174c0c98d7918b235ac1938b6482fb005c2ea85d905da071c4e781d70305048e00a801319f5005e31c8001002e048c0be81f48247005c31c85b70a5a16ec1468001041e17542e985d9030635e46948c5919ea145c28381cb03ca20843ff88a31001005e31c85b70a5a16ec14680010ba6067c0db81b90356347461e8d3d18ce07d40e58017048e0032070cb870245035e06b82f5061203846478d691ae60ea4025417d835e35e20b2c3fb23cd05362eb82651401050e1ef8142829701dc0c3412d886204b20a1c43d028504b631591ec82370f5c09640bf8f4e3252040c11b010202fa08dc6050102046c040803f093a273208dc03f03a2042205fc1e30019020604080bf0236003401f81d5010205f402880bf023600fc0e292c482370a0400640bf878a13cc0be808100a200fc6f8408182fa046c04080bf04de35c49ff803f03d902fe040811b04de0f12040d2f3007e052c040803f2542052c01f814d0c8605f401f881707ba046c29a801d0f1e00cc46f816510d202fa0a6c11b029605f401f8535029a05bc1478ab107ba00743ca8675000237c43218037039e23ca0a6c01d0f1e1d8400085131be21324254414b807e079c428803f02fa144c08d80010ece37c400e87950cea000401f819b006d046e0a6838902fa00fc08d92f3254200dc0a581cc8237046c1c441ed8a2637c400092a10ece079a0e6c01d0f2a19d400092a11be2354c47982bb039a05bc1c681e785ba28aa0e6c01d0f1e1d8400081711e4226220bec03f039a10c40be41d99e6218220e6c03f039a27320eaca0b0305073601f8f9125e6024c27981de82a710c40a941c98a225162026c1c9009907062839328836b0e94654409b85b22c5404d8cb88197032c1c441ada59221e20cbc43d1561026e1ac809a830b018419e91c282b342ac2338fce829b13cc1c441318bde027437b87351bae4cfc1d8412b887605ea02ec13103fa45f402e40818c860b247c8401d810200740a685e102560a3c9798aac8257053400e85e1017f00fc5174081803a07b40a6401d803a00fc040934a803b000430680bf003a029c0c280010c1a0f3c0d640bf830a04ac0da865d08aa00fc0ac80be830b06d401f814d0bbe065c0da803f029a177c000860d0f5e2b940c241b5829a177c00091eb168e000430681c107c247ac0da8a9d18761f2c6d487ea838300048f58b0c836b000430683cf23d6)) (q (ReplayFast.packedGroup 6 0x35a41e183a51621008618181c48037000c007801b0c760d8c0ae815b019e04a200dc5b30b72008400d83c6804335d4647800f00420e9c1d68d7305d635a2010c011004202f462c8ac10cfa46444048cb08043000c0078011004202cc6b982eb05ee35a44458d668043174c2eb88811ae5004600785b30b7230e40088c07004230d41e383a700d2301400180130baa174c2eb836301c2307c0718c0d08ce2ecc1398050804330e40088c07027a003c00185d30bae008444080b305d60bdc6148c27075a0d1c369870f223e38f43168c048043004400dc00f05d647a2008c00f0022006c61a8303036d006e00185d70bb2004c1d1806901223012009c5d30bae0d8c36c4011983e30e4007863b0c66175c06f80d901a630d46068489180a119c0348b01074a0e1461482e3184d003e001801714e1000e010800f0006038c13985d50ba617640e781088007006c00b80031726003c059802d0d0a1bbc0108273002200f409185d50ba6176403880630112004c08481e90222084402381fb004a332a044c5d50b6e174c2eb85d910a2022459e8a3d16662a2494e86f30dea1b5c372922d1a362d140e08b1a8113175c42885d50bb202040288b3f0ef228d42ee8df880c7003c010827300c6061a038c63b0c660a82031c06d2891003e01e80030246003c68a80210036174c0008dc7036601c467e403b98060252007c03d0022160401080030036048c031800f002e2e4c014867f2376175c2ec803b19d6297c6268c6b0206044404a403b802e2e4c0458089005219fc8dd85d300e231a408f81ab0075022e014867f2376005c2eb85d9012a0444044814f007502262e98c4900e3028408c406383663474031867d136e319a031d18903661e24123831b1a79008600880170006006c5c9803d024616cc2dd85d70bb206fc0e38507004235bc002857f03f635ec044867d232201c46ba89d704c6024431d86330c72022c03180af108a0e8c0254071867a01c2031c0050b6616ec2e985d7191e099c03180b7013e246c6b180810561022600d89b718b101c63b28cb08043005c5c980b3005a1a14377816f002e2e4c2ea85d30bb200140fd821103b6008414a8a3d23c228d2010c5d91ca9004600b800300362e4c01e80110042003c01486850dde085a007c00f00263122008c0110366048c038807f80023472038c011002e000c00d8b93007a07ec01082130dd61a048e9802d0ff202cc03f40218bb24f1a008c0170006006c5c9803d024600140fd80110166085401640118bb2207c31d86330c72007c0458011052a13c200fc5d70bb2024200dc01b003e1764940401b80360084602801f000630c42ea86330ba6175c0828c1f01d6038c1398c35181a11ac5c58bdf00622fb200dc117184e000c618801b187e0cfc03880888037000c6188123022e309c00f8021180a175c2ec8095003630e460f85b30b76174c07f80f7186a0c5410d85070782275c0c140ff800630c408b8c27003e008460285d70bb202540888c2901fe300207bc123004230142eb8c1f002e0bc441d81c28113307c0108c05003e00f40918c15000630c403085d706ae1c9441d91d318220dcc03fc2470f11006e088833d18020ca400d810a8043176400f881f007a048c60a81fb000630c403085d700fe0f3c0108a6b01020224097833d01ee43bc09f829522c903de60f807f022e048c07b412f8bae007c2ec881f004229ac0408089183e01fc1e78117024619ec07bc001187a0bc40d9817c8113259c03c8ba2804301fc01080f1183d01fe00f8117184e16dc2e985d70c7230d41c2806917420e8c2968042804301b408b8c27000630c40108071864630b2010c01f000630c40918c15007a07ec606823d1872045c00b8021038e0c5413980df180e04bc3b48c3f0ed6308c1248a868043007c0018c310246305401e81fb181a08f461c863b0c66174c2eb8507004230a41788c3501ee123c1e08b8a8043007c0018c310246305401e81fb047a30e4030833b10ce01fc3928c230fa6275c61f401f822e309c01e8123182a07ec0018c3100c218ec2eb86390bb216042bf8c3d187e141c616832d06720c8c01080b300e2301400f8c0d0f3e30e44eb8c2300ba214403e8a2a803f045c6138071180a007c0108003186230b419182b7007a160461e8123182a307c0d980f101b2304461a8c0702c20e14031912a80e300840018117185a00f46188c27024630540fd8061183e03ac07180d3186a3034603846b025e0222010c0031862045c6138c2d06460adc19c86390c760cb401e8581187a141c0918c1503f6018460f81b300423044038819d180901c60b085d50ba6175c2ec82351482290c3d88a47148a0e1403880810322460452482a722b50676608803d024630542eb85d9012a04443a88c00830709ac3c44117802e18e408b81f30bb217540c141178246005c0e182fd05ce045c61a80170246304460a803d000618ec2d986330ba6175c31c85b903ee30040f588870e6227fc1b9848f0746091c195864e822f048c00b81c305ce30a417e81bf000630c419d8c35007a048c60a81fb00c230b415c811700d2335c60291b101c6034c0ce91b4822f30d431d86330b720e8c1d483a5180e30e406c848f129d00f600180171aa2306c5c981a70d061a9c31c85d9007a045c0dc81111a8607340ea81f704d1) (ReplayFast.packedGroup 6 0x4c0078003002e17542e985d70c721764008891b07aa295c5ca81bd19fe05cc0f880ee804b000400780290005007e0078025007a011400f8003001e0694009863b0b6e16cc31985d30c720fbc63c830505e60bfc02480e9168900f600180f30079011600781bd000500960078003037a004400f8639002e07dc0088013001e000c31d85d50b6e18cc2e985d707de009439889ff034a1dec0e08a14804b005c6348c6d03d6041a009c0010006003c00980ed008a06f401285d70102374402780591b9a011c1798d931b5a05448f48ca1075a2c7202cc5d7010218ec31983cf090a0682027c5d70102000c2d985b9060a0bbc6e683c310ed011600780130a8e011433d90ef0002011e09f80030362005c0de81a51b9a356c67f8d1d060a07f46e3818522ea1fb43678ca1048e1132022c025001e000c00980ed0a8e00048f587950cea01140078003002606c407680170c7207dc0a64045879e000c2ea85b30ba6175c2dc8c53069a0d8c17783c3043604744a040258a8e10e4012800124b5009600b8639001e000c00981b103e203b42eb8025000201140de819a808b020447383e1140900960078003004a06f40164025801e000c00980ed0ff9004e2eb80810a8e18ec2ec801308720094036800124b60044092871c805306f46e64025802610e42eb8081001e151c001863b0c6618e40128047005231e4022800107de496c183848f034101160078047005200940228002808f00940078003008e03740739242808f004c001800f0c7618cc2eb8639008e06f4026c00101fa0fba012c00f0006175c2ec80f30612024431986390c760092023c00f000616cc2dd884715c61e22009c0130c76049a01ec0e718f1006e03681248027004c00780030b6616e4014801b060e0c1417783c3007a00046e88dcd1b5a0e94034404581ba490a01ec0030ba6175c0478c788037003c0148013000618ec3198639003603cc18480250bae1764000923d00432c0446688168037003c01480130bae02042a380170bb2006c010803d1aaa337c6e58dc100c20cf49198b01102e1edc03e89cb00ba43ba01ec5d7070a03e458040218052000c0178c79000618ec2d986330ba6175c31c85b90db20f0c00082f507dd006e2eb801b01f22c0401080c318e500a600185d70bb2039c04a40218bae000c2d985d30b720ba41e1808e8037000c6ce83010059004e001863b0c66122c1828488801f000c00b85d30bae350c007801b1af2004c18282f305fe35bc6b48d6700c2160401784130746294c8d8872510ce0ca462c4013800600bc6b985d30bae1764009401b8006174c2eb85d9061235cc00880138db20e8c048804a802300bc001400f801e35bc2a380030c7618cc2e980011af20bd418483011ad2123c6b984851ace035c21c80111236320462c4011800635cc2d985d70b72020492d887712720f3407e804a801f000c18381c48007000c28b8003002e003c2ea85d9019a070a007c003001e0d8c00894610036004c001800f06c600442db845702d2065200dc003001e0d8c008863b09f9004e001800f06c6004431d84fd0006145c1af801b0022005c31d85bb0ba6175c2ec85b901022f0c009816508ae0a346db8c0302fd004e31d80110026000a00dc0030a2e06dc007803d0036003c176801703a1006e00a863b0022000c0078363002e18e431982ed0b36008402c801b0051008632884fc80371a143778059001e0bb400d8045000615e40108212808b07f40fc8d2c8043005c176800103360664827401b80fe00540018579002e17542ec84f103b6501a009c5b906c6253a008c01b0022003c0018013060600840008dd08043005c17b82eb079e15e42e985d7004222041d191e9012e018c0228d491a96005415a834705ae1c4c343804e808b01141a380471afe1b4c3378c12808f0d1c02c813f03fa4a1a022c0591b32360c609813f03fa1a045fa80452369008618182f705d602cc06f80eb000218ec31986391b5a368465083ef068e0eb402f40138026000c01082bb196d00862dc85b300260f0c2eb8003001e0d8c2e98001076a367417c8dcc8027003c0018021002600f414d85b30b720f1c00b86390c660bb42cd854706be0d8c2ea85d30bae00046e68dd11942038402683a705822e0c04090f10d85004e2d985b900420f1c00782e300060d7c1b1801b002217542e985d7008e01bc6498d7f1b160e9c0708013009a0b041398051170501be2d985b900420f1c00180170c7218cc00782ed0b360b8c00d801100de325c6a48d9d00b202f400984e304e634dc686406f8006003c00882e305da0084023813f0c6616cc31885b9078e0d7c1b180170baa174c2eb8015000237346508d5b074e02f4070804d00b207f41608027170a2c0433e84430e0d011e2d985b9078e175c1b18579002e174c2ec8d571b96367c6c781fd00de0a545fa40218006005c00782e306c6006c008857900c600846ab8d9f1b1e304c34286ef0e72011c671406384b22702010c003001e004400d83630042000c00782ed06c6006c0008ce7008f03640ae402185da008401ec00101450086010802d80023732010c63b0c66175c31c85d908ce200c5808817022201f4010802580020fba010c5d70bb2034c04a401b801e000c6ba801b19aa0d8c0108d7308ce009417681c4804b35cc6ba85b30b72))) (q (q (ReplayFast.packedGroup 6 0x4cd4001408984ea000a03dc14500f501662a88058810b17942f38b1481030f8c02082db051101fe287800280fb045440b407b807e057c1a480951e5d01e67be908b074e421a03ad08708ce422a039c95312c610fc58a405f80be4f7c4ab405f888a017a038cb15154210fc552406f87b20f54580405f887a24f202dc03f00be000c21a80630c6e186c2e0805b221501a61ec843b1fa50186282800280bf10d44e6405b80be000c28c8003085a09f413a86370026186c2e1806105c60bec000800302da057c15880af0512016a030c0030c6e186c2f988b103620dc202fc00300260e6431b806100be018c30d85f306e245aa031c519000501860018637226d017e00181b10366186c2f9916a80b7019c0d480c080b3179c6978dd280ab152c09a8197266501461ea82af1315010e1b485e70cd900ae21c8042802700fc015805b002500ae0158d170c6e4d52015c5f5005600fc028818101b5014609d8002809b0db40954047882a1182021c41f10a9010621588548077109442a403986f6215201ad39302b900ae28c8422803f12541c390e30e5a087405f401da1520ea47c2401b803a007c00d8252803f12f41ce401d836a094c1d390be80370df41d384bf2179006600c803f269600fc0d6810e8033103c1e2400380062182009c00325a5003e00183e8801b0de442a4003871213cc42c83890026172c9e4800d000200743c78761000609b40b78f210026173c14689268007003400e87970e061e3c3b080010006004c1bc885506ee0e2421a801b003e000c0098389086a04a41c7816f03de083c0068a9d0b9e316c015853d00360ddc021801d0f2a19d43c787610002003c00c91630072161c01b40198026173c001816f18b60e2400d881d0026173c00183890036003400e837910aa0ddc00c402b871200ac0b781f48057003400e800300260de442a83770712006c21a87970e061e3c3b08001003f3c8425682bb01ea05c4403806d1842010c00f4019851e2624429801927120aa45a6401f90a62cbc21d80468037172c9e4400d8026172c1c493c9001900662618ab68027000c1c4801304da016c21a803f001e00040fa81ef151a04a498e8537041e036c0068043003a2a743ca80370cea4a142c38547069a3e741ff80c505ce0062009c03f0712128c0b780130002010401a849109521b5c3ca801d03b1004e01f80030002003400e878f0ec212b479081710576201c0368297073e26b2007c055003e003c009800d003a08b43c8801b00be4bcc57d401b803e2bd4009c00f071214dc2bc8003002633a42044013953a0142007c00f0006007c1c4805b002614f41b0800115f62bac57991eb0f1a43ac00d865502362bba00dc6270c522bd442a84452835004e00f8af6801f000c00f803f14562bdc16e83890946231c0094003801e0e24006828100aa003c00683890502003c04980510102000c42882c1003635dc147803b0c121e3c03d806d007e2fec3d8401b81260e2400680510c4e0134147808c80072144007809307120034028802b1aee04e400d8085000605549ea402b801e024c1c4800d00a2189c02686108037003c0498389001a01441608627009a10c404093e9006e177427786091aee1e3c09c807b02aa006a007c081071200ac02c800e80ab007c080400f803e00ac00e885100aa1e4401f81e7045a2bd457b800f00bf177405f4055803a1e3c3b080010fc6169402a400f810200ac4288001003e128c5a88afb1aa635dc101800f1239016629b840880ab00743c78001058201cc01f8054805700fc02c401f8056007c02f823104e1017e21b81290712007c015801d0f1e00040368179100d017603c8850803f00fc015801d0f1e1d8400f817102de357c1c4405983160e2200fc389007e128c00f810f0419007e00f803d0101007e2bc801e809f107442a403181722bea007c245001e00c454e8da2801f003c018c03f009e0554018913b010201642e692bf1be10166027800d02aa00c49e492c4809f44ec8af8059009e0f74950913b0102494a02cc1552276457c04092530a25013e89d80810002457c0a091ad0872029c30183fb17b6215421e8a9d27d1000e0018152809b000c8de404b800622fa024c5ef10e1011e97a846e807b0b1c219803d0669011601f8512807b00fc2a1934a807717742f18a8a805b17dc30e4029a0de0e74844402586d204848aa401f8a6a102200bc00301a9004e979800e802300fc533400f8126077a001c5b90c72175c31985b30c76000c00883cf00260c1c177801f0006004c183800f05de4b3c00b86390c66166c01780110ba6175c10d87f3035e06946bd8d430afa35e2009c003005e18ec2eb85d90076000c017800f002e174c2eb86330c72167c00880130746086c52f80748027000c0098011079e003c00b863b0c6618e4034804b18fe31cc03a81b1034a06f46348c6b094a0fba009c00306020ba400883cf0c7616cc31985d70c7216e4009801f87460f24034804c8027000c0178301001e0ba496780170c7218cc2cd82fb0022174c2eb821b0fe606bc0d281631af10046008802d000607140d8800305e60bfc00780011baa000c6d68da119fe06943a58d1c8023000c1848003037a35ca007c003001e06c400180110612003c079801f0026174c2eb85d90002072c0cd80ee8023007c01280690002) (ReplayFast.packedGroup 6 0x3b42b689b501ea151414681ef0332006a02fc0f902b9002e030800a804b3b6c69f4021800a022401f80210f7e205c5888b2b165e29fc24a80248017001400580f1007e03cc98883168017001405080c101aa03340054059819a144a029c0a1000900b606686370252056a014c34f155100260048a2a80470224002402181ba02fc580400580be0012004c34f14750016046800501be008c004819300c204dc01180c3000a09841318dfd0155002600280d9000a037c01181030c6e008409380088043008c0af820b0205002601180c3022e001405f8009007e025403d802909d200840318f4a8043001405f80230186045c01f807b0012025401484e902be1c7401080631f89008601f80210046091c42885f900a650ba014c15f007e15bc014400980b2032c002803f017e002403d802300fe00b400280bf007e18dc6014009800a02fc004885300b2032c431806b00e621441a9854b169101ce00280bf0046091c01f87b1122a21442a880531a6101c61a7934480132cd402c80cb00fe01ac0048001022501ae5058059962601ac00280bf0046030c08b8b3708722cfc0118247007e016459d93410f4a1cac51a8071125e014c68d4071a21a2142035c06b167e10fc59540599602254403e805917bd01ae0318023166e01ac83680c3022e422425e8575211501ae002802305e20bac172802d20ee023c83486350c6e0c8c1968af08047001406c800501be02b40468023000a037c05f807f007e02449e880988047001406f8119004500a60d18f2e8047023403880290c82008c01f807300d6214c428809d00ea19cc990843f02961cec0418f7912fe0a6c0404075902e2cb45958493004901ae04680710052008c03a8853150e2a0c53f806b10a101d60388029011a00fc4298a7f10a2286c1a982950a8e02944ea4073811a01c4011802911fa00fc3d8800500c602141e7821f00e6244c48a8493017a214c488885106d24d4490c82c1257a14ec4844073922a2464489864109d215442ba908c80e302fc0024029805204644294029800a00a402f80df123900a6014805f151500a6011802900bf018c0774029807e00145a38a3f167e124c01280bf10a1008e03080ef10c601c402f8005017e046401480d1007e21440118853150e4c8451d4023800a02fc428811910a60d4c2a38369087e052c2a58023069a0bac0bd8115093e2a12011c00502320184077808f0af6008c84489911b0237a2038c05f0052030403080b90c6e18d4038834d066501c600280df02320184077808f05d624740688005079e214c48c80e5049e245c2a3849f0229017e03080ef000a00fc04680d10052046406f80bf00e2023c0ae8305018202e402f820b03a5017e00283cf123a2144429891312120b0402f407180e20d3c484834f14562bec53b885326422142038ca3b16a22a1c42988512642246202fcc8d16cd00a6046803f102e4954046800501be0304030820b0171008e00280d900c2377c429400982ce15445f540058012008c8418063210a01d4080808d023203fc08880fd0aea02bc0ca90871eee001425f8b1500e202740394023811a046407e845e801303f4046811908be03fc08c82e101fa0464046810100c6035c31b80b70b8201d408880ff021a00a402f80af06fe0024011405f86fe01bc1ef8b108047017c7bc906d0752027c011405f80be013a03ac101023203849fa402980c6133403180b70b82035c31b8101011a0464004808f01c203f40148afd0732000422f80b105f63f148448e0b24c20c4a014c85100c602dc2e080d70c6e040404681190012023c07e839908be0b8c0588001005100be21c8445007603342444009823204041a680e1021a04440468063005e01e4004891100ea2cac2748b3080eb02bc07d400981fa04440808063069a01e407480e101fe00242ba8195000a12fc03a8fc681d303f4046845e80f303f40468101069a00bc057845f022203fc07e8b43162a03a42ba807881d30d340178063011a038407f811101d215ec07d40e9869a257c4a9857b0011038603180e102ba02dc07480fd020a02dc2e192be82470654170801a821b01fc05b85c3051a01fc05b85bf03920f1200dc2ad0035026e9e68a3e8037026c086885300364092090c01305c102ee86a80bb1f29000e9c98002805b00b4001411f8262000a08ec12d0005032e06580028227044c00140d181a2000a08dc36f000500d601a8002800f001c0014119850a000a08bd147000504561c580028223100c001410f99c2000a085c243000504269aa8002820f24b400140a5814a000a082c4b10005040e66e80028203466400140ffa5ee000a07ec763000503e69ca800281ef0fd400140f5a7b6000a079d397000503be338800281db05b400140eba226000a074c4bb0005039e1db800281c3188c00140df8822000a06ec40b000503661fc800281af442c00140d58c36000a069c6170005033e32c8002819b198400140c58c26000a061c5f7000503062f98002817f101400140bd8cbe000a05cc61d000502de3108002814f186400140a38802000a050c27d000501960208128804f1ec403b88f700c9003e01385a9001d027e4a28b150efa252204bc041024d024e31b804e805f000c28c8285082200bc44688b0811f000c28c800120fd02360c48002810f000c00980868117)) (q (ReplayFast.packedGroup 6 0x1e059815d000d0026003800500da00b407340078002001400480f7000e018451640078012039c07b8817001a0014036800327aa0004059871d001e17a40038648801300140018011102e0024000806100de292a004c00110a228fc0048852802300341238005000603cc06e8011000202cc38e8a2d004e0b4403b8981005e0f548164011800a01b4605400d8046286a004c73b016a3462003c439087a001a002c001000600141c48023007e003440e801301ee00240089365002e288450e8a1f26ea339200bc001002603dc01f8023000a000c1c4800d103a00240089365002e29545258ce50f4e1be472e8dd7259a289a00bc01301ee00fc011800500060e24006881d001200449b2801707aa02746e9872921d61bdc39a8647049609042a3817714d1005e00980f710a500465368a2314c6000404e8a5906d20f542f780cd1ba649c49f4872f0e521ccc08e804b0dc21bdc39a86b70a8229246eb824b04820ec406380c9002208941a3813300ae051c8b882010a9e4d82004c81d147e033404d80170c56006c9b28a3b1436214c51583d500a20da401d8895001228d200ac0230029006e0008850802b0a6c145809a802700fc0599311000202cc01180a902ba001401f8817012a28b41ef800f1e723c5c06c800a801f05244bf400d871214dc0018408801700fc0118a1b013a214a004c2c1003d0016002802310490016002800310c500160008851000a1ca46e9885301ee00241ef8856801300044288dd310a63b3c07b80030212001c31b84fc800f00e40498108800b00042f48851043e1bdc39a8005000e03dc4298043013a375c024836928560ec415382a502d60ecc3598449098a031c064805722e1001e118934b0002214442b932110a60a3c00290eb0bd208c40038f91006e002451c800b028600a415f400b80720104027843924f619141038ab4801343ac02a93330072010421c804e800f000c9294005800221441ea83df10a603dc42b4003819e03b41e780e7000a002400680030002087c429885122aa0da400540038002000c011803f10a621445438a7f221a1cac3ab817524d6001c0208a770056487a006c023007e286c000803f0006205c0068009000a03b406780e7079e214c428809d1ba61ccc35b80c70282052404b897e801b00040068009007e01b40028065145a01dc4bf400d80020174004c0ed01be1ed2002c03f01da037c00487b1000a1d3c01f800704d1002600280ed019e039c1e780010006008c01f885310a20db4004881714fe4b6c10f800b823e1ca2004c00106da2144011803f019e10ec0048a1b25b60a3c3958a6f0eae046c8a789908013000421d8851226245e46e7873712fe00cc12b8656800b000407680df0046033c0738003007e001448c885310a228ec54392791661001600080ed01be008c06780e7079e00fc002885310a20db400487b111fa17bc10f800b04d100264298003004600fc004800106da2144001802325b61ca439587350eae003465a8a7f043e047a006c023000629dc8988aee8017227ca2c82bb1711001607680df0046033c0738003007e00143d88009902e214c50d80090099001600080ed079e033c07380df0016008c001803f10a62144006891114fe01d40028020801b0004428843b001a24248bc8a76801b0b04038400b80062cac005843b1625002e01f8a35000221440118853122645e45404005819e039c0018024800302fc006806301aa170c146808b0046002c23183810016118c009845f0002002c23180131156214a000c0bf00160ab40098001016602b427b8fc9006206ea000c00b055a00d405f805b08c6004c1bf8fc9214e3f340188e8d00ae000417c83a1211e001400a801d001d0006000801a806302fc02d800d060e0bec9d880d480370564854400b801608e4018801b01460034009806301aa043c2e080051f3a000417d8067006900c60058239014610b4018403580a606a2005c0130016214a018c00d008e00d41cc401d817e004c00e82ed08be0b6200ec0bf00b6003406a85c107320b8c000801c8017002c0188044803b007484c4031855a00c401e800105f2028c009810f2132001400e403d8146003467780358b82018c06a403181460034043400b8062011403180a30016048401a830a8063006c0c6929f00370034216921c801b008c03c806b00a6017c039801b002602b401f803d001a033406783e3017a017c02c82ad1f9206a44298031013601a421d828f017629bc1a7818e801b18dc00682b280f3014c02f803f0c6e033491180db073501ae039805300be006c0098023015a01ac06780cd08be0b8c17d80010562019c03c828b035101e616c90ab1f9e0c4c8544073819a017c31b83a100a600fc06d406187be01f2023c0530037006c01a93d102bd00d600d805b0736170403180f88037004c00582e100c20e4400d82fb006a01cc023810702b9011e009804680e7016c1594005a85a0012035c0d300090186071800480bf029c002401b800a038c00d806301d6017a00dc005007a042c0098061033e018c00280e3006a26d400585a115ae017c60485c301864afc00d4061800a00f4814810b002626d4071800b00c603b42d08ad700be030c062806106c6057c49885770245018600280e3007a017c06185c315ae042c009815d000a038c0ab80050016) (q (ReplayFast.packedGroup 1 0x14c3da803f0002000c02e80048007001c0018014800f0024003800110a20f5442940078006003412382b1000e0374059800d048e0024057800b1f01) (ReplayFast.packedGroup 0 0x1900c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32676 : (runProg 6 (evenMask 217) (s32676,get4 s32676 0) p32676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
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
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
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
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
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
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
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
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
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
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h69 h84 h96 h100
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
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
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R (R u69 (R Z3922 u32 32) 69) u96 96)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have good : Claims4 f s32676 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u69 Z4240 69),(R Z7592 u28 28),(R u1 Z5 1)⟩,⟨(R u7 Z1141 7),Z5270,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2280,(R Z5954 u70 70),Z2280,Z2280⟩,⟨(R u121 Z3059 121),Z6745,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z462,(R u69 Z4576 69),(R Z7762 u28 28),Z462⟩,⟨Z1447,(R (R Z5437 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2498,(R Z6172 u77 77),Z2498,Z2498⟩,⟨Z3353,(R Z6845 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z602,(R (R Z4813 u32 32) u96 96),Z602,Z602⟩,⟨(R u100 Z1860 100),(R (R Z5610 u32 32) u96 96),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u84 Z2699 84),Z6400,(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3632,(R (R (R Z6995 u28 28) u70 70) u101 101),Z3632,Z3632⟩⟩,⟨⟨Z908,Z4943,Z908,Z908⟩,⟨Z2138,Z5758,Z2138,Z2138⟩,⟨Z2897,Z6572,Z2897,Z2897⟩,⟨Z3829,Z7261,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u69 Z4308 69),Z7628,(R u1 Z45 1)⟩,⟨(R u57 Z1244 57),Z5324,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z5992 u28 28),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3121,(R (R Z6767 u77 77) u85 85),Z3121,Z3121⟩⟩,⟨⟨(R Z515 u3 3),(R u69 Z4652 69),Z7787,(R Z515 u3 3)⟩,⟨Z1568,Z5489,Z1568,Z1568⟩,⟨(R (R Z2556 u81 81) u97 97),Z6226,(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,⟨Z3413,Z6882,Z3413,Z3413⟩⟩,⟨⟨Z691,Z4852,Z691,Z691⟩,⟨Z1924,(R (R Z5626 u32 32) u96 96),Z1924,Z1924⟩,⟨(R (R Z2740 u54 54) u61 61),Z6446,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3689,(R Z7059 u77 77),Z3689,Z3689⟩⟩,⟨⟨(R u84 Z1002 84),(R (R Z4981 u32 32) u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2188,Z5786,Z2188,Z2188⟩,⟨Z2929,Z6622,Z2929,Z2929⟩,⟨Z3880,(R (R Z7301 u77 77) u101 101),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),(R u69 Z4396 69),(R (R Z7667 u85 85) u101 101),(R u7 Z304 7)⟩,⟨(R Z1337 u94 94),Z5363,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2408,Z6028,Z2408,Z2408⟩,⟨Z3211,Z6791,Z3211,Z3211⟩⟩,⟨⟨Z559,(R u69 Z4724 69),Z7830,Z559⟩,⟨Z1729,Z5537,Z1729,Z1729⟩,⟨Z2623,(R Z6280 u77 77),Z2623,Z2623⟩,⟨Z3447,(R Z6899 u70 70),Z3447,Z3447⟩⟩,⟨⟨Z758,Z4871,Z758,Z758⟩,⟨(R u7 Z1990 7),(R (R Z5643 u32 32) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2816 126),(R Z6492 u85 85),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3729,(R Z7097 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u84 Z1018 84),Z5023,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2233,Z5814,Z2233,Z2233⟩,⟨(R u121 Z2956 121),Z6674,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R u69 Z4028 69),(R Z7444 u28 28),(R u69 Z4028 69),(R u69 Z4028 69)⟩⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R u69 (R Z4464 u32 32) 69) u96 96),(R Z7739 u28 28),(R u7 Z344 7)⟩,⟨Z1388,Z5388,Z1388,Z1388⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6084 u70 70),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R u126 Z3302 126),Z6817,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z583,Z4775,Z583,Z583⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z5578,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨Z2663,Z6336,Z2663,Z2663⟩,⟨Z3522,(R Z6939 u70 70),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z814 1),Z4896,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2070,Z5731,Z2070,Z2070⟩,⟨Z2848,Z6532,Z2848,Z2848⟩,⟨Z3776,Z7200,Z3776,Z3776⟩⟩,⟨⟨Z1079,Z5231,Z1079,Z1079⟩,⟨Z2258,Z5841,Z2258,Z2258⟩,⟨(R u57 Z3021 57),(R Z6718 u70 70),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R u69 Z4100 69),Z7513,(R u69 Z4100 69),(R u69 Z4100 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u69 Z4256 69),(R Z7596 u28 28),(R u1 Z16 1)⟩,⟨(R u7 Z1148 7),Z5283,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2284,Z5964,Z2284,Z2284⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6753,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z482,(R u69 Z4600 69),(R Z7766 u28 28),Z482⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z5441 u32 32) u96 96),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2503,(R Z6188 u85 85),Z2503,Z2503⟩,⟨Z3372,(R Z6850 u101 101),Z3372,Z3372⟩⟩,⟨⟨(R Z620 u5 5),(R (R Z4827 u32 32) u96 96),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u100 Z1864 100),(R (R Z5614 u32 32) u96 96),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2703,(R Z6412 u28 28),Z2703,Z2703⟩,⟨Z3642,(R Z7005 u70 70),Z3642,Z3642⟩⟩,⟨⟨Z935,Z4948,Z935,Z935⟩,⟨(R (R Z2159 u46 46) u58 58),Z5769,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2910,Z6584,Z2910,Z2910⟩,⟨Z3840,Z7267,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R u69 Z4340 69),(R Z7634 u85 85),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R u121 Z1265 121),Z5331,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2382 126),Z6002,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6772 u77 77),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R u69 Z4668 69),Z7792,(R (R (R Z540 u67 67) u73 73) u79 79)⟩,⟨Z1592,(R (R Z5510 u32 32) u96 96),Z1592,Z1592⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6244 u77 77),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3424,(R Z6887 u70 70),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z703 u70 70) u77 77) u94 94),Z4857,(R (R (R Z703 u70 70) u77 77) u94 94),(R (R (R Z703 u70 70) u77 77) u94 94)⟩,⟨Z1937,(R (R Z5631 u32 32) u96 96),Z1937,Z1937⟩,⟨(R Z2766 u101 101),(R (R Z6454 u28 28) u85 85),(R Z2766 u101 101),(R Z2766 u101 101)⟩,⟨Z3707,(R Z7067 u77 77),Z3707,Z3707⟩⟩,⟨⟨(R u84 Z1006 84),(R (R Z4985 u32 32) u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2198,Z5793,Z2198,Z2198⟩,⟨(R u57 Z2941 57),Z6640,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3884,(R (R Z7322 u28 28) u77 77),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),(R u69 Z4412 69),(R (R Z7691 u28 28) u101 101),(R u7 Z315 7)⟩,⟨Z1358,Z5372,Z1358,Z1358⟩,⟨Z2418,(R Z6046 u70 70),Z2418,Z2418⟩,⟨(R (R Z3234 u61 61) u64 64),Z6799,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z570 u28 28),Z4736,(R Z7836 u101 101),(R Z570 u28 28)⟩,⟨(R u100 Z1750 100),Z5551,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2634,(R Z6292 u77 77),Z2634,Z2634⟩,⟨Z3472,(R Z6912 u70 70),Z3472,Z3472⟩⟩,⟨⟨Z771,Z4875,Z771,Z771⟩,⟨(R u7 Z1996 7),(R (R Z5647 u32 32) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2826,Z6502,Z2826,Z2826⟩,⟨Z3738,(R Z7134 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u84 Z1022 84),Z5038,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2239,Z5819,Z2239,Z2239⟩,⟨(R u121 Z2960 121),Z6688,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R u69 Z4044 69),Z7456,(R u69 Z4044 69),(R u69 Z4044 69)⟩⟩⟩,⟨⟨⟨(R u1 Z404 1),(R u69 Z4528 69),(R Z7745 u28 28),(R u1 Z404 1)⟩,⟨Z1392,Z5409,Z1392,Z1392⟩,⟨Z2463,Z6114,Z2463,Z2463⟩,⟨Z3318,(R Z6822 u85 85),Z3318,Z3318⟩⟩,⟨⟨Z587,Z4784,Z587,Z587⟩,⟨(R u100 Z1848 100),(R (R Z5598 u32 32) u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2667,Z6348,Z2667,Z2667⟩,⟨Z3546,(R Z6955 u70 70),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z823 1),Z4903,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2086 57),Z5741,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2856,(R Z6542 u28 28),Z2856,Z2856⟩,⟨Z3786,Z7220,Z3786,Z3786⟩⟩,⟨⟨(R u30 Z1087 30),(R (R Z5238 u32 32) u96 96),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2266 u36 36),Z5846,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u57 Z3031 57),(R Z6724 u70 70),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R u69 Z4116 69),(R Z7529 u28 28),(R u69 Z4116 69),(R u69 Z4116 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u69 Z4276 69),Z7604,(R u1 Z37 1)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5296,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u100 Z2288 100),Z5974,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3103,Z6757,Z3103,Z3103⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R u69 Z4620 69),Z7774,(R (R Z490 u66 66) u73 73)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5468,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2507,(R Z6196 u28 28),Z2507,Z2507⟩,⟨Z3378,Z6855,Z3378,Z3378⟩⟩,⟨⟨Z652,(R (R Z4831 u32 32) u96 96),Z652,Z652⟩,⟨(R u100 Z1868 100),(R (R Z5618 u32 32) u96 96),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6424,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩,⟨Z3649,(R (R Z7023 u70 70) u101 101),Z3649,Z3649⟩⟩,⟨⟨(R Z943 u3 3),(R (R Z4953 u32 32) u96 96),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z2171,Z5774,Z2171,Z2171⟩,⟨Z2916,Z6592,Z2916,Z2916⟩,⟨Z3860,(R Z7279 u101 101),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z261,(R u69 Z4360 69),(R (R (R Z7646 u28 28) u85 85) u101 101),Z261⟩,⟨Z1288,(R (R Z5344 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u126 Z2390 126),Z6010,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3198 126),Z6780,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),(R u69 Z4692 69),(R Z7803 u101 101),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R Z5514 u32 32) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2608,(R (R Z6254 u28 28) u77 77),Z2608,Z2608⟩,⟨Z3430,(R (R Z6891 u28 28) u70 70),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z713 7),Z4863,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1973 u70 70) u101 101),(R (R Z5635 u32 32) u96 96),(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨(R u126 Z2800 126),(R Z6464 u85 85),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3713,Z7073,Z3713,Z3713⟩⟩,⟨⟨(R u84 Z1010 84),(R (R Z4989 u32 32) u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2212,Z5799,Z2212,Z2212⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6650,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R u69 Z3988 69),(R Z7331 u77 77),(R u69 Z3988 69),(R u69 Z3988 69)⟩⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R u69 (R Z4432 u32 32) 69) u96 96),(R Z7696 u28 28),(R u7 Z336 7)⟩,⟨(R Z1365 u28 28),Z5377,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2428,(R (R Z6054 u70 70) u85 85),Z2428,Z2428⟩,⟨Z3257,Z6807,Z3257,Z3257⟩⟩,⟨⟨Z574,Z4746,(R Z7841 u101 101),Z574⟩,⟨Z1765,Z5561,Z1765,Z1765⟩,⟨Z2649,Z6306,Z2649,Z2649⟩,⟨Z3500,(R (R (R Z6920 u70 70) u77 77) u85 85),Z3500,Z3500⟩⟩,⟨⟨(R Z782 u32 32),Z4883,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z2046,(R (R Z5651 u32 32) u96 96),Z2046,Z2046⟩,⟨Z2830,Z6514,Z2830,Z2830⟩,⟨Z3756,Z7147,Z3756,Z3756⟩⟩,⟨⟨Z1041,Z5199,Z1041,Z1041⟩,⟨Z2243,Z5828,Z2243,Z2243⟩,⟨(R u121 Z2964 121),Z6702,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R u69 Z4064 69),Z7481,(R u69 Z4064 69),(R u69 Z4064 69)⟩⟩⟩,⟨⟨⟨Z444,(R u69 Z4544 69),(R Z7753 u28 28),Z444⟩,⟨Z1424,Z5423,Z1424,Z1424⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6132 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3326,Z6830,Z3326,Z3326⟩⟩,⟨⟨Z591,Z4793,Z591,Z591⟩,⟨(R u100 Z1852 100),(R (R Z5602 u32 32) u96 96),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6358,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3564,(R (R Z6973 u70 70) u85 85),Z3564,Z3564⟩⟩,⟨⟨Z873,Z4927,Z873,Z873⟩,⟨(R u57 Z2099 57),Z5749,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2874 u87 87) u103 103),(R Z6552 u28 28),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,⟨Z3805,Z7243,Z3805,Z3805⟩⟩,⟨⟨(R (R Z1124 u85 85) u94 94),(R (R Z5242 u32 32) u96 96),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨Z2272,Z5861,Z2272,Z2272⟩,⟨(R u121 Z3045 121),Z6731,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R u69 Z4200 69),(R Z7571 u85 85),(R u69 Z4200 69),(R u69 Z4200 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u69 Z4292 69),Z7617,(R u1 Z41 1)⟩,⟨(R u84 Z1221 84),Z5312,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2310,(R Z5984 u85 85),Z2310,Z2310⟩,⟨Z3116,Z6761,Z3116,Z3116⟩⟩,⟨⟨Z496,(R u69 Z4636 69),Z7780,Z496⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5480,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2524 57),(R Z6212 u101 101),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3385,Z6866,Z3385,Z3385⟩⟩,⟨⟨Z663,(R (R Z4835 u32 32) u96 96),Z663,Z663⟩,⟨Z1885,(R (R Z5622 u32 32) u96 96),Z1885,Z1885⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6436,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩,⟨Z3665,Z7039,Z3665,Z3665⟩⟩,⟨⟨(R u84 Z998 84),Z4970,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2183,Z5780,Z2183,Z2183⟩,⟨Z2925,Z6602,Z2925,Z2925⟩,⟨Z3864,Z7289,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z267,(R u69 Z4380 69),(R (R Z7654 u85 85) u101 101),Z267⟩,⟨Z1317,(R (R Z5348 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2401,Z6018,Z2401,Z2401⟩,⟨(R u126 Z3204 126),Z6784,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z551,(R u69 Z4708 69),(R Z7821 u101 101),Z551⟩,⟨(R u1 Z1672 1),(R (R Z5518 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R Z6264 u77 77),Z2613,Z2613⟩,⟨Z3441,(R (R Z6895 u70 70) u101 101),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z720 7),Z4867,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1981 7),(R (R Z5639 u32 32) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2809 126),(R Z6480 u85 85),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3719,Z7078,Z3719,Z3719⟩⟩,⟨⟨(R u84 Z1014 84),Z5017,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z2222,Z5806,Z2222,Z2222⟩,⟨(R u121 Z2952 121),(R Z6664 u101 101),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R u69 Z4012 69),(R Z7367 u77 77),(R u69 Z4012 69),(R u69 Z4012 69)⟩⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R u69 (R Z4448 u32 32) 69) u96 96),(R Z7719 u101 101),(R u7 Z340 7)⟩,⟨Z1373,Z5381,Z1373,Z1373⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R Z6062 u28 28) u70 70),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R u126 Z3291 126),(R Z6812 u101 101),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z578,Z4750,Z7846,Z578⟩,⟨(R (R Z1788 u3 3) u36 36),Z5571,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2658,Z6324,Z2658,Z2658⟩,⟨Z3506,(R (R (R Z6926 u70 70) u77 77) u101 101),Z3506,Z3506⟩⟩,⟨⟨(R (R Z806 u72 72) u79 79),Z4889,(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨Z2054,Z5715,Z2054,Z2054⟩,⟨Z2838,Z6524,Z2838,Z2838⟩,⟨Z3760,Z7188,Z3760,Z3760⟩⟩,⟨⟨(R Z1049 u5 5),Z5220,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z2249,Z5835,Z2249,Z2249⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6713 u70 70),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨(R u69 Z4084 69),(R Z7491 u28 28),(R u69 Z4084 69),(R u69 Z4084 69)⟩⟩⟩,⟨⟨⟨Z456,(R u69 Z4560 69),(R (R Z7757 u28 28) u101 101),Z456⟩,⟨(R u84 Z1435 84),(R (R Z5433 u32 32) u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2490,Z6154,Z2490,Z2490⟩,⟨Z3339,(R Z6839 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z595,Z4797,Z595,Z595⟩,⟨(R u100 Z1856 100),(R (R Z5606 u32 32) u96 96),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u100 Z2695 100),Z6368,(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3575,(R Z6983 u70 70),Z3575,Z3575⟩⟩,⟨⟨(R Z886 u20 20),Z4932,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u121 Z2115 121),Z5754,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2878,(R Z6562 u28 28),Z2878,Z2878⟩,⟨Z3824,(R Z7254 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R u7 Z1132 7),(R (R Z5246 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2276 100),Z5868,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u121 Z3055 121),(R Z6736 u85 85),(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R u69 Z4224 69),(R Z7578 u28 28),(R u69 Z4224 69),(R u69 Z4224 69)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u69 Z4244 69),(R Z7593 u28 28),(R u1 Z6 1)⟩,⟨(R u7 Z1143 7),Z5275,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2281,(R Z5956 u70 70),Z2281,Z2281⟩,⟨(R u121 Z3060 121),(R Z6748 u77 77),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z464,(R u69 Z4580 69),(R Z7763 u28 28),Z464⟩,⟨(R u30 Z1450 30),(R (R Z5438 u32 32) u96 96),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2500,Z6176,Z2500,Z2500⟩,⟨Z3355,(R Z6846 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z603,Z4817,Z603,Z603⟩,⟨(R u100 Z1861 100),(R (R Z5611 u32 32) u96 96),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u100 Z2700 100),(R Z6404 u85 85),(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3633,(R (R Z6996 u28 28) u70 70),Z3633,Z3633⟩⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z4945,(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨Z2145,Z5759,Z2145,Z2145⟩,⟨(R (R Z2899 u54 54) u64 64),Z6574,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨Z3830,Z7262,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z141,(R u69 Z4316 69),Z7629,Z141⟩,⟨(R u57 Z1248 57),Z5326,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2347 u77 77) u101 101),Z5994,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3123,(R Z6768 u77 77),Z3123,Z3123⟩⟩,⟨⟨(R Z517 u3 3),(R u69 Z4656 69),Z7788,(R Z517 u3 3)⟩,⟨Z1569,Z5495,Z1569,Z1569⟩,⟨Z2560,Z6232,Z2560,Z2560⟩,⟨Z3415,(R Z6884 u70 70),Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),Z4853,(R (R (R Z699 u70 70) u77 77) u94 94),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,⟨Z1925,(R (R Z5627 u32 32) u96 96),Z1925,Z1925⟩,⟨(R (R Z2741 u54 54) u61 61),Z6448,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3690,(R Z7061 u77 77),Z3690,Z3690⟩⟩,⟨⟨(R u84 Z1003 84),(R (R Z4982 u32 32) u96 96),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2189,Z5787,Z2189,Z2189⟩,⟨Z2930,Z6628,Z2930,Z2930⟩,⟨Z3881,(R Z7303 u77 77),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),(R u69 Z4400 69),(R Z7672 u85 85),(R u7 Z305 7)⟩,⟨(R Z1339 u94 94),Z5367,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2409,(R Z6036 u70 70),Z2409,Z2409⟩,⟨Z3231,Z6793,Z3231,Z3231⟩⟩,⟨⟨Z561,(R u69 Z4728 69),Z7831,Z561⟩,⟨(R Z1734 u36 36),Z5538,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2625,(R Z6284 u77 77),Z2625,Z2625⟩,⟨Z3449,(R Z6900 u70 70),Z3449,Z3449⟩⟩,⟨⟨Z759,Z4872,Z759,Z759⟩,⟨(R u7 Z1992 7),(R (R Z5644 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2818 126),(R Z6494 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3732,(R (R Z7112 u85 85) u101 101),Z3732,Z3732⟩⟩,⟨⟨(R u84 Z1019 84),Z5025,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2236,Z5815,Z2236,Z2236⟩,⟨(R u121 Z2957 121),Z6678,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R u69 Z4032 69),(R Z7450 u28 28),(R u69 Z4032 69),(R u69 Z4032 69)⟩⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R u69 (R Z4468 u32 32) 69) u96 96),(R Z7740 u28 28),(R u1 Z389 1)⟩,⟨Z1389,Z5389,Z1389,Z1389⟩,⟨Z2454,(R Z6086 u70 70),Z2454,Z2454⟩,⟨(R u126 Z3304 126),(R Z6818 u85 85),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z584,Z4777,Z584,Z584⟩,⟨(R u100 Z1845 100),Z5580,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2664,Z6338,Z2664,Z2664⟩,⟨Z3524,(R (R Z6940 u70 70) u101 101),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z817 1),Z4897,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z2073 100),Z5736,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2851,(R Z6534 u28 28),Z2851,Z2851⟩,⟨Z3778,Z7211,Z3778,Z3778⟩⟩,⟨⟨(R u30 Z1081 30),Z5234,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2261,Z5842,Z2261,Z2261⟩,⟨(R u57 Z3022 57),(R (R Z6719 u70 70) u85 85),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R u69 Z4104 69),Z7518,(R u69 Z4104 69),(R u69 Z4104 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u69 Z4260 69),Z7598,(R u1 Z17 1)⟩,⟨(R u7 Z1149 7),Z5286,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2285 100),(R Z5968 u77 77),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6754 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z485,(R u69 Z4604 69),(R Z7767 u28 28),Z485⟩,⟨(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R Z5442 u32 32) u96 96),(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R (R Z1497 u77 77) u85 85) u94 94)⟩,⟨Z2504,Z6190,Z2504,Z2504⟩,⟨Z3373,Z6852,Z3373,Z3373⟩⟩,⟨⟨(R Z621 u5 5),(R (R Z4828 u32 32) u96 96),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u100 Z1865 100),(R (R Z5615 u32 32) u96 96),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u84 Z2705 84),Z6416,(R u84 Z2705 84),(R u84 Z2705 84)⟩,⟨Z3644,(R Z7006 u70 70),Z3644,Z3644⟩⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z4949,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5771,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2911,Z6586,Z2911,Z2911⟩,⟨Z3854,Z7276,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),(R u69 Z4348 69),(R (R Z7637 u85 85) u101 101),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨(R u121 Z1268 121),(R (R Z5341 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 Z2384 126),Z6004,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6773 u77 77) u101 101),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),(R u69 Z4672 69),Z7794,(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R Z5511 u32 32) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6248 u77 77) u85 85),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3425,(R Z6888 u70 70),Z3425,Z3425⟩⟩,⟨⟨(R (R Z704 u70 70) u94 94),Z4859,(R (R Z704 u70 70) u94 94),(R (R Z704 u70 70) u94 94)⟩,⟨Z1962,(R (R Z5632 u32 32) u96 96),Z1962,Z1962⟩,⟨(R (R Z2769 u85 85) u101 101),(R (R Z6456 u28 28) u85 85),(R (R Z2769 u85 85) u101 101),(R (R Z2769 u85 85) u101 101)⟩,⟨Z3708,Z7069,Z3708,Z3708⟩⟩,⟨⟨(R u84 Z1007 84),(R (R Z4986 u32 32) u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2204,Z5795,Z2204,Z2204⟩,⟨(R u57 Z2945 57),Z6644,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3885,(R Z7323 u77 77),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),(R u69 Z4416 69),(R Z7692 u28 28),(R u7 Z316 7)⟩,⟨(R Z1362 u28 28),Z5373,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2423,(R Z6048 u70 70),Z2423,Z2423⟩,⟨Z3245,(R Z6800 u101 101),Z3245,Z3245⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4738 u32 32) u96 96),(R Z7837 u101 101),(R Z571 u28 28)⟩,⟨(R u100 Z1752 100),Z5552,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2635,Z6298,Z2635,Z2635⟩,⟨Z3489,(R Z6913 u70 70),Z3489,Z3489⟩⟩,⟨⟨Z776,Z4876,Z776,Z776⟩,⟨(R u7 Z1997 7),(R (R Z5648 u32 32) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2827,Z6506,Z2827,Z2827⟩,⟨Z3739,(R Z7135 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z1032,Z5041,Z1032,Z1032⟩,⟨Z2240,Z5820,Z2240,Z2240⟩,⟨(R u121 Z2961 121),Z6690,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R u69 Z4048 69),Z7457,(R u69 Z4048 69),(R u69 Z4048 69)⟩⟩⟩,⟨⟨⟨(R u1 Z405 1),(R u69 Z4532 69),(R Z7750 u28 28),(R u1 Z405 1)⟩,⟨Z1393,Z5415,Z1393,Z1393⟩,⟨Z2472,Z6118,Z2472,Z2472⟩,⟨Z3319,(R (R Z6823 u85 85) u101 101),Z3319,Z3319⟩⟩,⟨⟨Z588,(R (R Z4786 u32 32) u96 96),Z588,Z588⟩,⟨(R u100 Z1849 100),(R (R Z5599 u32 32) u96 96),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2668,Z6350,Z2668,Z2668⟩,⟨Z3547,(R Z6957 u70 70),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z825 1),Z4921,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u57 Z2089 57),Z5743,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2862,(R (R Z6546 u28 28) u101 101),Z2862,Z2862⟩,⟨Z3789,Z7223,Z3789,Z3789⟩⟩,⟨⟨Z1088,(R (R Z5239 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2269,Z5847,Z2269,Z2269⟩,⟨(R u57 Z3032 57),(R (R Z6725 u70 70) u101 101),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R u69 Z4120 69),Z7538,(R u69 Z4120 69),(R u69 Z4120 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u69 Z4280 69),(R Z7612 u101 101),(R u1 Z38 1)⟩,⟨(R Z1205 u20 20),Z5301,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2291,Z5976,Z2291,Z2291⟩,⟨Z3104,(R Z6758 u101 101),Z3104,Z3104⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R u69 Z4624 69),Z7775,(R (R Z491 u66 66) u73 73)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5469,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u57 Z2509 57),Z6198,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3380,Z6856,Z3380,Z3380⟩⟩,⟨⟨Z653,(R (R Z4832 u32 32) u96 96),Z653,Z653⟩,⟨(R u100 Z1869 100),(R (R Z5619 u32 32) u96 96),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u100 Z2709 100),(R Z6428 u101 101),(R u100 Z2709 100),(R u100 Z2709 100)⟩,⟨Z3651,(R Z7032 u70 70),Z3651,Z3651⟩⟩,⟨⟨(R u84 Z952 84),Z4956,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2175,Z5776,Z2175,Z2175⟩,⟨Z2920,Z6594,Z2920,Z2920⟩,⟨Z3861,Z7283,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z262,(R u69 Z4364 69),(R (R Z7648 u28 28) u85 85),Z262⟩,⟨(R u30 Z1293 30),(R (R Z5345 u32 32) u96 96),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u126 Z2391 126),Z6012,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 Z3200 126),(R Z6781 u85 85),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z546,(R u69 Z4696 69),Z7813,Z546⟩,⟨(R (R Z1605 u79 79) u87 87),(R (R Z5515 u32 32) u96 96),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2610,(R (R Z6256 u28 28) u77 77),Z2610,Z2610⟩,⟨Z3433,(R Z6892 u70 70),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z714 7),Z4864,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1974 u70 70) u101 101),(R (R Z5636 u32 32) u96 96),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨(R u126 Z2803 126),(R Z6468 u85 85),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3715,Z7075,Z3715,Z3715⟩⟩,⟨⟨(R u84 Z1011 84),(R (R Z4990 u32 32) u96 96),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2213,Z5800,Z2213,Z2213⟩,⟨(R u121 Z2949 121),Z6652,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R u69 Z3996 69),(R (R Z7358 u28 28) u77 77),(R u69 Z3996 69),(R u69 Z3996 69)⟩⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R u69 (R Z4436 u32 32) 69) u96 96),Z7703,(R u7 Z337 7)⟩,⟨(R Z1366 u28 28),Z5378,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2430,(R (R Z6056 u70 70) u85 85),Z2430,Z2430⟩,⟨Z3258,(R Z6808 u28 28),Z3258,Z3258⟩⟩,⟨⟨Z575,Z4747,(R Z7842 u101 101),Z575⟩,⟨Z1779,Z5562,Z1779,Z1779⟩,⟨Z2651,Z6308,Z2651,Z2651⟩,⟨Z3501,(R (R Z6921 u70 70) u77 77),Z3501,Z3501⟩⟩,⟨⟨(R Z783 u32 32),Z4884,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z2050,(R (R Z5652 u32 32) u96 96),Z2050,Z2050⟩,⟨Z2832,Z6516,Z2832,Z2832⟩,⟨Z3757,(R Z7158 u101 101),Z3757,Z3757⟩⟩,⟨⟨(R Z1044 u5 5),Z5206,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2245,Z5829,Z2245,Z2245⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6708,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R u69 Z4068 69),Z7483,(R u69 Z4068 69),(R u69 Z4068 69)⟩⟩⟩,⟨⟨⟨Z447,(R u69 Z4548 69),(R (R Z7754 u28 28) u101 101),Z447⟩,⟨(R u84 Z1428 84),Z5427,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2485,Z6138,Z2485,Z2485⟩,⟨Z3333,Z6832,Z3333,Z3333⟩⟩,⟨⟨Z592,Z4794,Z592,Z592⟩,⟨(R u100 Z1853 100),(R (R Z5603 u32 32) u96 96),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6360,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3568,(R (R (R Z6976 u70 70) u85 85) u101 101),Z3568,Z3568⟩⟩,⟨⟨Z882,Z4928,Z882,Z882⟩,⟨(R u57 Z2100 57),Z5750,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z2875 u87 87) u103 103),(R Z6554 u28 28),(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩,⟨Z3806,Z7244,Z3806,Z3806⟩⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R Z5243 u32 32) u96 96),(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z1126 u70 70) u85 85) u94 94)⟩,⟨(R u100 Z2273 100),Z5864,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u121 Z3046 121),(R Z6732 u77 77),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R u69 (R Z4204 u32 32) 69) u96 96),(R (R Z7572 u85 85) u101 101),(R (R u69 (R Z4204 u32 32) 69) u96 96),(R (R u69 (R Z4204 u32 32) 69) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u69 Z4296 69),(R Z7618 u101 101),(R u1 Z42 1)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R Z5314 u32 32) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5986,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3118,Z6762,Z3118,Z3118⟩⟩,⟨⟨Z499,(R u69 Z4640 69),Z7781,Z499⟩,⟨Z1553,Z5482,Z1553,Z1553⟩,⟨(R u121 Z2535 121),Z6216,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3386,Z6868,Z3386,Z3386⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4836 u32 32) u96 96),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1888,(R (R Z5623 u32 32) u96 96),Z1888,Z1888⟩,⟨Z2719,Z6440,Z2719,Z2719⟩,⟨Z3666,(R Z7043 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u84 Z999 84),Z4971,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2185,Z5781,Z2185,Z2185⟩,⟨Z2926,(R Z6608 u101 101),Z2926,Z2926⟩,⟨Z3866,(R (R Z7295 u77 77) u85 85),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),(R u69 Z4384 69),(R Z7658 u85 85),(R Z268 u5 5)⟩,⟨Z1322,(R (R Z5349 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2402,Z6020,Z2402,Z2402⟩,⟨(R u126 Z3205 126),Z6786,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z553,(R u69 Z4712 69),(R Z7822 u101 101),Z553⟩,⟨Z1712,(R (R Z5519 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2616,(R Z6268 u77 77),Z2616,Z2616⟩,⟨Z3443,(R Z6896 u70 70),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),Z4868,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1984 7),(R (R Z5640 u32 32) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2812 126),(R Z6484 u85 85),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3722,Z7081,Z3722,Z3722⟩⟩,⟨⟨(R u84 Z1015 84),Z5018,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2223,Z5807,Z2223,Z2223⟩,⟨(R u121 Z2953 121),(R Z6666 u101 101),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R u69 Z4016 69),(R Z7393 u77 77),(R u69 Z4016 69),(R u69 Z4016 69)⟩⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R u69 (R Z4452 u32 32) 69) u96 96),Z7728,(R u7 Z341 7)⟩,⟨Z1375,Z5383,Z1375,Z1375⟩,⟨(R Z2450 u79 79),(R Z6068 u70 70),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u126 Z3292 126),Z6813,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z579,Z4768,Z7849,Z579⟩,⟨(R (R Z1790 u3 3) u36 36),Z5573,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2660,(R Z6328 u101 101),Z2660,Z2660⟩,⟨Z3517,(R (R Z6928 u70 70) u77 77),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),Z4892,(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨(R Z2055 u36 36),Z5718,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2839,Z6526,Z2839,Z2839⟩,⟨Z3762,(R Z7192 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z1076,(R (R Z5222 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2252,Z5836,Z2252,Z2252⟩,⟨Z3018,(R Z6714 u70 70),Z3018,Z3018⟩,⟨(R u69 Z4088 69),(R Z7503 u85 85),(R u69 Z4088 69),(R u69 Z4088 69)⟩⟩⟩,⟨⟨⟨Z458,(R u69 Z4564 69),(R (R Z7758 u28 28) u101 101),Z458⟩,⟨Z1436,(R (R Z5434 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2491,Z6162,Z2491,Z2491⟩,⟨Z3341,(R Z6841 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z596,Z4798,Z596,Z596⟩,⟨(R u100 Z1857 100),(R (R Z5607 u32 32) u96 96),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u84 Z2696 84),Z6370,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3579,(R Z6988 u70 70),Z3579,Z3579⟩⟩,⟨⟨(R u84 Z901 84),Z4934,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u121 Z2121 121),Z5755,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2884,(R Z6566 u28 28),Z2884,Z2884⟩,⟨Z3825,(R Z7255 u28 28),Z3825,Z3825⟩⟩,⟨⟨(R u7 Z1135 7),Z5260,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2277 100),Z5869,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u121 Z3056 121),(R Z6738 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩,⟨(R u69 Z4228 69),(R Z7589 u28 28),(R u69 Z4228 69),(R u69 Z4228 69)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u69 Z4248 69),(R Z7594 u28 28),(R u1 Z7 1)⟩,⟨(R u7 Z1145 7),Z5276,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2282 100),Z5958,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3071,Z6751,Z3071,Z3071⟩⟩,⟨⟨Z478,(R u69 Z4584 69),(R Z7764 u28 28),Z478⟩,⟨(R u30 Z1455 30),(R (R Z5439 u32 32) u96 96),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2501,Z6178,Z2501,Z2501⟩,⟨Z3357,(R Z6847 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z609,Z4819,Z609,Z609⟩,⟨(R u100 Z1862 100),(R (R Z5612 u32 32) u96 96),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u84 Z2701 84),Z6408,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3635,(R (R Z6997 u28 28) u70 70),Z3635,Z3635⟩⟩,⟨⟨Z917,Z4946,Z917,Z917⟩,⟨Z2151,Z5760,Z2151,Z2151⟩,⟨(R (R Z2900 u54 54) u64 64),Z6576,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨Z3833,Z7263,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R u69 (R Z4320 u32 32) 69) u96 96),Z7630,(R (R Z162 u3 3) u20 20)⟩,⟨(R u57 Z1250 57),(R (R Z5327 u32 32) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2377 126),Z5996,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z6769 u28 28) u77 77),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z519 u3 3),(R u69 Z4660 69),Z7789,(R Z519 u3 3)⟩,⟨Z1571,Z5502,Z1571,Z1571⟩,⟨Z2576,(R Z6236 u77 77),Z2576,Z2576⟩,⟨Z3417,(R (R Z6885 u70 70) u77 77),Z3417,Z3417⟩⟩,⟨⟨(R (R Z701 u77 77) u94 94),Z4854,(R (R Z701 u77 77) u94 94),(R (R Z701 u77 77) u94 94)⟩,⟨Z1928,(R (R Z5628 u32 32) u96 96),Z1928,Z1928⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6450 u85 85),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3691,(R (R Z7062 u77 77) u101 101),Z3691,Z3691⟩⟩,⟨⟨(R u84 Z1004 84),(R (R Z4983 u32 32) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2194,Z5790,Z2194,Z2194⟩,⟨(R u57 Z2939 57),(R Z6632 u101 101),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3882,(R (R Z7308 u77 77) u85 85),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),(R u69 Z4404 69),(R (R Z7674 u85 85) u101 101),(R u7 Z306 7)⟩,⟨(R Z1340 u94 94),Z5368,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2413,(R (R Z6040 u70 70) u77 77),Z2413,Z2413⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6794 u85 85),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z564,(R u69 Z4732 69),(R Z7833 u101 101),Z564⟩,⟨(R Z1735 u36 36),Z5547,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2629,(R Z6286 u77 77),Z2629,Z2629⟩,⟨Z3469,(R Z6909 u70 70),Z3469,Z3469⟩⟩,⟨⟨Z765,Z4873,Z765,Z765⟩,⟨(R u7 Z1993 7),(R (R Z5645 u32 32) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2821,(R Z6496 u28 28),Z2821,Z2821⟩,⟨Z3735,(R Z7113 u85 85),Z3735,Z3735⟩⟩,⟨⟨(R u84 Z1020 84),Z5026,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2237,Z5817,Z2237,Z2237⟩,⟨(R u121 Z2958 121),Z6680,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R u69 Z4036 69),(R Z7451 u28 28),(R u69 Z4036 69),(R u69 Z4036 69)⟩⟩⟩,⟨⟨⟨(R u1 Z392 1),(R u69 Z4520 69),(R (R Z7742 u28 28) u101 101),(R u1 Z392 1)⟩,⟨Z1390,Z5401,Z1390,Z1390⟩,⟨Z2459,(R Z6092 u70 70),Z2459,Z2459⟩,⟨(R Z3315 u96 96),(R (R Z6819 u28 28) u85 85),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩,⟨⟨Z585,Z4782,Z585,Z585⟩,⟨(R u100 Z1846 100),Z5581,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2665,Z6340,Z2665,Z2665⟩,⟨Z3538,(R Z6942 u70 70),Z3538,Z3538⟩⟩,⟨⟨(R u1 Z819 1),Z4901,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5738,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2852,(R Z6536 u28 28),Z2852,Z2852⟩,⟨Z3780,Z7213,Z3780,Z3780⟩⟩,⟨⟨Z1082,(R (R Z5236 u32 32) u96 96),Z1082,Z1082⟩,⟨(R Z2263 u36 36),Z5843,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u57 Z3029 57),(R Z6720 u70 70),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R u69 Z4108 69),Z7520,(R u69 Z4108 69),(R u69 Z4108 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R u69 (R Z4264 u32 32) 69) u96 96),Z7602,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1151,Z5290,Z1151,Z1151⟩,⟨(R u100 Z2286 100),Z5970,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6755,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R u69 Z4612 69),(R Z7768 u28 28),(R (R Z487 u66 66) u73 73)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z5456,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨Z2505,Z6192,Z2505,Z2505⟩,⟨Z3375,Z6853,Z3375,Z3375⟩⟩,⟨⟨(R Z623 u5 5),(R (R Z4829 u32 32) u96 96),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u100 Z1866 100),(R (R Z5616 u32 32) u96 96),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u100 Z2706 100),Z6418,(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3645,(R Z7007 u70 70),Z3645,Z3645⟩⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z4950,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5772,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2912,Z6588,Z2912,Z2912⟩,⟨Z3858,Z7277,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),(R u69 Z4352 69),(R Z7639 u85 85),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,⟨(R u121 Z1274 121),(R (R Z5342 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2386 126),(R Z6006 u101 101),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3195 126),(R Z6774 u77 77),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R u69 Z4680 69),Z7795,(R (R Z543 u67 67) u73 73)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5512 u32 32) u96 96),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6250 u77 77),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3427,(R (R Z6889 u70 70) u85 85),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),Z4861,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1971 u101 101),(R (R Z5633 u32 32) u96 96),(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R (R Z2770 u85 85) u101 101),(R Z6458 u85 85),(R (R Z2770 u85 85) u101 101),(R (R Z2770 u85 85) u101 101)⟩,⟨Z3710,(R Z7070 u85 85),Z3710,Z3710⟩⟩,⟨⟨(R u84 Z1008 84),(R (R Z4987 u32 32) u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2207,Z5796,Z2207,Z2207⟩,⟨(R u57 Z2946 57),Z6646,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R u69 Z3976 69),(R Z7325 u77 77),(R u69 Z3976 69),(R u69 Z3976 69)⟩⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u69 Z4420 69),(R Z7693 u28 28),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z1363 u28 28),Z5375,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2425,(R Z6050 u70 70),Z2425,Z2425⟩,⟨Z3246,Z6803,Z3246,Z3246⟩⟩,⟨⟨(R Z572 u28 28),Z4744,(R Z7838 u101 101),(R Z572 u28 28)⟩,⟨Z1755,Z5557,Z1755,Z1755⟩,⟨Z2645,Z6300,Z2645,Z2645⟩,⟨Z3495,(R (R Z6917 u70 70) u77 77),Z3495,Z3495⟩⟩,⟨⟨(R Z779 u32 32),Z4877,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z2030,(R (R Z5649 u32 32) u96 96),Z2030,Z2030⟩,⟨Z2828,Z6508,Z2828,Z2828⟩,⟨Z3753,(R Z7136 u28 28),Z3753,Z3753⟩⟩,⟨⟨Z1034,(R (R Z5195 u32 32) u96 96),Z1034,Z1034⟩,⟨Z2241,Z5823,Z2241,Z2241⟩,⟨(R u121 Z2962 121),Z6694,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R u69 Z4056 69),Z7458,(R u69 Z4056 69),(R u69 Z4056 69)⟩⟩⟩,⟨⟨⟨Z440,(R u69 Z4536 69),(R Z7751 u28 28),Z440⟩,⟨(R u84 Z1422 84),Z5416,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6126,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3321,(R Z6824 u85 85),Z3321,Z3321⟩⟩,⟨⟨Z589,Z4790,Z589,Z589⟩,⟨(R u100 Z1850 100),(R (R Z5600 u32 32) u96 96),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2671,(R Z6354 u85 85),Z2671,Z2671⟩,⟨Z3548,(R (R Z6961 u28 28) u70 70),Z3548,Z3548⟩⟩,⟨⟨(R u1 Z827 1),Z4923,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u57 Z2095 57),Z5744,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2872 u103 103),(R (R Z6548 u28 28) u101 101),(R Z2872 u103 103),(R Z2872 u103 103)⟩,⟨Z3800,Z7226,Z3800,Z3800⟩⟩,⟨⟨(R u30 Z1093 30),(R (R Z5240 u32 32) u96 96),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u100 Z2270 100),Z5850,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u57 Z3033 57),(R Z6726 u70 70),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R u69 Z4192 69),Z7562,(R u69 Z4192 69),(R u69 Z4192 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u69 Z4284 69),Z7614,(R u1 Z39 1)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5305,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2295,Z5978,Z2295,Z2295⟩,⟨Z3107,Z6759,Z3107,Z3107⟩⟩,⟨⟨(R Z492 u66 66),(R u69 Z4628 69),Z7778,(R Z492 u66 66)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5476,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2512 57),Z6200,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3382,(R Z6863 u101 101),Z3382,Z3382⟩⟩,⟨⟨Z654,(R (R Z4833 u32 32) u96 96),Z654,Z654⟩,⟨(R u100 Z1870 100),(R (R Z5620 u32 32) u96 96),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u84 Z2710 84),Z6430,(R u84 Z2710 84),(R u84 Z2710 84)⟩,⟨Z3661,(R Z7037 u77 77),Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),Z4962,(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨Z2177,Z5777,Z2177,Z2177⟩,⟨Z2921,Z6596,Z2921,Z2921⟩,⟨Z3862,Z7284,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z263,(R u69 Z4368 69),(R (R Z7650 u28 28) u85 85),Z263⟩,⟨(R u30 Z1305 30),(R (R Z5346 u32 32) u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2393 126),Z6014,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3201 126),Z6782,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z547,(R u69 Z4700 69),(R Z7818 u101 101),Z547⟩,⟨(R u1 Z1663 1),(R (R Z5516 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,(R Z6260 u77 77),Z2611,Z2611⟩,⟨Z3437,(R Z6893 u70 70),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z716 7),Z4865,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1975 u70 70) u101 101),(R (R Z5637 u32 32) u96 96),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨(R u126 Z2806 126),(R (R Z6472 u85 85) u101 101),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3716,(R Z7076 u101 101),Z3716,Z3716⟩⟩,⟨⟨(R u84 Z1012 84),Z5015,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2217,Z5801,Z2217,Z2217⟩,⟨(R u121 Z2950 121),(R Z6656 u101 101),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R u69 (R Z4000 u32 32) 69) u96 96),(R (R Z7360 u28 28) u77 77),(R (R u69 (R Z4000 u32 32) 69) u96 96),(R (R u69 (R Z4000 u32 32) 69) u96 96)⟩⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R u69 (R Z4440 u32 32) 69) u96 96),Z7704,(R u7 Z338 7)⟩,⟨Z1370,Z5379,Z1370,Z1370⟩,⟨Z2433,(R Z6058 u70 70),Z2433,Z2433⟩,⟨Z3259,Z6809,Z3259,Z3259⟩⟩,⟨⟨Z576,Z4748,Z7843,Z576⟩,⟨Z1782,Z5563,Z1782,Z1782⟩,⟨Z2656,(R Z6310 u28 28),Z2656,Z2656⟩,⟨Z3503,(R (R Z6923 u70 70) u77 77),Z3503,Z3503⟩⟩,⟨⟨Z797,Z4887,Z797,Z797⟩,⟨(R Z2052 u36 36),Z5708,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2836,Z6518,Z2836,Z2836⟩,⟨Z3758,(R Z7179 u77 77),Z3758,Z3758⟩⟩,⟨⟨(R Z1046 u5 5),(R (R Z5209 u32 32) u96 96),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2246,Z5831,Z2246,Z2246⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6710,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R u69 (R Z4072 u32 32) 69) u96 96),Z7484,(R (R u69 (R Z4072 u32 32) 69) u96 96),(R (R u69 (R Z4072 u32 32) 69) u96 96)⟩⟩⟩,⟨⟨⟨Z452,(R u69 Z4552 69),(R (R Z7755 u28 28) u101 101),Z452⟩,⟨(R u84 Z1429 84),Z5430,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2487,Z6142,Z2487,Z2487⟩,⟨Z3335,(R Z6833 u101 101),Z3335,Z3335⟩⟩,⟨⟨Z593,Z4795,Z593,Z593⟩,⟨(R u100 Z1854 100),(R (R Z5604 u32 32) u96 96),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2693,(R Z6362 u28 28),Z2693,Z2693⟩,⟨Z3569,(R (R Z6978 u70 70) u85 85),Z3569,Z3569⟩⟩,⟨⟨Z884,Z4929,Z884,Z884⟩,⟨(R u57 Z2102 57),Z5751,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z2876 u87 87) u103 103),(R Z6558 u28 28),(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,⟨Z3821,(R Z7248 u28 28),Z3821,Z3821⟩⟩,⟨⟨(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R Z5244 u32 32) u96 96),(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R (R Z1127 u70 70) u85 85) u94 94)⟩,⟨Z2274,Z5866,Z2274,Z2274⟩,⟨(R u121 Z3047 121),Z6733,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R u69 Z4212 69),(R Z7575 u85 85),(R u69 Z4212 69),(R u69 Z4212 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u69 Z4300 69),(R Z7621 u101 101),(R u1 Z43 1)⟩,⟨Z1235,Z5317,Z1235,Z1235⟩,⟨(R Z2342 u101 101),Z5988,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3119,Z6763,Z3119,Z3119⟩⟩,⟨⟨Z503,(R u69 Z4644 69),(R Z7783 u101 101),Z503⟩,⟨Z1565,Z5484,Z1565,Z1565⟩,⟨(R u121 Z2538 121),Z6220,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3388,(R Z6871 u101 101),Z3388,Z3388⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z4837 u32 32) u96 96),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R Z1893 u5 5),(R (R Z5624 u32 32) u96 96),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2735,Z6442,Z2735,Z2735⟩,⟨Z3668,(R Z7055 u77 77),Z3668,Z3668⟩⟩,⟨⟨(R u84 Z1000 84),Z4975,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2186,Z5784,Z2186,Z2186⟩,⟨Z2927,Z6614,Z2927,Z2927⟩,⟨Z3868,(R Z7298 u77 77),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),(R u69 Z4388 69),(R Z7659 u85 85),(R Z269 u5 5)⟩,⟨Z1328,(R (R Z5350 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2404,Z6022,Z2404,Z2404⟩,⟨(R u126 Z3207 126),Z6789,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z555,(R u69 Z4716 69),Z7828,Z555⟩,⟨Z1718,(R (R Z5520 u32 32) u96 96),Z1718,Z1718⟩,⟨Z2619,(R (R Z6272 u77 77) u101 101),Z2619,Z2619⟩,⟨Z3445,(R Z6897 u70 70),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),Z4869,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1986 7),(R (R Z5641 u32 32) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2813 126),(R Z6486 u85 85),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3725,(R Z7089 u101 101),Z3725,Z3725⟩⟩,⟨⟨(R u84 Z1016 84),Z5019,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2224,Z5809,Z2224,Z2224⟩,⟨(R u121 Z2954 121),(R Z6668 u101 101),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R u69 Z4020 69),(R Z7413 u28 28),(R u69 Z4020 69),(R u69 Z4020 69)⟩⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R u69 (R Z4456 u32 32) 69) u96 96),(R Z7737 u28 28),(R u7 Z342 7)⟩,⟨Z1379,Z5384,Z1379,Z1379⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z6076 u70 70),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R u126 Z3293 126),Z6814,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z580,(R (R Z4771 u32 32) u96 96),Z7852,Z580⟩,⟨(R Z1791 u3 3),Z5575,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2661,Z6330,Z2661,Z2661⟩,⟨Z3519,(R (R Z6934 u70 70) u85 85),Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),Z4893,(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,⟨(R u100 Z2067 100),Z5721,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2842,Z6528,Z2842,Z2842⟩,⟨Z3763,Z7193,Z3763,Z3763⟩⟩,⟨⟨Z1077,Z5224,Z1077,Z1077⟩,⟨Z2254,Z5837,Z2254,Z2254⟩,⟨(R u57 Z3019 57),(R (R Z6715 u70 70) u77 77),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R u69 Z4092 69),(R Z7508 u85 85),(R u69 Z4092 69),(R u69 Z4092 69)⟩⟩⟩,⟨⟨⟨Z459,(R u69 Z4568 69),(R Z7759 u28 28),Z459⟩,⟨(R u84 Z1440 84),(R (R Z5435 u32 32) u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2495,Z6164,Z2495,Z2495⟩,⟨Z3351,(R (R Z6842 u28 28) u101 101),Z3351,Z3351⟩⟩,⟨⟨Z597,(R (R Z4800 u32 32) u96 96),Z597,Z597⟩,⟨(R u100 Z1858 100),(R (R Z5608 u32 32) u96 96),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2697,Z6382,Z2697,Z2697⟩,⟨Z3613,(R Z6990 u70 70),Z3613,Z3613⟩⟩,⟨⟨(R u84 Z903 84),Z4937,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5756,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2885,(R Z6568 u28 28),Z2885,Z2885⟩,⟨Z3826,(R Z7256 u28 28),Z3826,Z3826⟩⟩,⟨⟨(R u7 Z1137 7),Z5261,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2278,Z5871,Z2278,Z2278⟩,⟨(R u121 Z3057 121),Z6739,(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R u69 Z4232 69),(R Z7590 u28 28),(R u69 Z4232 69),(R u69 Z4232 69)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u69 Z4252 69),(R Z7595 u28 28),(R u1 Z15 1)⟩,⟨(R u7 Z1146 7),Z5278,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2283 100),Z5962,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6752 u85 85),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z479,(R u69 Z4596 69),(R Z7765 u28 28),Z479⟩,⟨Z1461,(R (R Z5440 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2502,Z6184,Z2502,Z2502⟩,⟨Z3359,Z6849,Z3359,Z3359⟩⟩,⟨⟨Z615,Z4824,Z615,Z615⟩,⟨(R u100 Z1863 100),(R (R Z5613 u32 32) u96 96),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u100 (R u84 Z2702 84) 100),(R Z6410 u28 28),(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,⟨Z3641,(R (R Z6999 u28 28) u70 70),Z3641,Z3641⟩⟩,⟨⟨Z932,Z4947,Z932,Z932⟩,⟨(R (R Z2157 u46 46) u58 58),Z5768,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6580 u101 101),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨Z3835,(R Z7266 u101 101),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R u69 Z4328 69),Z7631,(R (R Z163 u3 3) u36 36)⟩,⟨(R u57 Z1251 57),Z5330,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u126 Z2380 126),Z5998,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6770 u77 77),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z529,(R u69 Z4664 69),Z7791,Z529⟩,⟨Z1572,Z5508,Z1572,Z1572⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6240 u77 77),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3422,(R Z6886 u70 70),Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z702 u70 70) u77 77) u94 94),Z4855,(R (R (R Z702 u70 70) u77 77) u94 94),(R (R (R Z702 u70 70) u77 77) u94 94)⟩,⟨Z1931,(R (R Z5629 u32 32) u96 96),Z1931,Z1931⟩,⟨Z2746,(R Z6452 u85 85),Z2746,Z2746⟩,⟨Z3696,(R Z7064 u77 77),Z3696,Z3696⟩⟩,⟨⟨(R u84 Z1005 84),(R (R Z4984 u32 32) u96 96),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2196,Z5791,Z2196,Z2196⟩,⟨(R u57 Z2940 57),Z6636,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3883,(R Z7309 u77 77),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),(R u69 Z4408 69),(R Z7683 u85 85),(R u7 Z314 7)⟩,⟨Z1341,Z5371,Z1341,Z1341⟩,⟨Z2415,(R Z6044 u70 70),Z2415,Z2415⟩,⟨(R (R Z3233 u61 61) u64 64),Z6797,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z569 u28 28),Z4734,(R Z7834 u101 101),(R Z569 u28 28)⟩,⟨(R u100 Z1749 100),Z5549,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2632,(R Z6288 u77 77),Z2632,Z2632⟩,⟨Z3471,(R (R Z6911 u70 70) u101 101),Z3471,Z3471⟩⟩,⟨⟨Z769,Z4874,Z769,Z769⟩,⟨(R u7 Z1995 7),(R (R Z5646 u32 32) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2825,Z6500,Z2825,Z2825⟩,⟨Z3737,(R Z7128 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u84 Z1021 84),Z5032,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2238,Z5818,Z2238,Z2238⟩,⟨(R u121 Z2959 121),Z6682,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R u69 Z4040 69),(R Z7452 u28 28),(R u69 Z4040 69),(R u69 Z4040 69)⟩⟩⟩,⟨⟨⟨(R u1 Z398 1),(R u69 Z4524 69),(R Z7743 u28 28),(R u1 Z398 1)⟩,⟨Z1391,Z5407,Z1391,Z1391⟩,⟨Z2461,(R Z6094 u70 70),Z2461,Z2461⟩,⟨Z3317,(R Z6820 u85 85),Z3317,Z3317⟩⟩,⟨⟨Z586,Z4783,Z586,Z586⟩,⟨(R u100 Z1847 100),Z5583,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2666,Z6342,Z2666,Z2666⟩,⟨Z3545,(R Z6950 u70 70),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z821 1),Z4902,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z2083,Z5740,Z2083,Z2083⟩,⟨Z2853,(R Z6538 u28 28),Z2853,Z2853⟩,⟨Z3782,(R Z7217 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u30 Z1084 30),(R (R Z5237 u32 32) u96 96),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2264 u36 36),Z5844,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u57 Z3030 57),(R Z6722 u70 70),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R u69 Z4112 69),(R Z7527 u28 28),(R u69 Z4112 69),(R u69 Z4112 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u69 Z4272 69),Z7603,(R u1 Z36 1)⟩,⟨Z1182,Z5293,Z1182,Z1182⟩,⟨Z2287,Z5972,Z2287,Z2287⟩,⟨Z3102,Z6756,Z3102,Z3102⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R u69 Z4616 69),Z7773,(R (R Z488 u66 66) u73 73)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5460,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2506,(R Z6194 u28 28),Z2506,Z2506⟩,⟨Z3376,Z6854,Z3376,Z3376⟩⟩,⟨⟨(R Z625 u5 5),(R (R Z4830 u32 32) u96 96),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u100 Z1867 100),(R (R Z5617 u32 32) u96 96),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u84 Z2707 84),Z6422,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3647,(R (R Z7016 u70 70) u101 101),Z3647,Z3647⟩⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z4951,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z2166,Z5773,Z2166,Z2166⟩,⟨Z2914,Z6590,Z2914,Z2914⟩,⟨Z3859,(R Z7278 u101 101),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R u69 Z4356 69),(R Z7641 u85 85),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z5343 u32 32) u96 96),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u126 Z2388 126),(R Z6008 u101 101),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3197 126),(R Z6776 u77 77),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R u69 Z4688 69),Z7796,(R (R Z544 u67 67) u79 79)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R Z5513 u32 32) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2607,(R Z6252 u77 77),Z2607,Z2607⟩,⟨Z3428,(R Z6890 u70 70),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z710 7),Z4862,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1972 u70 70) u101 101),(R (R Z5634 u32 32) u96 96),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R (R Z2771 u85 85) u101 101),(R Z6460 u85 85),(R (R Z2771 u85 85) u101 101),(R (R Z2771 u85 85) u101 101)⟩,⟨Z3712,(R Z7072 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u84 Z1009 84),(R (R Z4988 u32 32) u96 96),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2210,Z5797,Z2210,Z2210⟩,⟨(R u57 Z2947 57),Z6648,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R u69 Z3984 69),(R Z7329 u77 77),(R u69 Z3984 69),(R u69 Z3984 69)⟩⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R u69 (R Z4428 u32 32) 69) u96 96),(R Z7695 u28 28),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),Z5376,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2427,(R Z6052 u70 70),Z2427,Z2427⟩,⟨Z3254,(R Z6806 u85 85),Z3254,Z3254⟩⟩,⟨⟨Z573,Z4745,(R Z7839 u101 101),Z573⟩,⟨(R (R Z1763 u66 66) u97 97),Z5559,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2646,(R Z6304 u85 85),Z2646,Z2646⟩,⟨Z3498,(R (R Z6918 u70 70) u77 77),Z3498,Z3498⟩⟩,⟨⟨Z780,Z4882,Z780,Z780⟩,⟨Z2044,(R (R Z5650 u32 32) u96 96),Z2044,Z2044⟩,⟨Z2829,(R Z6512 u101 101),Z2829,Z2829⟩,⟨Z3754,(R Z7146 u101 101),Z3754,Z3754⟩⟩,⟨⟨Z1038,Z5198,Z1038,Z1038⟩,⟨Z2242,Z5827,Z2242,Z2242⟩,⟨(R u121 Z2963 121),Z6700,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R u69 Z4060 69),Z7459,(R u69 Z4060 69),(R u69 Z4060 69)⟩⟩⟩,⟨⟨⟨Z441,(R u69 Z4540 69),(R Z7752 u28 28),Z441⟩,⟨Z1423,(R (R Z5418 u32 32) u96 96),Z1423,Z1423⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6130 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3322,(R Z6826 u85 85),Z3322,Z3322⟩⟩,⟨⟨Z590,Z4792,Z590,Z590⟩,⟨(R u100 Z1851 100),(R (R Z5601 u32 32) u96 96),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2677,(R Z6356 u85 85),Z2677,Z2677⟩,⟨Z3550,(R Z6970 u70 70),Z3550,Z3550⟩⟩,⟨⟨Z864,(R (R Z4924 u32 32) u96 96),Z864,Z864⟩,⟨(R u57 Z2097 57),Z5745,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2873 u87 87),(R Z6550 u28 28),(R Z2873 u87 87),(R Z2873 u87 87)⟩,⟨Z3803,(R (R Z7232 u85 85) u101 101),Z3803,Z3803⟩⟩,⟨⟨(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R Z5241 u32 32) u96 96),(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,⟨Z2271,Z5851,Z2271,Z2271⟩,⟨(R u57 Z3034 57),(R Z6728 u70 70),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R u69 Z4196 69),(R (R Z7568 u28 28) u85 85),(R u69 Z4196 69),(R u69 Z4196 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u69 Z4288 69),Z7615,(R u1 Z40 1)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5310,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2306,Z5980,Z2306,Z2306⟩,⟨Z3115,Z6760,Z3115,Z3115⟩⟩,⟨⟨Z493,(R u69 Z4632 69),Z7779,Z493⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5479,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u57 Z2518 57),Z6202,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3384,Z6865,Z3384,Z3384⟩⟩,⟨⟨Z657,(R (R Z4834 u32 32) u96 96),Z657,Z657⟩,⟨Z1879,(R (R Z5621 u32 32) u96 96),Z1879,Z1879⟩,⟨(R u100 (R u84 Z2711 84) 100),Z6432,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩,⟨Z3663,Z7038,Z3663,Z3663⟩⟩,⟨⟨(R u84 Z997 84),(R (R Z4966 u32 32) u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2180,Z5779,Z2180,Z2180⟩,⟨Z2924,Z6600,Z2924,Z2924⟩,⟨Z3863,Z7288,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z265,(R (R u69 (R Z4372 u32 32) 69) u96 96),(R Z7653 u85 85),Z265⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5347 u32 32) u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2394 126),Z6016,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 Z3202 126),(R Z6783 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z548,(R u69 Z4704 69),(R Z7820 u101 101),Z548⟩,⟨(R u1 Z1666 1),(R (R Z5517 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2612,(R Z6262 u77 77),Z2612,Z2612⟩,⟨Z3439,(R Z6894 u70 70),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z719 7),Z4866,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1976 u70 70),(R (R Z5638 u32 32) u96 96),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R u126 Z2807 126),(R Z6476 u85 85),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3718,Z7077,Z3718,Z3718⟩⟩,⟨⟨(R u84 Z1013 84),Z5016,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2220,Z5805,Z2220,Z2220⟩,⟨(R u121 Z2951 121),(R Z6660 u101 101),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R u69 Z4008 69),(R Z7363 u77 77),(R u69 Z4008 69),(R u69 Z4008 69)⟩⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R u69 (R Z4444 u32 32) 69) u96 96),(R Z7712 u101 101),(R u7 Z339 7)⟩,⟨Z1372,Z5380,Z1372,Z1372⟩,⟨Z2439,(R Z6060 u70 70),Z2439,Z2439⟩,⟨Z3260,Z6811,Z3260,Z3260⟩⟩,⟨⟨Z577,Z4749,Z7844,Z577⟩,⟨(R (R Z1787 u3 3) u36 36),Z5565,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2657,Z6316,Z2657,Z2657⟩,⟨Z3505,(R (R Z6925 u70 70) u77 77),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z805 u72 72) u79 79) u96 96),Z4888,(R (R (R Z805 u72 72) u79 79) u96 96),(R (R (R Z805 u72 72) u79 79) u96 96)⟩,⟨(R Z2053 u36 36),Z5710,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2837,Z6522,Z2837,Z2837⟩,⟨Z3759,(R Z7185 u77 77),Z3759,Z3759⟩⟩,⟨⟨(R Z1047 u5 5),Z5214,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z2248,Z5832,Z2248,Z2248⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6712,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R u69 Z4080 69),Z7486,(R u69 Z4080 69),(R u69 Z4080 69)⟩⟩⟩,⟨⟨⟨Z453,(R u69 Z4556 69),(R (R Z7756 u28 28) u101 101),Z453⟩,⟨(R u84 Z1434 84),(R (R Z5432 u32 32) u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2489,Z6150,Z2489,Z2489⟩,⟨Z3337,Z6834,Z3337,Z3337⟩⟩,⟨⟨Z594,Z4796,Z594,Z594⟩,⟨(R u100 Z1855 100),(R (R Z5605 u32 32) u96 96),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2694,(R Z6364 u28 28),Z2694,Z2694⟩,⟨Z3572,(R (R Z6980 u70 70) u85 85),Z3572,Z3572⟩⟩,⟨⟨(R Z885 u20 20),Z4930,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u121 Z2112 121),Z5752,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2877 u87 87) u103 103),(R Z6560 u28 28),(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,⟨Z3823,(R Z7253 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R (R Z1128 u70 70) u94 94),(R (R Z5245 u32 32) u96 96),(R (R Z1128 u70 70) u94 94),(R (R Z1128 u70 70) u94 94)⟩,⟨Z2275,Z5867,Z2275,Z2275⟩,⟨(R u121 Z3048 121),Z6735,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R u69 Z4220 69),(R Z7577 u85 85),(R u69 Z4220 69),(R u69 Z4220 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u69 Z4304 69),(R Z7622 u101 101),(R u1 Z44 1)⟩,⟨(R u57 Z1239 57),Z5318,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z5990 u28 28),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3120,(R Z6766 u77 77),Z3120,Z3120⟩⟩,⟨⟨(R Z514 u3 3),(R u69 Z4648 69),(R Z7785 u101 101),(R Z514 u3 3)⟩,⟨Z1566,Z5487,Z1566,Z1566⟩,⟨(R u121 Z2544 121),Z6224,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3390,Z6879,Z3390,Z3390⟩⟩,⟨⟨(R u30 Z669 30),Z4850,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1897 u5 5),(R (R Z5625 u32 32) u96 96),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2738,Z6444,Z2738,Z2738⟩,⟨Z3670,(R (R Z7056 u77 77) u85 85),Z3670,Z3670⟩⟩,⟨⟨(R u84 Z1001 84),(R (R Z4980 u32 32) u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2187,Z5785,Z2187,Z2187⟩,⟨Z2928,Z6618,Z2928,Z2928⟩,⟨Z3875,(R Z7300 u77 77),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),(R u69 Z4392 69),(R (R Z7661 u85 85) u101 101),(R Z270 u5 5)⟩,⟨(R Z1336 u94 94),(R (R Z5351 u32 32) u96 96),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2407,Z6026,Z2407,Z2407⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6790,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z557,(R u69 Z4720 69),Z7829,Z557⟩,⟨Z1720,Z5534,Z1720,Z1720⟩,⟨Z2620,(R Z6276 u77 77),Z2620,Z2620⟩,⟨Z3446,(R Z6898 u70 70),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),Z4870,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1987 7),(R (R Z5642 u32 32) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2815 126),(R Z6488 u85 85),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3727,Z7090,Z3727,Z3727⟩⟩,⟨⟨(R u84 Z1017 84),Z5020,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2226,Z5810,Z2226,Z2226⟩,⟨(R u121 Z2955 121),(R Z6672 u101 101),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R u69 Z4024 69),(R (R Z7428 u85 85) u101 101),(R u69 Z4024 69),(R u69 Z4024 69)⟩⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R u69 (R Z4460 u32 32) 69) u96 96),(R Z7738 u28 28),(R u7 Z343 7)⟩,⟨Z1384,Z5387,Z1384,Z1384⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z6080 u70 70) u101 101),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R u126 Z3301 126),Z6815,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z582,Z4774,Z582,Z582⟩,⟨(R u100 Z1799 100),Z5577,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2662,Z6334,Z2662,Z2662⟩,⟨Z3521,(R Z6937 u70 70),Z3521,Z3521⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z4895,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u100 Z2068 100),Z5723,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2843,Z6530,Z2843,Z2843⟩,⟨Z3775,Z7198,Z3775,Z3775⟩⟩,⟨⟨(R u30 Z1078 30),Z5227,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2255,Z5840,Z2255,Z2255⟩,⟨(R u57 Z3020 57),(R Z6716 u70 70),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R u69 Z4096 69),(R Z7510 u85 85),(R u69 Z4096 69),(R u69 Z4096 69)⟩⟩⟩,⟨⟨⟨Z461,(R u69 Z4572 69),(R Z7761 u28 28),Z461⟩,⟨(R Z1443 u96 96),(R (R Z5436 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2497,Z6166,Z2497,Z2497⟩,⟨Z3352,(R Z6844 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z598,Z4803,Z598,Z598⟩,⟨(R u100 Z1859 100),(R (R Z5609 u32 32) u96 96),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u100 Z2698 100),Z6394,(R u100 Z2698 100),(R u100 Z2698 100)⟩,⟨Z3620,(R (R Z6993 u28 28) u70 70),Z3620,Z3620⟩⟩,⟨⟨(R u84 Z905 84),(R (R Z4939 u32 32) u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2136,Z5757,Z2136,Z2136⟩,⟨Z2888,Z6570,Z2888,Z2888⟩,⟨Z3827,Z7258,Z3827,Z3827⟩⟩,⟨⟨(R u7 Z1139 7),Z5268,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2279 100),Z5872,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u121 Z3058 121),Z6741,(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R u69 Z4236 69),(R (R Z7591 u28 28) u101 101),(R u69 Z4236 69),(R u69 Z4236 69)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32676 ok32676)
