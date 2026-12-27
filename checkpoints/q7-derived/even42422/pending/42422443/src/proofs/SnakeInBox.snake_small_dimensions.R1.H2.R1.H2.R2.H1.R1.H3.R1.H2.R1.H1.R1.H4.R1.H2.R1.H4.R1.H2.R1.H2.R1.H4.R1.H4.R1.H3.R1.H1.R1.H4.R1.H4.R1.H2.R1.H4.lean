import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s24305 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954870336271843392) (lf 57349) (lf 57349)) (node (lf 11745419399) (lf 8265042170506912530496) (lf 11745419399) (lf 11745419399)) (node (lf 1679557) (lf 8117234002149041668108) (lf 1679557) (lf 1679557)) (lf 13872528070710259515448)) (node (node (lf 900803497552822404) (lf 7379409283991684235292) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1532083) (lf 98415418343432) (lf 1532083) (lf 1532083)) (node (lf 16711852185) (lf 7231790287708884205582) (lf 16711852185) (lf 16711852185)) (lf 3293453)) (node (node (lf 10671562903) (lf 9371972895929856196636) (lf 10671562903) (lf 10671562903)) (node (lf 12819325083) (lf 1112511166905303108) (lf 12819325083) (lf 12819325083)) (node (lf 8265145767599913156766) (lf 7305649324896429572116) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3424599)) (node (node (lf 2080595983) (lf 7084360466799689891884) (lf 2080595983) (lf 2080595983)) (node (lf 106115624304824) (lf 693629116653715464) (lf 106115624304824) (lf 106115624304824)) (node (lf 68726792478765) (lf 90168544264228) (lf 68726792478765) (lf 68726792478765)) (lf 1135014318682636312))) (node (node (node (lf 873787397950718084) (lf 1144024264971190283) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11342749833) (lf 8486511190180933402696) (lf 11342749833) (lf 11342749833)) (node (lf 14966972615) (lf 6936714439023520940044) (lf 14966972615) (lf 14966972615)) (lf 17114816699)) (node (node (lf 1171471) (lf 9371702679952213475356) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 846775145632071692) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832853203) (lf 6936714440123032567822) (lf 14832853203) (lf 14832853203)) (lf 3309861)) (node (node (lf 12416393353) (lf 8412724190796216795166) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311917) (lf 12013371496) (lf 68723839311917) (lf 68723839311917)) (node (lf 6778806307) (lf 882786898073387028) (lf 6778806307) (lf 6778806307)) (lf 3514795)) (node (node (lf 2080612377) (lf 8412616112101741101100) (lf 2080612377) (lf 2080612377)) (node (lf 8412634141899923931268) (lf 846751503716155400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811091) (lf 990899678751719492) (lf 811091) (lf 811091)) (lf 900827138461597726))) (node (node (node (lf 10000375941) (lf 1117015865977405536) (lf 10000375941) (lf 10000375941)) (node (lf 1548461) (lf 9298185957018279116896) (lf 1548461) (lf 1548461)) (node (lf 14295916741) (lf 846753704350023692) (lf 14295916741) (lf 14295916741)) (lf 139105000128700)) (node (node (lf 14161240211) (lf 9150368772665060474908) (lf 14161240211) (lf 14161240211)) (node (lf 1564823) (lf 98415686975500) (lf 1564823) (lf 1564823)) (node (lf 68725718556701) (lf 846754803861651470) (lf 68725718556701) (lf 68725718556701)) (lf 3359035)) (node (node (lf 6241361947) (lf 8412526037910170271784) (lf 6241361947) (lf 6241361947)) (node (lf 106115557073053) (lf 630578721601978376) (lf 106115557073053) (lf 106115557073053)) (node (lf 134155788370116) (lf 738675008263716890) (lf 134155788370116) (lf 134155788370116)) (lf 3482023)) (node (node (lf 10625756967207314882584) (lf 9150611975841031946284) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 57729259970569) (lf 891787501600555016) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224480056518695862450) (lf 108860241936454) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1144021519011135528))) (node (node (node (lf 10134610055) (lf 8412417942723020161048) (lf 10134610055) (lf 10134610055)) (node (lf 12819226767) (lf 1112470480947937288) (lf 12819226767) (lf 12819226767)) (node (lf 14430036119) (lf 990868891083964428) (lf 14430036119) (lf 14430036119)) (lf 70927023611969)) (node (node (lf 117108525703317) (lf 9371846795140289593372) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622761) (lf 1112496870032703508) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976408625308) (lf 990869990595592206) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3162439)) (node (node (lf 51131384569869) (lf 8265096200508301541416) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523341871) (lf 5682263782215928414216) (lf 8523341871) (lf 8523341871)) (node (lf 57731273498665) (lf 8117450188125295378468) (lf 57731273498665) (lf 57731273498665)) (lf 3416479)) (node (node (lf 125906229469349) (lf 9298023803242437673012) (lf 125906229469349) (lf 125906229469349)) (node (lf 1794253) (lf 5460875833932270125068) (lf 1794253) (lf 1794253)) (node (lf 16980549861) (lf 122053173543006) (lf 16980549861) (lf 16980549861)) (lf 900827139937992756)))) (node (node (node (node (lf 548883) (lf 1035935129564659776) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 9298059838636526469184) (lf 1384489) (lf 1384489)) (node (lf 13758931085) (lf 666609718046916620) (lf 13758931085) (lf 13758931085)) (lf 136905708437688)) (node (node (lf 900812294652502148) (lf 9150296715071022415900) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 33538930286613) (lf 98415418392584) (lf 33538930286613) (lf 33538930286613)) (node (lf 16711753881) (lf 666610817155891214) (lf 16711753881) (lf 16711753881)) (lf 3326223)) (node (node (lf 14429708439) (lf 9372080982320913285148) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026805) (lf 107764152909892) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 738671709997269012) (lf 1843297) (lf 1843297)) (lf 3195229)) (node (node (lf 87421577519247) (lf 9371756731943835041836) (lf 87421577519247) (lf 87421577519247)) (node (lf 1614019) (lf 7231862342004387381256) (lf 1614019) (lf 1614019)) (node (lf 13429788191944845590572) (lf 882808888037507132) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 878297595318222876))) (node (node (node (lf 2483101701) (lf 1008922877850550356) (lf 2483101701) (lf 2483101701)) (node (lf 15772115117) (lf 8486529204579442917448) (lf 15772115117) (lf 15772115117)) (node (lf 1679561) (lf 8191093036038052151308) (lf 1679561) (lf 1679561)) (lf 2072701)) (node (node (lf 113260302033030) (lf 7379472334386467536924) (lf 113260302033030) (lf 113260302033030)) (node (lf 9002857884217955877012) (lf 891811141905858572) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16846151899) (lf 8191093037137563779086) (lf 16846151899) (lf 16846151899)) (lf 3440943)) (node (node (lf 102815008792731) (lf 9150611968144450551838) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570810909) (lf 16576790636) (lf 68723570810909) (lf 68723570810909)) (node (lf 15504007331) (lf 990873288862040084) (lf 15504007331) (lf 15504007331)) (lf 3178861)) (node (node (lf 6509813785) (lf 9371846803936382615596) (lf 6509813785) (lf 6509813785)) (node (lf 56630687899719) (lf 7305793433487435923464) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007267) (lf 999906878006476868) (lf 2007267) (lf 2007267)) (lf 1116999920575774750))) (node (node (node (lf 13221666949) (lf 1117018065000661092) (lf 13221666949) (lf 13221666949)) (node (lf 12684992653) (lf 9372063005305799114848) (lf 12684992653) (lf 12684992653)) (node (lf 16443416773) (lf 882782499758440460) (lf 16443416773) (lf 16443416773)) (lf 2089087)) (node (node (lf 46731190542357) (lf 8264979100320919928860) (lf 46731190542357) (lf 46731190542357)) (node (lf 2023575) (lf 882803942785318926) (lf 2023575) (lf 2023575)) (node (lf 105181121531399715726917660) (lf 882783599270068238) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 3522875)) (node (node (lf 33537051025421) (lf 9150422822457658785832) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100905971869) (lf 5460875831733246869512) (lf 139100905971869) (lf 139100905971869)) (node (lf 1099004218327990436) (lf 846761399320805402) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3252619)) (node (node (lf 1859747) (lf 9371981911925203976236) (lf 1859747) (lf 1859747)) (node (lf 13490512009) (lf 990866692194926600) (lf 13490512009) (lf 13490512009)) (node (lf 8121131093) (lf 999920070803832924) (lf 8121131093) (lf 8121131093)) (lf 1008913530458210348))) (node (node (node (lf 13356032135) (lf 8265006119719660945432) (lf 13356032135) (lf 13356032135)) (node (lf 1433773) (lf 1112479277041090568) (lf 1433773) (lf 1433773)) (node (lf 16711868629) (lf 999876090338721804) (lf 16711868629) (lf 16711868629)) (lf 70926620958785)) (node (node (lf 117110136283269) (lf 9298113862040845713436) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526425) (lf 882803944261713956) (lf 12953526425) (lf 12953526425)) (node (lf 53332690001951) (lf 999877189850349582) (lf 53332690001951) (lf 53332690001951)) (lf 3342663)) (node (node (lf 121506572230797) (lf 9371954888128416448552) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114341567) (lf 8117233999950018412552) (lf 17114341567) (lf 17114341567)) (node (lf 66527500738633) (lf 882795694300626980) (lf 66527500738633) (lf 66527500738633)) (lf 3539327)) (node (node (lf 8412490009117514285188) (lf 9298167918430513791028) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925327) (lf 7305550241306580729868) (lf 1925327) (lf 1925327)) (node (lf 16443547829) (lf 8590835816) (lf 16443547829) (lf 16443547829)) (lf 1116999922052169780)))) (node (node (node (node (lf 1335429) (lf 954873085252239432) (lf 1335429) (lf 1335429)) (node (lf 10920940896786378440740) (lf 9150593972437638709312) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7449731143) (lf 7231817308207136849932) (lf 7449731143) (lf 7449731143)) (lf 8389615675)) (node (node (lf 1155085) (lf 6862945485923151052828) (lf 1155085) (lf 1155085)) (node (lf 93091568007182266614972436) (lf 639588120886624268) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1117010369560772760) (lf 6051225688587089690638) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 3375385)) (node (node (lf 1677893641) (lf 8264916051025648255006) (lf 1677893641) (lf 1677893641)) (node (lf 68723570860085) (lf 108863664521286) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838173) (lf 7305757411287486660628) (lf 8657838173) (lf 8657838173)) (lf 3342685)) (node (node (lf 122608365592731) (lf 9150422824656682041388) (lf 122608365592731) (lf 122608365592731)) (node (lf 1613893) (lf 738665112659066888) (lf 1613893) (lf 1613893)) (node (lf 13429788191944442740780) (lf 990895279094595644) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 900805692213133323))) (node (node (node (lf 4630618117) (lf 1135023667417153620) (lf 4630618117) (lf 4630618117)) (node (lf 128655344107682) (lf 9150620998433449492552) (lf 128655344107682) (lf 128655344107682)) (node (lf 5839167571) (lf 738667313292935180) (lf 5839167571) (lf 5839167571)) (lf 70926889361469)) (node (node (lf 1006739465) (lf 9150359765465805717532) (lf 1006739465) (lf 1006739465)) (node (lf 1564857) (lf 999897532962947084) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675162) (lf 738668412804562958) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3473717)) (node (node (lf 981871590655615122) (lf 8264916056523206393896) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115557187741) (lf 5239505895649074839560) (lf 106115557187741) (lf 106115557187741)) (node (lf 59930162520101) (lf 999880488519450644) (lf 59930162520101) (lf 59930162520101)) (lf 3309933)) (node (node (lf 237593) (lf 8265105209906579554348) (lf 237593) (lf 237593)) (node (lf 8486466157489772093634) (lf 882780301003620360) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2023651) (lf 107759522381892) (lf 2023651) (lf 2023651)) (lf 878307491728326696))) (node (node (node (lf 4764803079) (lf 1135033563021803622) (lf 4764803079) (lf 4764803079)) (node (lf 103915460010125) (lf 9371981942711529554020) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002017000365523092) (lf 8117459182130410602508) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204511772862)) (node (node (lf 83418980732527781374738436) (lf 9371783744745506291740) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825639449) (lf 1112510063769780238) (lf 3825639449) (lf 3825639449)) (node (lf 123709890928797) (lf 8117459183229922230286) (lf 123709890928797) (lf 123709890928797)) (lf 3440961)) (node (node (lf 4093878293) (lf 9150449844055423057960) (lf 4093878293) (lf 4093878293)) (node (lf 9298023808193998979228) (lf 7231763262812585050120) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 61029942616135) (lf 8191345245313766752282) (lf 61029942616135) (lf 61029942616135)) (lf 3449251)) (node (node (lf 55528894308389) (lf 8412580084404233699374) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490495625) (lf 999873891449683976) (lf 13490495625) (lf 13490495625)) (node (lf 8389566517) (lf 120953661882460) (lf 8389566517) (lf 8389566517)) (lf 1144021519279570988))) (node (node (node (lf 4899282953) (lf 9298059816646293913624) (lf 4899282953) (lf 4899282953)) (node (lf 12953428137) (lf 990866690986631176) (lf 12953428137) (lf 12953428137)) (node (lf 16711868617) (lf 76973196771340) (lf 16711868617) (lf 16711868617)) (lf 3547567)) (node (node (lf 7822230218758660702340) (lf 8412724189696705167388) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622809) (lf 135800692736036) (lf 16711622809) (lf 16711622809)) (node (lf 105784551419033653416149022) (lf 78072708399118) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260747)) (node (node (lf 121508719730837) (lf 9371972902526925963304) (lf 121508719730837) (lf 121508719730837)) (node (lf 12819226783) (lf 666607519023661064) (lf 12819226783) (lf 12819226783)) (node (lf 13282196222757368004680) (lf 990882084955062308) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 878300893584719896)) (node (node (lf 1368103) (lf 9298194940028278063156) (lf 1368103) (lf 1368103)) (node (lf 1053962173398220994) (lf 639588120148426764) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 974951) (lf 900827140340645946)))) (node (node (node (node (lf 1597575) (lf 1035937872303685643) (lf 1597575) (lf 1597575)) (node (lf 10920940896786378424328) (lf 9298113886230101524552) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 7449731087) (lf 693631315408535564) (lf 7449731087) (lf 7449731087)) (lf 16980599003)) (node (node (lf 112160656171140) (lf 8412471988117571960860) (lf 112160656171140) (lf 112160656171140)) (node (lf 134702591025301) (lf 806229005090111500) (lf 134702591025301) (lf 134702591025301)) (node (lf 6376104027) (lf 693632414920163342) (lf 6376104027) (lf 6376104027)) (lf 3244315)) (node (node (lf 10268893321) (lf 9298023791147809767454) (lf 10268893321) (lf 10268893321)) (node (lf 35738221977645) (lf 135804450865244) (lf 35738221977645) (lf 35738221977645)) (node (lf 1843421) (lf 7305793440084505690132) (lf 1843421) (lf 1843421)) (lf 3277151)) (node (node (lf 999886538786652302) (lf 9298023798844391161900) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681079912863791333380) (lf 7231970428395444469768) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13503584176538449985582) (lf 891820485607211076) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 1135014318951071772))) (node (node (node (lf 9463472261) (lf 1135024766928781398) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723173) (lf 9372081006510169096264) (lf 59927477723173) (lf 59927477723173)) (node (lf 12544308438262509879364) (lf 8191201122429109239820) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 114852565098911132447113276)) (node (node (lf 1812111379) (lf 7822203199355556839452) (lf 1812111379) (lf 1812111379)) (node (lf 1564851) (lf 98415686811660) (lf 1564851) (lf 1564851)) (node (lf 68725987057749) (lf 8191201123528620867598) (lf 68725987057749) (lf 68725987057749)) (lf 3408183)) (node (node (lf 1286173) (lf 9371720700947792756776) (lf 1286173) (lf 1286173)) (node (lf 139100906021021) (lf 7231754255613330292744) (lf 139100906021021) (lf 139100906021021)) (node (lf 59930162274341) (lf 81371243315220) (lf 59930162274341) (lf 59930162274341)) (lf 3244399)) (node (node (lf 532505) (lf 9150593961442522431532) (lf 532505) (lf 532505)) (node (lf 1646665) (lf 8191246156226359771144) (lf 1646665) (lf 1646665)) (node (lf 2056403) (lf 999907975907491910) (lf 2056403) (lf 2056403)) (lf 1008913530189774888))) (node (node (node (lf 9597689991) (lf 1144050657881211000) (lf 9597689991) (lf 9597689991)) (node (lf 1433767) (lf 806221308240166920) (lf 1433767) (lf 1433767)) (node (lf 12618104422856248573974) (lf 891789699415851020) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 70927023841377)) (node (node (lf 99516071190675) (lf 8412616103305648078876) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120705081) (lf 135799216373774) (lf 8120705081) (lf 8120705081)) (node (lf 8265136760400524181660) (lf 891790798927478798) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3227973)) (node (node (lf 6241624093) (lf 8486403086197690269736) (lf 6241624093) (lf 6241624093)) (node (lf 4228341807) (lf 639585920856735752) (lf 4228341807) (lf 4228341807)) (node (lf 135255433986214) (lf 7231970443788607258660) (lf 135255433986214) (lf 135255433986214)) (lf 3187075)) (node (node (lf 99517145063587) (lf 9371972905825460846638) (lf 99517145063587) (lf 99517145063587)) (node (lf 876635) (lf 74775381475336) (lf 876635) (lf 876635)) (node (lf 16980582645) (lf 120954869891164) (lf 16980582645) (lf 16980582645)) (lf 1135014320159031342))) (node (node (node (lf 110511187370119) (lf 9298167903037351002136) (lf 110511187370119) (lf 110511187370119)) (node (lf 105564794618024) (lf 999873890375589896) (lf 105564794618024) (lf 105564794618024)) (node (lf 16711950549) (lf 76974404780044) (lf 16711950549) (lf 16711950549)) (lf 3178765)) (node (node (lf 2080579607) (lf 9371954881531346681884) (lf 2080579607) (lf 2080579607)) (node (lf 12819341499) (lf 882808885621522483) (lf 12819341499) (lf 12819341499)) (node (lf 123710025162911) (lf 78073916407822) (lf 123710025162911) (lf 123710025162911)) (lf 3490133)) (node (node (lf 990895282651873428) (lf 9298275998224501112872) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8657575997) (lf 7305604282303086018568) (lf 8657575997) (lf 8657575997)) (node (lf 7449976939) (lf 999889284478255140) (lf 7449976939) (lf 7449976939)) (lf 1008913529116033048)) (node (node (lf 11745435815) (lf 8486529196882861523002) (lf 11745435815) (lf 11745435815)) (node (lf 5167947789) (lf 6051198665889813790732) (lf 5167947789) (lf 5167947789)) (lf 2023655) (lf 1116999922454822970))))) (node (node (node (node (node (lf 155653) (lf 963877535526600768) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 8412616123096857378880) (lf 15503581351) (lf 15503581351)) (node (lf 1810637) (lf 8191020978444014092300) (lf 1810637) (lf 1810637)) (lf 13872496543863466164280)) (node (node (lf 900812293645844612) (lf 7895918118056491204636) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1466531) (lf 135798813687816) (lf 1466531) (lf 1466531)) (node (lf 16711950537) (lf 7305577264003856629774) (lf 16711950537) (lf 16711950537)) (lf 3326221)) (node (node (lf 10671546515) (lf 9150620974244193681436) (lf 10671546515) (lf 10671546515)) (node (lf 16845856923) (lf 107764152860740) (lf 16845856923) (lf 16845856923)) (node (lf 9371954918371161194654) (lf 8117306064141126238228) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3490135)) (node (node (lf 6375596059) (lf 8264952087519248678956) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 693629116787933192) (lf 1597507) (lf 1597507)) (node (lf 68726792429645) (lf 90167336337444) (lf 68726792429645) (lf 68726792429645)) (lf 1144021517937393688))) (node (node (node (lf 1089541) (lf 1144024264971190339) (lf 1089541) (lf 1089541)) (node (lf 101716168319113) (lf 9150593976835685220424) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893165199) (lf 7231862344203410636812) (lf 13893165199) (lf 13893165199)) (lf 16846250171)) (node (node (lf 3154370575) (lf 6420241642551826022428) (lf 3154370575) (lf 3154370575)) (node (lf 9002857885867424759972) (lf 1112492471449255948) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846135515) (lf 7231862345302922264590) (lf 16846135515) (lf 16846135515)) (lf 3375401)) (node (node (lf 828746454143238280) (lf 9150593953745941037086) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723839311901) (lf 12013387880) (lf 68723839311901) (lf 68723839311901)) (node (lf 15504023779) (lf 882786898207604756) (lf 15504023779) (lf 15504023779)) (lf 3457381)) (node (node (lf 253981) (lf 8486403088396713525292) (lf 253981) (lf 253981)) (node (lf 8412670170696942895236) (lf 846751503984590856) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 111830139851395718072385586) (lf 999906876395864132) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 954870333990141982))) (node (node (node (lf 11074117765) (lf 1135030264486920288) (lf 11074117765) (lf 11074117765)) (node (lf 1417357) (lf 9298194964217533874272) (lf 1417357) (lf 1417357)) (node (lf 14832804037) (lf 7305793435686459179020) (lf 14832804037) (lf 14832804037)) (lf 139104999932092)) (node (node (lf 7748434236364146507923) (lf 9297942725255005323292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2023615) (lf 135799082319884) (lf 2023615) (lf 2023615)) (node (lf 105181121531399715726983244) (lf 7305793436785970806798) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 3391803)) (node (node (lf 15944730714125) (lf 9297969753449839362088) (lf 15944730714125) (lf 15944730714125)) (node (lf 139101174472861) (lf 630578721870413832) (lf 139101174472861) (lf 139101174472861)) (node (lf 134155788370084) (lf 738675008532152346) (lf 134155788370084) (lf 134155788370084)) (lf 3359091)) (node (node (lf 1351843) (lf 9298185928430976794668) (lf 1351843) (lf 1351843)) (node (lf 13490512069) (lf 8191345235418162102280) (lf 13490512069) (lf 13490512069)) (node (lf 2007157) (lf 108859034009670) (lf 2007157) (lf 2007157)) (lf 878300894926897196))) (node (node (node (lf 11208351879) (lf 9297861658262689251352) (lf 11208351879) (lf 11208351879)) (node (lf 11745419407) (lf 693629112828510216) (lf 11745419407) (lf 11745419407)) (node (lf 9076798001593970114710) (lf 990868891218182156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926889590881)) (node (node (lf 99516071190661) (lf 8265096193911231774748) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622745) (lf 98416223649812) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 990869990729809934) (lf 1826911) (lf 1826911)) (lf 3211591)) (node (node (lf 103914386186389) (lf 9298113868637915480104) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953575611) (lf 6051198663690790535176) (lf 12953575611) (lf 12953575611)) (node (lf 66527500755017) (lf 8191237164420267802660) (lf 66527500755017) (lf 66527500755017)) (lf 3441021)) (node (node (lf 125906229436549) (lf 8412616116499787612212) (lf 125906229436549) (lf 125906229436549)) (node (lf 1925325) (lf 5682236762817187397644) (lf 1925325) (lf 1925325)) (node (lf 16980549845) (lf 122054381518942) (lf 16980549845) (lf 16980549845)) (lf 954870335466537012)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116999922857476160) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 9371846814931498893376) (lf 57728185999397) (lf 57728185999397)) (node (lf 14832738445) (lf 666609719254876172) (lf 14832738445) (lf 14832738445)) (lf 2056315)) (node (node (lf 106507) (lf 9371657643955939688476) (lf 106507) (lf 106507)) (node (lf 33538661720085) (lf 98415418540040) (lf 33538661720085) (lf 33538661720085)) (node (lf 1117015867253227720) (lf 666610817424326670) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3178773)) (node (node (lf 14429642887) (lf 9150341752166807830558) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026781) (lf 107764153057348) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010329693) (lf 738671710131486740) (lf 70925010329693) (lf 70925010329693)) (lf 3244381)) (node (node (lf 122606218076311) (lf 7084387488397454164012) (lf 122606218076311) (lf 122606218076311)) (node (lf 1630403) (lf 7305649318299359805448) (lf 1630403) (lf 1630403)) (node (lf 13429720636300764741676) (lf 882808888440160316) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 878300893853155356))) (node (node (node (lf 4630585349) (lf 1026937276360065108) (lf 4630585349) (lf 4630585349)) (node (lf 102266259734690) (lf 9150611991234194735176) (lf 102266259734690) (lf 102266259734690)) (node (lf 1843405) (lf 738667311682322444) (lf 1843405) (lf 1843405)) (lf 70926889607277)) (node (node (lf 113261375774854) (lf 7822194192156302082076) (lf 113261375774854) (lf 113261375774854)) (node (lf 466983) (lf 1112497969007476748) (lf 466983) (lf 466983)) (node (lf 14967070875) (lf 738668411193950222) (lf 14967070875) (lf 14967070875)) (lf 3457327)) (node (node (lf 102815008776339) (lf 9298185920734395400222) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570745373) (lf 12013535340) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876069) (lf 990873289264693268) (lf 1876069) (lf 1876069)) (lf 3195245)) (node (node (lf 532511) (lf 8265096202707324796972) (lf 532511) (lf 532511)) (node (lf 98531217821735768226848834) (lf 8117450172732132589576) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2007251) (lf 107759388131396) (lf 2007251) (lf 2007251)) (lf 1135014319085289502))) (node (node (node (lf 13221798021) (lf 1135032463510175844) (lf 13221798021) (lf 13221798021)) (node (lf 12684992677) (lf 9372081019704308629600) (lf 12684992677) (lf 12684992677)) (node (lf 14295802005) (lf 882782500026875916) (lf 14295802005) (lf 14295802005)) (lf 70927023726687)) (node (node (lf 46732801155093) (lf 8412553052910864777244) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361316282518) (lf 1112496869630050318) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105181121517887267174711324) (lf 882783599538503694) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 3326269)) (node (node (lf 51129237069837) (lf 9297996775047603634216) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100905906333) (lf 5682236760618164142088) (lf 139100905906333) (lf 139100905906333)) (node (lf 134155788124324) (lf 8117450182627737239578) (lf 134155788124324) (lf 134155788124324)) (lf 3375481)) (node (node (lf 1351717) (lf 9298276000423524368428) (lf 1351717) (lf 1351717)) (node (lf 13490512009) (lf 990866693402886152) (lf 13490512009) (lf 13490512009)) (node (lf 8121131061) (lf 999920070938050652) (lf 8121131061) (lf 8121131061)) (lf 1026927928967725100))) (node (node (node (lf 1122313) (lf 9150449835259330035736) (lf 1122313) (lf 1122313)) (node (lf 12953444521) (lf 882803942382665736) (lf 12953444521) (lf 12953444521)) (node (lf 14430150809) (lf 999876090472939532) (lf 14430150809) (lf 14430150809)) (lf 14167680482238421270592)) (node (node (lf 6641530511650192507012) (lf 9371900838335818137628) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711688377) (lf 1112496871106445348) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 999877189984567310) (lf 69825498701855) (lf 69825498701855)) (lf 3162443)) (node (node (lf 121508719730843) (lf 8486529186987256873000) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819325103) (lf 8191020976244990836744) (lf 12819325103) (lf 12819325103)) (node (lf 66527500738601) (lf 882795695508586532) (lf 66527500738601) (lf 66527500738601)) (lf 3309953)) (node (node (lf 8412526037914533249156) (lf 9150611980239078457396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794243) (lf 8117206980551277395980) (lf 1794243) (lf 1794243)) (node (lf 16443416757) (lf 8590835820) (lf 16443416757) (lf 16443416757)) (lf 1135014320561684532)))) (node (node (node (node (lf 1597573) (lf 963880284506996808) (lf 1597573) (lf 1597573)) (node (lf 10920940888539839889416) (lf 9298167925027583557696) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5302181903) (lf 7305604284502109274124) (lf 5302181903) (lf 5302181903)) (lf 8523833403)) (node (node (lf 3020136461) (lf 7379454319987958022172) (lf 3020136461) (lf 3020136461)) (node (lf 103916265447589) (lf 1112467182681440268) (lf 103916265447589) (lf 103916265447589)) (node (lf 1117015867253129368) (lf 7231817309306648477710) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3408153)) (node (node (lf 10330428896601853558792) (lf 9371720695450234617886) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064438813) (lf 108863664537670) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101321437) (lf 8117414150532183326740) (lf 15101321437) (lf 15101321437)) (lf 3162463)) (node (node (lf 122606218043535) (lf 9297996777246626889772) (lf 122606218043535) (lf 122606218043535)) (node (lf 55531042054213) (lf 738665112927502344) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826438291503) (lf 990895279497248828) (lf 69826438291503) (lf 69826438291503)) (lf 954870333855924252))) (node (node (node (lf 2483200005) (lf 1144030866671910996) (lf 2483200005) (lf 2483200005)) (node (lf 128655344124066) (lf 9298194951023394340936) (lf 128655344124066) (lf 128655344124066)) (node (lf 14430150867) (lf 7231970430594467725324) (lf 14430150867) (lf 14430150867)) (lf 68726792364093)) (node (node (lf 122893) (lf 9297933718055750565916) (lf 122893) (lf 122893)) (node (lf 1515687) (lf 1112511163147206668) (lf 1515687) (lf 1515687)) (node (lf 1810525) (lf 7231970431693979353102) (lf 1810525) (lf 1810525)) (lf 3506485)) (node (node (lf 981886983952629915) (lf 8412490009113151242280) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916399665309) (lf 5460866824533992112136) (lf 103916399665309) (lf 103916399665309)) (node (lf 59930430971973) (lf 999880489727410196) (lf 59930430971973) (lf 59930430971973)) (lf 3342701)) (node (node (lf 4362313753) (lf 9371909854331165917228) (lf 4362313753) (lf 4362313753)) (node (lf 7896134315035445444742) (lf 882780301137838088) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2023635) (lf 107760730341444) (lf 2023635) (lf 2023635)) (lf 900827139132686376))) (node (node (node (lf 4764852231) (lf 1144040757645852683) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 9298276031209849946212) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 8191246158425383026700) (lf 1761367) (lf 1761367)) (lf 1148555360443547838)) (node (node (lf 83418980840616371656237074) (lf 7822320292945868685340) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8120639541) (lf 1112511163281424398) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218653) (lf 8191246159524894654478) (lf 139103322218653) (lf 139103322218653)) (lf 3547567)) (node (node (lf 6241361941) (lf 9298023796645367906344) (lf 6241361941) (lf 6241361941)) (node (lf 4362592315) (lf 7305550239107557474312) (lf 4362592315) (lf 4362592315)) (node (lf 135255434215622) (lf 990876587396923418) (lf 135255434215622) (lf 135255434215622)) (lf 3473785)) (node (node (lf 55528894341157) (lf 9371846805035894243374) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646729) (lf 999873892657643528) (lf 1646729) (lf 1646729)) (node (lf 7852564565) (lf 120954869842012) (lf 7852564565) (lf 7852564565)) (lf 878307492130979886))) (node (node (node (lf 40134926082057) (lf 9371846792941266337816) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417385) (lf 990890333439754248) (lf 1417385) (lf 1417385)) (node (lf 14430052505) (lf 76974404730892) (lf 14430052505) (lf 14430052505)) (lf 3383707)) (node (node (lf 7822230220957683957892) (lf 8486511165991677591580) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9150449853405299277976) (lf 98417297424420) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105785658228184424664121374) (lf 78073916358670) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3293515)) (node (node (lf 121508719730829) (lf 9150620980841263448104) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325167) (lf 666607520231620616) (lf 17114325167) (lf 17114325167)) (node (lf 13282128667113555558440) (lf 990882085223497764) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 878307490654584856)) (node (node (lf 3154452519) (lf 8265006138411358617658) (lf 3154452519) (lf 3154452519)) (node (lf 1679437) (lf 639588120282644492) (lf 1679437) (lf 1679437)) (lf 974935) (lf 954870335869190202)))) (node (node (node (node (lf 1335443) (lf 1035937878545055816) (lf 1335443) (lf 1335443)) (node (lf 11342766245) (lf 9371900862525073948744) (lf 11342766245) (lf 11342766245)) (node (lf 1695943) (lf 693631315676971020) (lf 1695943) (lf 1695943)) (lf 16980598971)) (node (node (lf 112161729912964) (lf 8486258964412544385052) (lf 112161729912964) (lf 112161729912964)) (node (lf 103915996881045) (lf 1112473779751305228) (lf 103915996881045) (lf 103915996881045)) (node (lf 6241869851) (lf 693632415188598798) (lf 6241869851) (lf 6241869851)) (lf 3277083)) (node (node (lf 101715094446217) (lf 8265042151815214858270) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738221977629) (lf 135804451029084) (lf 35738221977629) (lf 35738221977629)) (node (lf 1859683) (lf 8117450179329202356244) (lf 1859683) (lf 1859683)) (lf 3293535)) (node (node (lf 999903581552459926) (lf 9371810775139363586092) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681115943859833552900) (lf 7305757404690416893960) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13503584176538181550126) (lf 891820486949388356) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1144021518205829148))) (node (node (node (lf 10000343173) (lf 1144031966183538774) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 8412724220483030745172) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262509879316) (lf 846753702739410956) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 139105067049149)) (node (node (lf 10134659219) (lf 7895990175650529263644) (lf 10134659219) (lf 10134659219)) (node (lf 1466535) (lf 135799082156044) (lf 1466535) (lf 1466535)) (node (lf 53332555767837) (lf 846754802251038734) (lf 53332555767837) (lf 53332555767837)) (lf 3424567)) (node (node (lf 1946378261) (lf 8412499016312405999656) (lf 1946378261) (lf 1946378261)) (node (lf 106115557138605) (lf 7305541231908302716936) (lf 106115557138605) (lf 106115557138605)) (node (lf 107598678058756990325784612) (lf 81372451274772) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3260783)) (node (node (lf 794649) (lf 9298167914032467279916) (lf 794649) (lf 794649)) (node (lf 57729259987013) (lf 891787499989942280) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056371) (lf 999907976175927366) (lf 2056371) (lf 2056371)) (lf 1026927928699289640))) (node (node (node (lf 10134560903) (lf 1144052856904466556) (lf 10134560903) (lf 10134560903)) (node (lf 1564847) (lf 1112466082901360648) (lf 1564847) (lf 1564847)) (node (lf 14967038163) (lf 891789700623810572) (lf 14967038163) (lf 14967038163)) (lf 70927023841345)) (node (node (lf 99516339626131) (lf 8486403079600620503068) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825541145) (lf 135799216390158) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811344028) (lf 891790800135438350) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3260741)) (node (node (lf 33537050976269) (lf 9150485872852442087464) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228341791) (lf 639585921125171208) (lf 4228341791) (lf 4228341791)) (node (lf 1108012517094375590) (lf 8117414159328276348964) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3219847)) (node (node (lf 125906229436579) (lf 8264979113515059462196) (lf 125906229436579) (lf 125906229436579)) (node (lf 99740291233317385855844362) (lf 74774173548552) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 16712114405) (lf 122053039292510) (lf 16712114405) (lf 16712114405)) (lf 1144021519413788718))) (node (node (node (lf 92919001325701) (lf 9371954879332323426328) (lf 92919001325701) (lf 92919001325701)) (node (lf 434227) (lf 999897532694511624) (lf 434227) (lf 434227)) (node (lf 15101239449) (lf 5682263785514463297550) (lf 15101239449) (lf 15101239449)) (lf 3195149)) (node (node (lf 5838675991) (lf 8486529180390187106332) (lf 5838675991) (lf 5838675991)) (node (lf 12685107355) (lf 891816092325429308) (lf 12685107355) (lf 12685107355)) (node (lf 140202833862815) (lf 7231817312605183361044) (lf 140202833862815) (lf 140202833862815)) (lf 3539285)) (node (node (lf 990895282651873420) (lf 9372080988917983051816) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11806492703664705601592) (lf 8117261021547782684680) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925347) (lf 999889284612472868) (lf 1925347) (lf 1925347)) (lf 1026927927625547800)) (node (node (lf 15503532199) (lf 9150611983537613340730) (lf 15503532199) (lf 15503532199)) (node (lf 7315628109) (lf 6936642381429482881036) (lf 7315628109) (lf 7315628109)) (lf 2023639) (lf 1135014320964337722))))) (node (node (node (node (node (lf 155659) (lf 1008913531800387648) (lf 155659) (lf 155659)) (node (lf 15503515783) (lf 8486403099391829803072) (lf 15503515783) (lf 15503515783)) (node (lf 1679501) (lf 666609717644263436) (lf 1679501) (lf 1679501)) (lf 13872528070710259417144)) (node (node (lf 7379454317793297612932) (lf 8264852999531353325596) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1466515) (lf 98415418376200) (lf 1466515) (lf 1466515)) (node (lf 15101141145) (lf 8117234003248553295886) (lf 15101141145) (lf 15101141145)) (lf 3162383)) (node (node (lf 14429642899) (lf 9298275991627431346204) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 135802840219716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918371161129118) (lf 8191093040436098662420) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3539287)) (node (node (lf 6375596047) (lf 9150395803058917769260) (lf 6375596047) (lf 6375596047)) (node (lf 565315) (lf 693629117995892744) (lf 565315) (lf 565315)) (node (lf 68726792429613) (lf 90168544296996) (lf 68726792429613) (lf 68726792429613)) (lf 878288799225069596))) (node (node (node (lf 872488965) (lf 1144024269602144328) (lf 872488965) (lf 872488965)) (node (lf 12416524425) (lf 9298167929425630068808) (lf 12416524425) (lf 12416524425)) (node (lf 14966972559) (lf 7305649320498383061004) (lf 14966972559) (lf 14966972559)) (lf 16846119099)) (node (node (lf 81605370723245044522893318) (lf 6641602571436743295004) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 9002857885867424759956) (lf 882803942651101196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832853147) (lf 7305649321597894688782) (lf 14832853147) (lf 14832853147)) (lf 3457321)) (node (node (lf 32437673631771) (lf 9298167906335885885470) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538661785629) (lf 12013535336) (lf 33538661785629) (lf 33538661785629)) (node (lf 15772459235) (lf 891794097059708948) (lf 15772459235) (lf 15772459235)) (lf 3178857)) (node (node (lf 253977) (lf 9150485875051465343020) (lf 253977) (lf 253977)) (node (lf 8412670172895966150788) (lf 846751504118808584) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2023669) (lf 999906876664299588) (lf 2023669) (lf 2023669)) (lf 1008913529518686238))) (node (node (node (lf 13221601413) (lf 1144037463741677664) (lf 13221601413) (lf 13221601413)) (node (lf 12684992677) (lf 9371981940512506298464) (lf 12684992677) (lf 12684992677)) (node (lf 16443482325) (lf 8117450174931155845132) (lf 16443482325) (lf 16443482325)) (lf 1139548161054572732)) (node (node (lf 1220629) (lf 7379535384781250838556) (lf 1220629) (lf 1220629)) (node (lf 1368215) (lf 806234502782550030) (lf 1368215) (lf 1368215)) (node (lf 105180088500219139439820828) (lf 8117450176030667472910) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3440955)) (node (node (lf 33537051025429) (lf 7084387486198430908456) (lf 33537051025429) (lf 33537051025429)) (node (lf 103915996946589) (lf 630578722004631560) (lf 103915996946589) (lf 103915996946589)) (node (lf 125909249589412) (lf 7231970438291049119770) (lf 125909249589412) (lf 125909249589412)) (lf 3391859)) (node (node (lf 15235063971) (lf 9371972904725949218860) (lf 15235063971) (lf 15235063971)) (node (lf 110514274869385) (lf 990866691792273416) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389599349) (lf 108860241969222) (lf 8389599349) (lf 8389599349)) (lf 878307491996762156))) (node (node (node (lf 13355835527) (lf 8412426949922274918424) (lf 13355835527) (lf 13355835527)) (node (lf 12819226767) (lf 693629117391912968) (lf 12819226767) (lf 12819226767)) (node (lf 15101255893) (lf 990868892426141708) (lf 15101255893) (lf 15101255893)) (lf 70926889590849)) (node (node (lf 117110136316053) (lf 8412670146501176623132) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622837) (lf 1112496870435356698) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 990869991937769486) (lf 69825498701915) (lf 69825498701915)) (lf 3227975)) (node (node (lf 121506572230805) (lf 8412724196293774934056) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953575599) (lf 7231790284410349322248) (lf 12953575599) (lf 12953575599)) (node (lf 66527500754985) (lf 882795693897973796) (lf 66527500754985) (lf 66527500754985)) (lf 3539325)) (node (node (lf 6641602578041397330052) (lf 9371846808334429126708) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1695939) (lf 6051171644292049518604) (lf 1695939) (lf 1695939)) (node (lf 16980549813) (lf 7382859880) (lf 16980549813) (lf 16980549813)) (lf 1008913530995081268)))) (node (node (node (node (lf 1106053) (lf 1135014321366990912) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 8412724209487914467392) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 6051225687487578062860) (lf 1695823) (lf 1695823)) (lf 8523849851)) (node (node (lf 122891) (lf 6346436651858344083484) (lf 122891) (lf 122891)) (node (lf 93091568025198314593337380) (lf 639588116323221516) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1008923978503880856) (lf 666610817558544398) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3227925)) (node (node (lf 7895918115861830975622) (lf 7379472335485979164702) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723839311931) (lf 108863664488518) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510338141) (lf 738671711339446292) (lf 6510338141) (lf 6510338141)) (lf 3277149)) (node (node (lf 105014032031887) (lf 7379535393577343860780) (lf 105014032031887) (lf 105014032031887)) (node (lf 1728707) (lf 8117306057544056471560) (lf 1728707) (lf 1728707)) (node (lf 13429788191944845393964) (lf 882808889648119868) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 878304192388087836))) (node (node (node (lf 1409392645) (lf 1035944475614822484) (lf 1409392645) (lf 1409392645)) (node (lf 128654538801314) (lf 9298185943824139583560) (lf 128654538801314) (lf 128654538801314)) (node (lf 1843401) (lf 738667311950757900) (lf 1843401) (lf 1843401)) (lf 70926889492573)) (node (node (lf 113261375897743) (lf 8264916049926136627228) (lf 113261375897743) (lf 113261375897743)) (node (lf 93696104730989123072213014) (lf 990890333708189708) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14698569883) (lf 738668411462385678) (lf 14698569883) (lf 14698569883)) (lf 3375413)) (node (node (lf 120409073901723) (lf 9371972897029367824414) (lf 120409073901723) (lf 120409073901723)) (node (lf 95509714830349899516968988) (lf 16576938092) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 57731139264581) (lf 999880488116797460) (lf 57731139264581) (lf 57731139264581)) (lf 3244397)) (node (node (lf 794655) (lf 9150539918246993887276) (lf 794655) (lf 794655)) (node (lf 98531217785703672605851654) (lf 8191237149027105013768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007219) (lf 107759522349124) (lf 2007219) (lf 2007219)) (lf 1144021518340046878))) (node (node (node (lf 1105927) (lf 1144039662764933220) (lf 1105927) (lf 1105927)) (node (lf 11611185293) (lf 9150621013826612281444) (lf 11611185293) (lf 11611185293)) (node (lf 16443416725) (lf 882782500161093644) (lf 16443416725) (lf 16443416725)) (lf 115457138711704186634747966)) (node (node (lf 46732801187861) (lf 9150422815860589019164) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543157) (lf 990869989521514510) (lf 4362543157) (lf 4362543157)) (node (lf 105181121531399715324264476) (lf 882783599672721422) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 3350935)) (node (node (lf 51131384569883) (lf 8265006128515753967656) (lf 51131384569883) (lf 51131384569883)) (node (lf 9298023808194401697964) (lf 6051171642093026263048) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1892455) (lf 8191237158922709663770) (lf 1892455) (lf 1892455)) (lf 3408249)) (node (node (lf 29140078370853) (lf 9372062976718496792620) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646789) (lf 999873891047030792) (lf 1646789) (lf 1646789)) (node (lf 8389566565) (lf 999920072146010204) (lf 8389566565) (lf 8389566565)) (lf 1116999921515298860))) (node (node (node (lf 2751668233) (lf 9371810764144247308312) (lf 2751668233) (lf 2751668233)) (node (lf 1433769) (lf 1112496869227397128) (lf 1433769) (lf 1433769)) (node (lf 16711950551) (lf 999876091680899084) (lf 16711950551) (lf 16711950551)) (lf 3162371)) (node (node (lf 7822122132367603810436) (lf 8265105201110486532124) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416524441) (lf 891811143516471332) (lf 12416524441) (lf 12416524441)) (node (lf 69825364418591) (lf 999877191192526862) (lf 69825364418591) (lf 69825364418591)) (lf 3195211)) (node (node (lf 103914386137229) (lf 9150611973642008690728) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325087) (lf 666607518621007880) (lf 12819325087) (lf 12819325087)) (node (lf 57731139051561) (lf 8117459195324550135844) (lf 57731139051561) (lf 57731139051561)) (lf 878287699444989976)) (node (node (lf 8412526040113556504708) (lf 9298185932829023305780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925315) (lf 8190993956846249820172) (lf 1925315) (lf 1925315)) (lf 991351) (lf 1144021519816441908)))) (node (node (node (node (lf 1204359) (lf 1008916280780783688) (lf 1204359) (lf 1204359)) (node (lf 89464347826474012186542088) (lf 9371954901322555981888) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 7449862223) (lf 8117261023746805940236) (lf 7449862223) (lf 7449862223)) (lf 17114833147)) (node (node (lf 81000834017453136196747268) (lf 7822176177757792567324) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103916265447573) (lf 806225706555179020) (lf 103916265447573) (lf 103916265447573)) (node (lf 1117015867118911640) (lf 7305604285601620901902) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3162395)) (node (node (lf 84122774184073) (lf 8265006123018195828766) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570860077) (lf 108863664685126) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101321437) (lf 846758100785922068) (lf 15101321437) (lf 15101321437)) (lf 3211615)) (node (node (lf 122608365592719) (lf 8412580083304722071596) (lf 122608365592719) (lf 122608365592719)) (node (lf 97926681115943860034904130) (lf 738665113061720072) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 13503584176538450182222) (lf 8117459212916736180292) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 1008913529384468508))) (node (node (node (lf 4630683653) (lf 1008923977362178134) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 9371981927318366765128) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 7305757406889440149516) (lf 1744981) (lf 1744981)) (lf 114852675792889672658419772)) (node (node (lf 122889) (lf 6862972507520915324956) (lf 122889) (lf 122889)) (node (lf 1515671) (lf 98415686778892) (lf 1515671) (lf 1515671)) (node (lf 68725987057755) (lf 7305757407988951777294) (lf 68725987057755) (lf 68725987057755)) (lf 3522869)) (node (node (lf 981886983818403986) (lf 8486276985408123666472) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139100906021045) (lf 5682227753418909384712) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930430971941) (lf 81371109064724) (lf 59930430971941) (lf 59930430971941)) (lf 3162479)) (node (node (lf 532509) (lf 8412724198492798189612) (lf 532509) (lf 532509)) (node (lf 8486430125394151096454) (lf 882780302345797640) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023603) (lf 107760730357828) (lf 2023603) (lf 2023603)) (lf 954870334661230632))) (node (node (node (lf 4764917767) (lf 1144040762276560998) (lf 4764917767) (lf 4764917767)) (node (lf 1360121175480778766) (lf 9372063007504822370404) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 12618104422856248672278) (lf 891789699013197836) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 140204243140798)) (node (node (lf 83418980840616371454885892) (lf 7896107269240841109532) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543145) (lf 98415820996622) (lf 4362543145) (lf 4362543145)) (node (lf 139103053717661) (lf 891790798524825614) (lf 139103053717661) (lf 139103053717661)) (lf 3178821)) (node (node (lf 4093878285) (lf 9371810772940340330536) (lf 4093878285) (lf 4093878285)) (node (lf 4362592303) (lf 8117206978352254140424) (lf 4362592303) (lf 4362592303)) (node (lf 135255434215590) (lf 990876587799576602) (lf 135255434215590) (lf 135255434215590)) (lf 3506553)) (node (node (lf 88255274414894044026257412) (lf 8486529190285791756334) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 745549) (lf 74774039298056) (lf 745549) (lf 745549)) (node (lf 7852564533) (lf 120953661915228) (lf 7852564533) (lf 7852564533)) (lf 1008913530592428078))) (node (node (node (lf 79791760605869319544422404) (lf 9371900836136794882072) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1581229) (lf 990866692798906376) (lf 1581229) (lf 1581229)) (node (lf 16711868569) (lf 76973196804108) (lf 16711868569) (lf 16711868569)) (lf 3178761)) (node (node (lf 7822230220957885309060) (lf 9150593952646429409308) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11585104751533025091634) (lf 98417297440804) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 105785658228184424395685918) (lf 78072708431886) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3375445)) (node (node (lf 846763051944411276) (lf 9298194933431208296488) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114325151) (lf 6051225685288554807304) (lf 17114325151) (lf 17114325151)) (node (lf 13282196222757367775272) (lf 990882085357715492) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 900827138058944536)) (node (node (lf 6912548903) (lf 9371846811632964010042) (lf 6912548903) (lf 6912548903)) (node (lf 6241755205) (lf 639588121490604044) (lf 6241755205) (lf 6241755205)) (lf 2040055) (lf 1008913531397734458)))) (node (node (node (node (lf 1597587) (lf 1117002671837872200) (lf 1597587) (lf 1597587)) (node (lf 11342766217) (lf 9371909869724328706120) (lf 11342766217) (lf 11342766217)) (node (lf 1827023) (lf 693631315811188748) (lf 1827023) (lf 1827023)) (lf 17114816747)) (node (node (lf 112161730035853) (lf 9150341751067296202780) (lf 112161730035853) (lf 112161730035853)) (node (lf 134702859460773) (lf 806234502648332300) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376087579) (lf 693632415322816526) (lf 6376087579) (lf 6376087579)) (lf 3326235)) (node (node (lf 10268876937) (lf 8412616104405159706654) (lf 10268876937) (lf 10268876937)) (node (lf 68723839311925) (lf 122057804021854) (lf 68723839311925) (lf 68723839311925)) (node (lf 6913040483) (lf 8191237155624174780436) (lf 6913040483) (lf 6913040483)) (lf 3318163)) (node (node (lf 999903581552459918) (lf 7822320301741961707564) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8412670172896167502018) (lf 8117414143935113560072) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1007733) (lf 990899677141106756) (lf 1007733) (lf 1007733)) (lf 878300893987373086))) (node (node (node (lf 11074084997) (lf 1026943873429831776) (lf 11074084997) (lf 11074084997)) (node (lf 59927477723149) (lf 9298185950421209350228) (lf 59927477723149) (lf 59927477723149)) (node (lf 12544308434414017740820) (lf 846753703007846412) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 139104664395965)) (node (node (lf 10403094675) (lf 8412499009715336232988) (lf 10403094675) (lf 10403094675)) (node (lf 1466519) (lf 98415686828044) (lf 1466519) (lf 1466519)) (node (lf 68725987057693) (lf 846754802519474190) (lf 68725987057693) (lf 68725987057693)) (lf 3506487)) (node (node (lf 1946378253) (lf 6862999535715749363752) (lf 1946378253) (lf 1946378253)) (node (lf 106115557138589) (lf 8117197971152999383048) (lf 106115557138589) (lf 106115557138589)) (node (lf 125909316706469) (lf 81372451291156) (lf 125909316706469) (lf 125909316706469)) (lf 3285391)) (node (node (lf 6510092313) (lf 9371954890327439704108) (lf 6510092313) (lf 6510092313)) (node (lf 40136939708425) (lf 891787500258377736) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859795) (lf 999907976310145094) (lf 1859795) (lf 1859795)) (lf 1116999921246863400))) (node (node (node (lf 11208302727) (lf 6198808653873847435288) (lf 11208302727) (lf 11208302727)) (node (lf 1433743) (lf 806222407751811080) (lf 1433743) (lf 1433743)) (node (lf 14967038151) (lf 8191345237617185357836) (lf 14967038151) (lf 14967038151)) (lf 70927023808609)) (node (node (lf 117110136283283) (lf 9150485866255372320796) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120639529) (lf 1112473780288176148) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811278492) (lf 8191345238716696985614) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3293509)) (node (node (lf 51129237020685) (lf 9298059825442386935848) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523341883) (lf 639585921259388936) (lf 8523341883) (lf 8523341883)) (node (lf 66527500755045) (lf 846766896878944292) (lf 66527500755045) (lf 66527500755045)) (lf 3375485)) (node (node (lf 99517413531813) (lf 8265006135112823734324) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695949) (lf 74775381508104) (lf 1695949) (lf 1695949)) (node (lf 16712114389) (lf 122053173510238) (lf 16712114389) (lf 16712114389)) (lf 878304193998700596))) (node (node (node (lf 110511187370117) (lf 9298185917435860516888) (lf 110511187370117) (lf 110511187370117)) (node (lf 483379) (lf 999873892053663752) (lf 483379) (lf 483379)) (node (lf 16711852233) (lf 6051198666989325418510) (lf 16711852233) (lf 16711852233)) (lf 3244301)) (node (node (lf 5838725143) (lf 9150611967044938924060) (lf 5838725143) (lf 5838725143)) (node (lf 16845873339) (lf 1112510066856788028) (lf 16845873339) (lf 16845873339)) (node (lf 140202699579551) (lf 8117261028144852451348) (lf 140202699579551) (lf 140202699579551)) (lf 3359063)) (node (node (lf 990895282651824268) (lf 8412499018511429255212) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953575613) (lf 8191047997842755108872) (lf 12953575613) (lf 12953575613)) (node (lf 2056427) (lf 90167202086948) (lf 2056427) (lf 2056427)) (lf 1035935126880305176)) (node (node (lf 11745419427) (lf 9298185936127558189114) (lf 11745419427) (lf 11745419427)) (node (lf 6241755149) (lf 7231790286609372577804) (lf 6241755149) (lf 6241755149)) (lf 2039929) (lf 1144021520219095098))))) (node (node (node (node (node (lf 286739) (lf 1026927930309902400) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 9150485886046581620800) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14832738501) (lf 666609717912698892) (lf 14832738501) (lf 14832738501)) (lf 16712114361)) (node (node (lf 900812294652502150) (lf 8412426952121298173980) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1482805) (lf 135798813720584) (lf 1482805) (lf 1482805)) (node (lf 16711950489) (lf 8191020979543525720078) (lf 16711950489) (lf 16711950489)) (lf 3293455)) (node (node (lf 10671546503) (lf 9372062967922403770396) (lf 10671546503) (lf 10671546503)) (node (lf 1548349) (lf 107764152893508) (lf 1548349) (lf 1548349)) (node (lf 9371954918370892693662) (lf 738671709728833556) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3178845)) (node (node (lf 52228882915343) (lf 9297969755648862617644) (lf 52228882915343) (lf 52228882915343)) (node (lf 581699) (lf 6936714436824497684488) (lf 581699) (lf 581699)) (node (lf 13429788191944845590604) (lf 8117450201319434911804) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 878294296783290396))) (node (node (node (lf 1409359877) (lf 963886881576763476) (lf 1409359877) (lf 1409359877)) (node (lf 828755251310133384) (lf 9371954905720602493000) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1843407) (lf 8117306059743079727116) (lf 1843407) (lf 1843407)) (lf 9372081034554964132026)) (node (node (lf 95668115988614) (lf 7084324429206577840156) (lf 95668115988614) (lf 95668115988614)) (node (lf 9002839869819446395028) (lf 1112496869495832588) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967070931) (lf 8117306060842591354894) (lf 14967070931) (lf 14967070931)) (lf 3408175)) (node (node (lf 85232590831888008332066826) (lf 9371954882630858309662) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570810925) (lf 12013387884) (lf 68723570810925) (lf 68723570810925)) (node (lf 15772475619) (lf 8191345242015231868948) (lf 15772475619) (lf 15772475619)) (lf 3309929)) (node (node (lf 4362330137) (lf 9298059827641410191404) (lf 4362330137) (lf 4362330137)) (node (lf 1630279) (lf 846751505326768136) (lf 1630279) (lf 1630279)) (node (lf 2056437) (lf 999906876798517316) (lf 2056437) (lf 2056437)) (lf 1026927928028200990))) (node (node (node (lf 11074183301) (lf 1035953271707844708) (lf 11074183301) (lf 11074183301)) (node (lf 11611185293) (lf 9298276029010826690656) (lf 11611185293) (lf 11611185293)) (node (lf 14832803989) (lf 8191237151226128269324) (lf 14832803989) (lf 14832803989)) (lf 139104597278908)) (node (node (lf 29139004497941) (lf 7822257242551085383708) (lf 29139004497941) (lf 29139004497941)) (node (lf 2023591) (lf 1112479277443743758) (lf 2023591) (lf 2023591)) (node (lf 105181121531399715726983196) (lf 8191237152325639897102) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 3473723)) (node (node (lf 51129237069845) (lf 8412553059507934543912) (lf 51129237069845) (lf 51129237069845)) (node (lf 139100905971885) (lf 630578723212591112) (lf 139100905971885) (lf 139100905971885)) (node (lf 1099004218327990436) (lf 8117414153830718210074) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539315)) (node (node (lf 1368227) (lf 9150620983040286703660) (lf 1368227) (lf 1368227)) (node (lf 1646791) (lf 990866692060708872) (lf 1646791) (lf 1646791)) (node (lf 8121131109) (lf 108860241985606) (lf 8121131109) (lf 8121131109)) (lf 900827139401121836))) (node (node (node (lf 13355901063) (lf 9297969744653746339864) (lf 13355901063) (lf 13355901063)) (node (lf 12953444525) (lf 806234502379896840) (lf 12953444525) (lf 12953444525)) (node (lf 14430150857) (lf 999876090070286348) (lf 14430150857) (lf 14430150857)) (lf 70926889394241)) (node (node (lf 117110136348821) (lf 9150539909450900865052) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526441) (lf 846775147242684452) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701911) (lf 999877189581914126) (lf 69825498701911) (lf 69825498701911)) (lf 3293511)) (node (node (lf 103914386186381) (lf 9298167911833444024360) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575583) (lf 7305577260705321746440) (lf 12953575583) (lf 12953575583)) (node (lf 57731273269289) (lf 882795694166409252) (lf 57731273269289) (lf 57731273269289)) (lf 3383707)) (node (node (lf 8412526040113757855906) (lf 8412724202890844700724) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1794255) (lf 7231763265011608305676) (lf 1794255) (lf 1794255)) (node (lf 16443547861) (lf 8590819432) (lf 16443547861) (lf 16443547861)) (lf 1026927929504596020)))) (node (node (node (node (lf 1204357) (lf 1144021520621748288) (lf 1204357) (lf 1204357)) (node (lf 10920724715757726105608) (lf 8486511185782886891584) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 6375989319) (lf 6936669403027247153164) (lf 6375989319) (lf 6375989319)) (lf 8389615723)) (node (node (lf 221195) (lf 6420223628153316507676) (lf 221195) (lf 221195)) (node (lf 93091568025198314593337364) (lf 806222408020246540) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1117015867253227672) (lf 666610818766503950) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3277077)) (node (node (lf 1253401) (lf 7895981169550786134046) (lf 1253401) (lf 1253401)) (node (lf 33539064504349) (lf 135802974437446) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838175) (lf 7231970434992514236436) (lf 8657838175) (lf 8657838175)) (lf 3293533)) (node (node (lf 122606218076303) (lf 7822257251347178405932) (lf 122606218076303) (lf 122606218076303)) (node (lf 1859779) (lf 8191093033839028895752) (lf 1859779) (lf 1859779)) (node (lf 110016824868412175078228012) (lf 8117459208518689669180) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 878307490923020316))) (node (node (node (lf 2483134469) (lf 1117009268907638868) (lf 2483134469) (lf 2483134469)) (node (lf 128655344124076) (lf 9371972920119112007752) (lf 128655344124076) (lf 128655344124076)) (node (lf 123159128408264) (lf 738667312084975628) (lf 123159128408264) (lf 123159128408264)) (lf 70926889492541)) (node (node (lf 927837191354310790) (lf 8412490002516081475612) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1515699) (lf 1112510063635562508) (lf 1515699) (lf 1515699)) (node (lf 16846119067) (lf 738668411596603406) (lf 16846119067) (lf 16846119067)) (lf 3391797)) (node (node (lf 837756402579759250) (lf 7379472340983537303592) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115557187765) (lf 12013535342) (lf 106115557187765) (lf 106115557187765)) (node (lf 59930162520133) (lf 999880488385232916) (lf 59930162520133) (lf 59930162520133)) (lf 3260781)) (node (node (lf 6510092319) (lf 9298113870836938735660) (lf 6510092319) (lf 6510092319)) (node (lf 98531217821735768159698950) (lf 882780300735184904) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056439) (lf 107760730308676) (lf 2056439) (lf 2056439)) (lf 878300894658461736))) (node (node (node (lf 1006706695) (lf 1117019164512288870) (lf 1006706695) (lf 1006706695)) (node (lf 12684992653) (lf 9298194966416557129828) (lf 12684992653) (lf 12684992653)) (node (lf 134705007206549) (lf 882782501369053196) (lf 134705007206549) (lf 134705007206549)) (lf 140204511772894)) (node (node (lf 83417800140907063963435012) (lf 9297996768450533867548) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825639465) (lf 990869991333789710) (lf 3825639465) (lf 3825639465)) (node (lf 139103322218709) (lf 882783600880680974) (lf 139103322218709) (lf 139103322218709)) (lf 3408193)) (node (node (lf 1946329101) (lf 8412580081105698816040) (lf 1946329101) (lf 1946329101)) (node (lf 9298023808194401697948) (lf 6936615357632695353352) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 57731273482279) (lf 882790196339834906) (lf 57731273482279) (lf 57731273482279)) (lf 3424633)) (node (node (lf 55528357437477) (lf 9372080991117006307372) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490495625) (lf 999873891315466248) (lf 13490495625) (lf 13490495625)) (node (lf 8389566549) (lf 120953527664732) (lf 8389566549) (lf 8389566549)) (lf 1135014320024813612))) (node (node (node (lf 4899151881) (lf 8486403077401597247512) (lf 4899151881) (lf 4899151881)) (node (lf 1581231) (lf 891811141637423112) (lf 1581231) (lf 1581231)) (node (lf 15101255833) (lf 76973062553612) (lf 15101255833) (lf 15101255833)) (lf 3318163)) (node (node (lf 7822230220957885309074) (lf 9371909845535072895004) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622825) (lf 98417297391652) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664186958) (lf 78072574181390) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3244363)) (node (node (lf 121506572181645) (lf 9298185926231953539112) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325179) (lf 666607518889443336) (lf 17114325179) (lf 17114325179)) (node (lf 66527500509225) (lf 891802893152731172) (lf 66527500509225) (lf 66527500509225)) (lf 878288798956634136)) (node (node (lf 8412526040113757855876) (lf 9371972909123995729972) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925339) (lf 639588119879991308) (lf 1925339) (lf 1925339)) (lf 1040503) (lf 878307492936286266)))) (node (node (node (node (lf 1335431) (lf 1026930679290298440) (lf 1335431) (lf 1335431)) (node (lf 10920940896786378440712) (lf 9298185939426093072448) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 6375989263) (lf 8191048000041778364428) (lf 6375989263) (lf 6375989263)) (lf 16980599019)) (node (node (lf 94568470126724) (lf 8264898035527627112476) (lf 94568470126724) (lf 94568470126724)) (node (lf 101716973625493) (lf 1112470481216372748) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 8117261024846317568014) (lf 1794139) (lf 1794139)) (lf 3195163)) (node (node (lf 10268893333) (lf 8412580075608140677150) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860061) (lf 120958292394076) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843423) (lf 846758101188575252) (lf 1843423) (lf 1843423)) (lf 3244383)) (node (node (lf 855771350710796430) (lf 9150449846254446313516) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926090784102505085681668) (lf 738665114269679624) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13503516619794991923246) (lf 891820485338775620) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1116999920441557020))) (node (node (node (lf 4630814725) (lf 1026938375871692886) (lf 4630814725) (lf 4630814725)) (node (lf 33538124849165) (lf 9298276015816687157320) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132995510293) (lf 8117414146134136815628) (lf 51132995510293) (lf 51132995510293)) (lf 114852675792889672658288700)) (node (node (lf 106505) (lf 7379481341585722294300) (lf 106505) (lf 106505)) (node (lf 2023609) (lf 135799082123276) (lf 2023609) (lf 2023609)) (node (lf 68725718605909) (lf 8117414147233648443406) (lf 68725718605909) (lf 68725718605909)) (lf 3359031)) (node (node (lf 981886983952621714) (lf 9150359772062875484200) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139100906021037) (lf 6936606350433440595976) (lf 139100906021037) (lf 139100906021037)) (node (lf 57731139018789) (lf 81372451242004) (lf 57731139018789) (lf 57731139018789)) (lf 3211631)) (node (node (lf 794653) (lf 8486511174787770613804) (lf 794653) (lf 794653)) (node (lf 8486466157489704943750) (lf 8117459179931387346952) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056419) (lf 990900776921169990) (lf 2056419) (lf 2056419)) (lf 963877533915988008))) (node (node (node (lf 4765048839) (lf 1135043458626453624) (lf 4765048839) (lf 4765048839)) (node (lf 1360147564766552102) (lf 9372081021903331885156) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 12618104419007622332438) (lf 891789699281633292) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 70927023841401)) (node (node (lf 83418980840616371656237060) (lf 8265042150715703230492) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362543129) (lf 98415821029390) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976811344076) (lf 891790798793261070) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3195205)) (node (node (lf 6241361933) (lf 8412616109902717845544) (lf 6241361933) (lf 6241361933)) (node (lf 4362592287) (lf 8190993954647226564616) (lf 4362592287) (lf 4362592287)) (node (lf 1108012517094375590) (lf 999883788262293530) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539321)) (node (node (lf 88255274414894044227608580) (lf 9150611976940543574062) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 876621) (lf 74774173515784) (lf 876621) (lf 876621)) (node (lf 7852433461) (lf 120954869874780) (lf 7852433461) (lf 7852433461)) (lf 1116999921649516590))) (node (node (node (lf 92919001325703) (lf 8486511163792654336024) (lf 92919001325703) (lf 92919001325703)) (node (lf 1581225) (lf 1112510063367127048) (lf 1581225) (lf 1581225)) (node (lf 15101239497) (lf 76974404763660) (lf 15101239497) (lf 15101239497)) (lf 3326217)) (node (node (lf 1237015) (lf 9298167905236374257692) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 98417297588260) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862871) (lf 78073916391438) (lf 140202833862871) (lf 140202833862871)) (lf 3391829)) (node (node (lf 990878240020267148) (lf 9371981909726180720680) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 7231817306008113594376) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 999889284209819684) (lf 1925227) (lf 1925227)) (lf 954870333587488792)) (node (node (lf 6912598055) (lf 9298167921729048674362) (lf 6912598055) (lf 6912598055)) (node (lf 7315497029) (lf 5682263784414951669772) (lf 7315497029) (lf 7315497029)) (lf 2089207) (lf 1026927929907249210)))) (node (node (node (node (lf 1597603) (lf 1135017070347386952) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 8412724213885960978504) (lf 12416524453) (lf 12416524453)) (node (lf 1695887) (lf 693631317019148300) (lf 1695887) (lf 1695887)) (lf 17114816731)) (node (node (lf 918828892453707908) (lf 9297915703657241051164) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702322458773) (lf 1112479277309526028) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967087323) (lf 693632416530776078) (lf 14967087323) (lf 14967087323)) (lf 3244321)) (node (node (lf 12416393365) (lf 9371846796239801221150) (lf 12416393365) (lf 12416393365)) (node (lf 35738221912093) (lf 135804585099358) (lf 35738221912093) (lf 35738221912093)) (node (lf 7181475939) (lf 882786897804951572) (lf 7181475939) (lf 7181475939)) (lf 3342687)) (node (node (lf 999903581552427150) (lf 8265042159511796252716) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 7822338331541218279556) (lf 8191201120230085984264) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1007699) (lf 990899677409542212) (lf 1007699) (lf 1007699)) (lf 878307491057238046))) (node (node (node (lf 13221568645) (lf 1035951072684589152) (lf 13221568645) (lf 13221568645)) (node (lf 1417381) (lf 9150612004428334268512) (lf 1417381) (lf 1417381)) (node (lf 14832804051) (lf 846753703142064140) (lf 14832804051) (lf 14832804051)) (lf 139105000128732)) (node (node (lf 10403111059) (lf 8486285986010308657180) (lf 10403111059) (lf 10403111059)) (node (lf 1564839) (lf 135799082172428) (lf 1564839) (lf 1564839)) (node (lf 68725718556749) (lf 846754802653691918) (lf 68725718556749) (lf 68725718556749)) (lf 3522871)) (node (node (lf 4093878299) (lf 7084360464600666636328) (lf 4093878299) (lf 4093878299)) (node (lf 139101174472885) (lf 8190984947447971807240) (lf 139101174472885) (lf 139101174472885)) (node (lf 134705543946405) (lf 7231862351899992031258) (lf 134705543946405) (lf 134705543946405)) (lf 3309935)) (node (node (lf 794689) (lf 8486529189186280128556) (lf 794689) (lf 794689)) (node (lf 57729259986953) (lf 891787500392595464) (lf 57729259986953) (lf 57729259986953)) (node (lf 1859763) (lf 108859033976902) (lf 1859763) (lf 1859763)) (lf 1135014319756378152))) (node (node (node (lf 13355786375) (lf 7379400274593406222360) (lf 13355786375) (lf 13355786375)) (node (lf 11745419407) (lf 1112467182413004808) (lf 11745419407) (lf 11745419407)) (node (lf 14967038103) (lf 990868890815528972) (lf 14967038103) (lf 14967038103)) (lf 70927023808577)) (node (node (lf 99516339658901) (lf 9298059818845317169180) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526453) (lf 882803943187972116) (lf 12953526453) (lf 12953526453)) (node (lf 9298154428528259072156) (lf 990869990327156750) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3342661)) (node (node (lf 51131384569877) (lf 9371846801737359360040) (lf 51131384569877) (lf 51131384569877)) (node (lf 4228243487) (lf 639585922467348488) (lf 4228243487) (lf 4228243487)) (node (lf 57731273498697) (lf 7305793448880598712356) (lf 57731273498697) (lf 57731273498697)) (lf 3391869)) (node (node (lf 125905692598437) (lf 8412580087702768582708) (lf 125905692598437) (lf 125905692598437)) (node (lf 1679555) (lf 74775381524488) (lf 1679555) (lf 1679555)) (node (lf 16712114357) (lf 122054381469790) (lf 16712114357) (lf 16712114357)) (lf 878307492533633076))) (node (node (node (lf 756688309476966532) (lf 6198817663272125448220) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1482931) (lf 1112511162878771208) (lf 1482931) (lf 1482931)) (node (lf 14295834777) (lf 6936642382528994508814) (lf 14295834777) (lf 14295834777)) (lf 3260685)) (node (node (lf 10268893331) (lf 9298185919634883772444) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393243) (lf 103366106349628) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918371161194702) (lf 7231862348601457147924) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3408215)) (node (node (lf 1302559) (lf 6862999537914772619308) (lf 1302559) (lf 1302559)) (node (lf 12953559225) (lf 693629116385280008) (lf 12953559225) (lf 12953559225)) (node (lf 59930565189677) (lf 90167336304676) (lf 59930565189677) (lf 59930565189677)) (lf 1116999920173121560)) (node (node (lf 15503515811) (lf 9298194943326812946490) (lf 15503515811) (lf 15503515811)) (node (lf 7315496973) (lf 7305577262904345001996) (lf 7315496973) (lf 7315496973)) (lf 13872528070710259515496) (lf 900827140743299136))))))
set_option maxRecDepth 524288 in
private def p24305 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cd2377c7590e25168e3a385a287b71bc41ed46ed8dde0f6a375c6ed07b51af637983da8d771bac1ed42ad8d7a0ab2336c6bb0559002e336800a9e1f0e141e0853300563be61fb8ef89d4f00fc1d04e9787123a5a0fdc5f903f539362fb8e4c9cb717e472d4e3f8bee38fa714c5f91c5138ae2fc8e2a9c4b0f0471243b787160eda1d8c38b076137be1c58dee8c9f17dc32746518bee19421cfc389073d19562fb865481870a1406142a584fe0a926fac5f91be9156e2fc855a8aa717e42a94df18baa37c26f9c5f91be515562fc85548ab317e42ac43b387160eca1cec38907390e961c483a487470e241d143a187120e82231c5fb08c516d62da8ea69d5b107c7564df7871237da786c06508463c2e12e80aa9e131664279873d8e761c6639e87189d23022c0a180b91d220252783c23f1c953bc60f285e91cdd128e2518ef09d6b101c75a4f0584be0b2a39fc71d0e7d3c0e325859887a300fc203838908860f441cf4f01881619da77fc05b00ba0b2a77ec5790b313bee2a885709df30e6477bce350b153bd601c80988cef090c04e40898d9a19da043c087001a0222708c389080e110c025839e8d7318cc26441ef855a168c70886b883cf07bc00881e69de706241654ef189421702777ce9f0b1d1afe15686d30d7d1a5e3ad86969d8715ec7614eed871210041cf4d479a8e303c0a08c369a8f04f40ab8d468cf71d6c33d4eeb8712012c1d04d8d9b0e18b46c64df9850237e2774c805101e1974405470d8e1a1cf436d4d51893e13620a6cd5118ba053460b4d51829205846a84ee792f2259c32e897a9a6b34d421b8daa84cb09941654ee580b200ec03f430585020db41824ee3877e2822436c155027e056460a486b837621b432e886a9dc31444264469585020c12345c69501a21d643454edf8afa170276ec1c304613b660068ed89d63144c75847458e8a168a76dc01703d13b6600b81e49daf04dc00a80a89dab3b342e04ed3877210ba768c46709fd1a363a4868c9d9f1a543ac86d48e031d443804ecd871e15ec1f84ecb8afa15ec2e04ec98072020a37bc1eb052e0b2a349c6930ded3b1e00e83f09d8b12ac0994ec3839208ca760c043048e027a75fc38f0b813af60e181e49287252c18489429d77142c2644eb980b2380a75bc29701e138f61238e3c8d071b343414eb588861362759c01701553ac622384d88e131d6c3844eaf8bc61902756c05901513aae2fd85f709fd3aa629985371b053a9e15d85bf0aa93a960158537041a1c9e39383989d470a1c0f5469b8e7a1a6a750c58d1d3f141c3874e9d850a0a0c0104e9b8d021632398c3ff005a0254340858a8a0f1c7439845038a0e0f9c2814e9987d20fbc2804e5f8bee0dbc72f46538bee194a74bc03f07a20e8a74ac27f01be0b8c152472b8eb61caa17bc27d024a0bda749c2b50562065a304c5f505de182236bc75b0dad3a460938e070cf13a3e34186cd0dbd3a3608e80808ecf032c14746c18ece1b022abc14b19f507ee0fd85569d170b040914e8997fa04f467d4e8781fa10c422b4e858bea182272cc5f51cb13a0e1e9842e9d0310fc2e04e7f8bc218fa0cec5ed05a6067273ac5f505de3962705c5e10c811bf62f685c91bfe180c35ace750df91a8e1568e0b0d4519c633886b4851f09ec1474e7d8bee18543274e7b8ec21bda73cc1f31cef01c410b4e758ece1d2a10bc2dd0bda085a352c7410d491b46368874f8ea21d3a736c3191cd90aa613f82a89ce718543204217842e180c738c6a50e821d4a737c27f05be0a92736c2dd0bda09ec2e581cd033b180c14686af0e9906660cc82c1033939ae2f085411cd316dc31f4d539aa604f462f4e678a32135a3a1c5f50bbe0b9430446938ec21a4a339c6730e86168a348ce4f0d21399635786929cc70acc15886510b6e1552730c0cb03a22d8a357c7610d5d397e31086528d6f19cc35b82ac9cbb01cc5b68b6507762d9a72dc2030ab139662ec86089caf16ec1654e558bd20a9a729c2810bee18842e042a384fe0a8a153c27f054d39461ac861105eb09f417a4e4f8ece1bf2726c6150ca1392e0e1822c9c930344347c6db0c8f1cf434742a184fe0a82321c6470b4e190a322c5e10c8a25562db85428a9717e40ff85290aa915162a285a90a9525464aa894d0cba2542723c2b1057e089a722c0bd0261390e02280989c83179c2a04e3f86d2194a71ec0431c0938ee02080989c7311741d94e379c4a14cc393c6dd0ae619be33787269c6b1cb436cc7490db111662f984589c67102c020816f013137de0228df69c630ab435487510d750ed61c583b49c5f0114204809a9c5b093404d46ab8e821aaa715c1fb0ab138a610185230aa9389e27c819a9c4b0e141fb853300560e62711c3f70a66162a710c4c91c3f19fc70ec73d0e19386e1c283f70a7200dc1cc4e19806e0e141cc81d51c2f1b74350c71d0d4138560088e1384863812708c7610e891b863ac86e09c1f005c00880829c1b0ab43568e0b8ece1ada704c221010537f61ba86151bf91a163ac86849c0f1d6434a46818e621c743404e05880a026a701c41f015538061f183e9085d37fe21884549bfb17dc27d86529bf717e40fd82ca9bf30dbc31083049bef10241d04df58406156a6f9c1fb0aa937c6166827b03a60c641464def80ce0eda6f6c2cd06120dea2ffc5ed0bfd) (q (ReplayFast.packedGroup 6 0x19439044e18dae3ca226dc4db07c2138243ac3ef025a08ca33bc081010607e408c40d190ea3ebc43a83b91afe2bbc6838027022202d4655841f1ede19dc6b88aef1a0e391400680451f3a02a46b286db086e3da43238d7701a2063c05c8d4090eb3e8c6bf86771ae2391443a840d083e107420d8cab1aee35bc05a84990a1a0e1c5c880391c0a093c6be83fb011a357435d86330e0e132243acd7f080a19dc6b88aef1a0e10bc6be8d8107f618b4741870f0e16141c36c858d046a381471780391aca2e4443a80b519553a0e33b8d711c8a3aec28b8d769aff30ac05b80b3172232ac02cc0591f5119de28c84030cee30ac05b80b3172232ac20f8e828cef100c33b8aef1a0e39146a08fad1aee3d2c24e81830d2e1c546bf4fb3883e10ba6bfcd811afe143c20a8fb18c9613ca7d7c3d317213eb62018519083a10bc1e98b91016a3eac6554fa182e63e827d5c2431c0a00347d4c25d1c053e9e2058f5c9f4b0bb41134e9b87fe3a6c04a4fa39afa15e46bf4f9f84da08b2265c6330995189624d86249f2b1c342654ead879210ba577caef008301047094af18d3a1c42577caf115de30ac05b80b3172232ac01d8059083e3ab4055837107a63e527cdc3d3010d3b961cb870d098939167cf813915e22bbc7d18b911f3630ac09e80b302ae35046558d71094a391420f818d03123b927cdcf9f02723e6a7d1cf9f027202dc7cd8c2a9f3f04e46838f9f1856054c0a88d711aba102c7d0c24901393e7e0a78d069f3b01040228d071e5235927cdc4051c750a5614a80ea9f330f8c1f082fb026a006c1184875883e2e4421b8f29077a35bc1c580650eb21c841d980ab06e221d420280b7185521d66bb842f08de11946bf8d810caa044432588749f2f14642174f958102020c080875a9f2702f47c8c2fb026939961488e6502253e3e3a181e49f1b171c2ff4e9d8406155230cc0730ade085a0fec0211d3a07f416546178c2e18641f84f8b801a005c0f64f898c2a18fa7c3c5cb0c053e1619e83809e63019479842d78b9e0b5c18e87669f07017c1d9846f01013e061b98e4c945710047534a2986923a524adca2912b625642ae8956945328ac2b58565145128ae518856114553dfe00683b49d77126475d46ed870e1bb22b9c5730cde1b9a7bec3750ca538b60218e2c9ef70fa474cce9909fe0dd43284f798d4a1ac2261c5770dd50f6e1ed8e1d09853dde12980ac8ddb37fc2bc86ec9e773cec2e04ef9870a14cc77c4f758956067a751c52b1d453dce05d82ca9cc7398c35e46958c361a527b7c2431edd3dc679083988327064c0544f6f84ba026c05583e3002e08b27b6c4a90afa0fc2758c0370a720e6a376c6e50dd905be24f816f1d610f2e02f838b07961c827b5c03902d202627b4c3f5086e3ca43868f229ecf18b428884cc9ebb00e47ae467782d219da7b2c6ef0e0d3d8e26e84d90bc6185c2e04f4b81723d2a7b0c62106de1942794c0351e513d7e70e83da8d0f1cfc3434f5d8486026a34cc6e50d313d6e02284091c593b9602c8f050eb63b927acc51309ad3b9608d8ee49eaf15e42c54119824204641654f55882a1aea782c0a91e0a02aa132c2e30549098e13182649ea7064c0ca82ca9e0b0dc47824f238a1a3c8a7a8c165017a04d27a7c1db00413d36158819a9e97060c7a4c49d024d3ade08f8eb69bff10446ff4ef3831a3bca22ac43108aa10ec73d86fe9e8f046c77f4f45802e07aa08bc11f022e0b2a3afc11d0ebd3d0e03482ca9e83070c7434f3f8a16130a79ec259045907660ec80209e7703ac2f580ec875710442a883aa9e733a3c1cc4f378bd20aa279ac56911393cce37587149e3b104478e40f5803607a2077c0f5001e03ba794c3f51e513cc621180aa9e5f10dc0684f2d87763cae29b83989e5310dc1cb4f278a46155234dc69b07b53c9622084490b813c8e24c84c49e3b14dc1dd8f1c9e431b8436a4f1f8a6e0f041cc4f1d8732154436a86e107593c6e1b586948ceb1b8433a4ecf9d9e189278cc043049a025a789c0351e25189605c8147024d0c163128304820f0b2c08181070041160605c81268aff10dc01a83fb0b0215fc265870d1d213b3e7678e908bcf179c2a14f1788ba0ec278aceff00fd3c4e2c58e351d21390e2048e429e23090c717476984a63c1a364c6c90ed13a960ae802d012914fe29e853f0b813a4621b839a9d0f08fc0f44e638e7e165a71bce07093638dc0934e3984b20b2a71bc0090d7537fe2a883ac9bdb0eb4435c5970ed71cfc3734761807a088403f4747893a1d1a3afc0bd01d91d6e10e822505951d66211806501511c9e1c287268ea306fc435474987823a92398c08b0e611d1e0168e90833b172c0ce4745878238da3a0c5f31d0d1cd62fb8e628e43108471c4397870a0e5a1cdc38507350e561c2839487330e141cc44558be61152369c5f31bfd18062f686008c0b17b430246038bda180a22bc5f308ad19362f7864c875f0e1c1d743ab870e0eaa1d6c3870759049e0478126851b09ec146429184f60a42052c08d01491b361a98dec812b022c04a46c98da61b22336c7510cd91b2e36686ca8d3b1b3434e46898d9a1a22375c75b0dd51c0e39087028df31c8437c47238e821c8a38ec7610e891c4e3b0875e8d871d8436146f38e3a1daa372c7490dc91aee3ac86ba80171d6400546f18eb2) (ReplayFast.packedGroup 6 0x40fe14d81e69ccb0b447324ecf806a3b3a789c3fb1e2538de0478e36a023175c8084f1d806e3c722bfc3d90afd40362e6900c9f53171c7d44f8585be3e12796c0371e593c7e0148f1e9d2300d4748419d84f6067281ec3671ee5401616990049fa309147e84fa188163e8204ec40501393ac61fb8eb09f0f0b4c7c3416f881605ba752c3fd1d493bde1fb8ef707313fbe19e8feea0070cfc8014fb9808a3ee21d2c40907491626171858894531794514503b8bb6182281cc3bb1bfd40de02f83c91c1140d624c84f0a067142c7d850318bd21502390c38b0e4137ce2918df29fbf011c7ef502f84a6392a816c3c51d4d28ae1e78a2aa04f100c28c8fb29eb3127c7ac501b894a05ac26f4f6982a63da217cc24105f2096c1154cc185f208ba620c23b01292e9e8138c41174e33027e6c4031f992e9e80d8059174d33060598cc09c1300f4704502b8aa21c9a814c41b0765409e80d8ff7174d40963a786c4a0470364010501ba03602dc6204ebf871a3afa80dc0b520353d2e09d8f4aa0430e1c24c840f0d7537de1e68df6a03f0efc376501d8a560e7280dcfab19810c1601f83c5073d04b60968304a03301142218fb89eab12647aa46c9877e37fa326c35d0c260bd4364864ca02f02f4097501588be1402809c6110c6d18d62e686349a8f21b46a34fbb89d23eea808c0cd09763e8a807c5eb01ca0992806c32703a60a3231ac5850c220c5431a500b888e0a92804c48101d51b462e586d0a00f07cc10850058b960a32801c2df0bca0a8a7a1c3730ca91b463688f428e271c4c3a6500185c217a40f082a69fff0d9c1c04ffd85ca0a927f9c2e50bbe0a8a7f7c5eb01ce39ba7f6c3ff01293a3601d8e8c9fcf192422984fe9fcb00f4149822303c93f6e2528f909f3318f42e04f17893e107478b4edb894a05ac76d42638596098c17c822a9f27058c7c94f178a2a141276dc2fb02653ae60b38f99013909460218251013d2bbe1c58aee9d2b101474542a185c60a82743c4211e2d36c6180822a9b57014c6ff4d9987da0082518c2370129281608e808690df177c74a4575846a09e2213c4271fb63ae405a8bb0884f15d42138e871d722ec46d58fe7140a3f944374a05877e36647988959816a332a437c27910de3664798895890df09e46d88db31b560e9c2a8886f12b3332c0588243189521be70180ad00c632ac2ac8959140a28d4036865b0cbe21bc5198a3105e239622bace871d722ec46d88db31b563f9c2ba8edb1b320efc2088551075a1b9c39f8ff304a6396c2cd8a050cc2288276dce871d722ec420d8edb085e101462580b11fb709746654edb88363a1c75c8fef1761281e3308a068aeb3a1c7f38eb9176209bc13a85749acf003476d45759c0236c46d58ffd1b320efc2a883ad1fda1b9c2fe866f0aea3f6c6b34ffd88363fbe7988fee9ff7005c2a583b49fdb36ac1df8f07045a15142a5895a9d0f3f9c6d98eb917620ee42168e871b560f1c6d88d99082215441d686e70e7e3fb47f98fe584ea3f927f9c279048602dc6254fed84a609bc72d859b0cba197c5074e879b6236ac74385511fe5359e1068d669d0f0ee475c8bb11b6236ac7438c4b1c7a359c10685750e4a1b847f983ad88220eb2743ceb917623fb41dc8eb9176236c46d58fe704ba380c798800d002e01346cc8dff0dce19bc2ba8571041a14ac7438d669fe70f1c6cc486b882221ac1d64eb99d7209a47f18c4b04ba3fca75ccff71d713fe601e8f409fef00e47094ff588360f2402f83b49fe702cc6654ff18a46154a7f7cccb085e10140588c4a9f7b106c7de46758cea01d27f6c0b119953fae1158fe9803604d27f3c27304da3f967f28bb1016a02dc6658c4b1c0600347024fe59fc63ae662580b31d72332a7f1c0391c093dae2058f6a9fc30b841504fdf853607927eec2451c953f6e2fe87430aea15c4104852b03cd3c2605480ab02fe094c7844fd984ba02b41f4822e9faf0b6c036820e8d7f09f41ad86be9f070bec1174ec7895e0bfc7634eeb88023baa745c5171d153ab61e9803908363e0c7564fd582b2143424c83fb0d713f4e01c82491c093f460e18fcf85f608c27e6c41b0a323ef21d6c05107593f2e28a842e9f93070c1154fc79092198c41e4fc58dba141c2c34fc39c1a0b5a7e0c40107860e7a756c4051d593efe1f0842e9f7b0f1c2174fbb81fa1b4a7a1c2d30c013bd62028ef480cf019c7a14fb988120e7a7dbc7570c050e9602283a49f6b0f4c08e84949f5f005c1154e71842239c43014fad838607b27d4c5690c053e8e218843a83df14740f74f9d80ca108c1d94f7385d20e02763cec702691cd639a84fe9e8b00347a24f6f816e31da745c41d085d3a0e1748e8b0701101e20383a49c8b011c078801b03d5002e028800a81ff03fc0614e178b9218026b7c4cf0bc618fa655c4fb13270dd432a498b9316328c65585331959262e4c585370a7233ba4c5cccb0a6a33224bfc53f00960e922c8c5911332261c18489928b2316444c5831113011646186831d12fd115627484548b1303946b743d78b120f5c2c84d7f9dfe00826bec02b00522ba26bbc5390a6a31220ebc3991c2e075a6b8c04f00a62cea082c10500411d261c287489adf17ac1534c2b985614e46374d658ce2168a6aec053082602926a0c5330a6a2ba2683c04701de03b413f8f7295df))) (q (ReplayFast.packedGroup 6 0x2dc86840bb80620fe45c8853307321b7c3418b8b016e02ec77c8095029e098c07a8b7084c700c41fc8b910a660e6436f86830176025409e814f027202cc5c580b721a62d245a58447209d02ee5c58391012202ec7818623083e092c12e81c3015a380c116906104560be4006806300c215ec0bb8281033616cc2a085a5053a1784131837f06a116ce0e1907b03da048c8228f53053a16cc2fa84510a2e123a311c0bb171600c41fc8b910a660e6436e8507083e100c125825d038602b4701822d20c208ac17c80610aee0fbc31185870ca2066c31485151eb23b447d94f0381762e2c07ac391049609740e1906b1f5a380c116822b043e086c030857b0502098c2d28540817700c41fc8b910a660e6436e8507016e02ec0598b5516ba42bc3168b5e817702ec5c5824b00620fe45c8853307321b6c32386dd0e7e141c36a80b707220e1404980b316922d742bc90af21b218a410480f520fe2d5c7818b5ea0ff107483f4f039cc63c0c8598b4aa0ff100c24f8f591d9a39025c8cb8b016e0e445c8841f04ba08fc0e18e4b015a380c115857b001a018c030836d21ba41fc81881e4a1bb087c54050db809a37fa86ccb91016e40ac7e68b5281eb079c07a828721b22d2c7edc16b1fb5436673180b916ae035486bc4351eb102ee11e80b721a22e2c835820901662e445c580b714be297405d8b5d20562d4a86ac157029e2da2869c03107f20e6436f80b30d062d540ab8094a1a302cc5a74b91816e02cc5ac4b8b816e00c41fc8b910a660e6436f8683171608ec77c809502aa04f40ab814f17922e945c1909d16e12e2e01883f9172214cc1cc86d50dc2434405b825d1e1a380c5c5804d1bfe2e525c8c0b700620fe48698b911c361b7c341809502aa04f40ab814f17422dfc5e2909d16d92e4605b8b90a19b090486650d384762e42868d0d3016e00c41fc90d5012a19f436c8e1b21a1435605b8155027a055c0a780b3169e2d545a4909d1695434e05b823b21a302cc5a640bb83860be4835821b0716070c023906b043e0b2c03380ba9fd30bec7c1822b07de3fa237bc04720e6005c03086f6a19f08a409a509184fe42427efc13d02ae324484e8ca68037011c14d903f1fbe006c0e28e4101e543367c983ef1f0541fe11f825d1e0e359c83f432d8c5e0de419650cba1862f641dd8bc0a1870f0486150c985020a0c1194ef98af23be242fc89300da217a863c5772189412e125904a9ce30b7473850c584ba3c1a861c3bd1b81360629c85331b010f7600b81eb1ace092c1ee82a4a18329045298669142d42fe20b86ba87b710541ed50bd8c5a163285dc74303d542e636d864701ad42de29c80d0a16b005c0088080a167094c83043db8c5a15e41fc808b070a142c24c8f5507b61ca41c990ae9ff316e431f4a8384423fe2540ca8315020b2a2bfc3f90c5a05742bf50b188061372857c5790b0d42b61e989a0a15714e429980d08aff15fc2c350a9847608f465050a79f8a0e62852c23f0461056e2bc815aa0ef14e483b8e1a82b718bc0ad8e9aa07f092c81f4e8f99123a3c66f50a388ba10842804e81888a3a02850c1571dc318b4770509f894a05ac26e4edf96e210dc5e44ec384663b0c76f4f5988063d6279cc0950a563ce284ec2fb1ea1388e2bc8e22a05714cc1fc8031077640aa265c4370932132a84dc015001a03c284cc15d0c5a3a6a75bc0471d6d41562079054a12f0e3c0e28020a12b17842a45093823a111c24a509185be0b2a767c49b1d9d398e20a9054889b113414f80f095e315e47314625a11a2bc4312508f9d3e0f5a845ce1b0a7208e4845508d893610dc0a384c481df0a5c077508b8c6641da1eec3e707ba403c51484d6854b403c15285e509b5422621b882a9c3317d42494007805604441458151000e386205dc0bb0041421e2bc8f54800f001c06750858af2104435d50838af210443754f2f9e521a3c797508186d21952124c2491bf116362bc858ca0ff0fa4055507d852e391283dc1c3048a0a4c0f644f1811e127479984f0a0f30d140f550778dba141c1eb50758a723bda05fc0bf004141ce13f828303d53cae01b8f2aa0e3058c09a506f82020b2a835c1c320d541b63708dfe821b045405d810c825702ac1f283e9084a008411980a7020604aa835c2451fbd41a60e18e4b03ca07a42bd9030a0cf15e477b505f807a088c82f43b788460eda797c1410056044405c8f2e9daf10940c78ed6825b04b4119458182761602365c6cb0e65419600380d4a0c71c1c7ea506183860bec122822aa0bf0a5c0f2468b82223d2c09d80b90d15163e283858e89e3060c24e84f08d37023c24e869b1e953a867ea86331d413ae61248eb8a0bb054c21b8f22a0ab023c82a504989564122095c36d0256066a7a8c4a51ea133f60a7813d02ae33f27a7c1e31e9d03d600780f4a0b7087c14b81e682970fe4018814b0992387c04a419380c2064a264c49b02961322782c0631e09416613080ac876f17e42fd8065076d3a3e7948e8f1d49415e0ab8f22a0ab127435d4f8b83ce3e2c13680aaa0a7014481c504b843e412a828c285050204d2277c6ef09dd413e05e8047053603ca78dc2311e3608b27d6c04705363eb2826c013003e0792825c29303cd412605e8136a08f17a415150458bf604241655043869a04a41a8504185be3ffa781c4151e05) (q (ReplayFast.packedGroup 6 0x3bb2829c3f520b91cf6034902889eb13d439e859482cb111c28c84a502ca136217fc4af05fd414600680691e4e0e822bdc57b0a853f2e20e8fcaa05b063c2824305a05a179c18244f98eb23ecc27c8f9c89930ff4264452983fe14a42ad4fb781f21afc7db4215851a3de410a429185a2032c148504f81560dc4054503fa07e317c0a78d28a07f054c0ab8c048c27184c17a4f0182d23c02815c06508460ed24eec9dd032d3d6e2df85ad050609fc12680431eb615040f641d5806607527bac24f02f13b5e15c82bd05020a140978f7520a13b461108ed093ef12ac76b49dd82d627724f9c5d120252776252905093b70a0413f89dd13b627dc18489e893b70a0413f830d063a276a4eec28104fe27744f9831114253eb67d68c2285ff02f417f90708c8f056432350298a4e155280fc15318892e6e1208b9a85270a4c1bf82f29c573de4146466b8c620de43354e239df2388c000906d0e51152e7158ff10a9607a274cc2390c66309a5c5cb8b0dcd395e1278e2e854b0b8c152445b87d2144c22d8e988cfb395c33e46c980a21b227c1c25d04820bec1154e8f83063d2c24e8e8e865b054414582390c5e0cb2759c2fb1f0608ac1f48eb28ae70ef429b8551041a15cc8294feb817a41c27efc0510822407a7e8c3fb21793ec60688f219c4a3c8482946cb8c5a42ba33ac2411f050eb62a883bf041a14d42b983ac87af0efc028820d0cea37fa196c32d0d960f5a7d6c23918653e6e16e82108c8f18cc26640079c361b6c323853907ee08e40034b9b894a05ac5cd4115805a0452507c3d31d1921de50781b910ed28c60178a308d3b1a7438f4f999c6e1c1a7a3c53512651f0e3e181d10f953cee2dc86409e7314d450240cf806605440674983930624c40e889b4819f0a2c0674f2b8d960cb278dc23d047635620eac28b03a93c5678a8bfd0066308a78ac02f005a33fa25bc4b707291ce639b87390dae1b941cc80011bfd3c0e1bc8a149de314dc6e74193884a064a54cca9b15320b2a768c03d01fd3a3e34b871509e5395e36c839a9b630a840434d55827e30ea499c9bf126615944e04ba5827a3552594c25d048209e2593cb2716520b2a5c5c73f0b2906760e8856b03391cc60a78730940b08ec2bc87308c7718ec7cc4a03848208b23b0c5af1cad15fe24f8eaa82370c7445940f582ae04f45bd401b816615fc03c801b197a03d41fc80310722055404a867d0db20e642958a831315019e1e384ab17161c840c88066803702cc08d824b01ea01e41fc80310afe088400d8c8b029e025433e86d9073214ac6b38622823702cc08d46df9eea04d2292c34501e1046e5d280f500f20fe40188cad1e561b7c3418095029e046c64540f5816603d211bc221007a070c7788a8281eb15fc07a8a05046a2e9403c83f9006232f411b8cad03862a0c01e822119ea14ac0f283990bd21b5413286e10ec2013402f8dff19ad03d605980790a4a281411a8391191603d42a2898b140633847b48ce919ee14441e98517143d280e03c8525012608d41c8854513160f4c28c8a0311b23804198826f045d280e1e98519143e06fc5014525816614926bfc0531e39086e10f821b0595354612d8db0940b02cc03c80b716b619bc03c80b716b62b6456b8cad046e281465e4cb180be0f248144ba580f202cc6774b9b85f63faa5c8c3ef09bd2e2e28b90a28237055408d8cbc8aff02cc2bf4ac78a2a35422bfc0790a4b02dc5ad43dd8392040479d411b827a055c64d909d19c102ee20c849d030e3ec203cc07900b202ea03cc11b00f20fe401883dd0a663be41cc86df0d0602540598155197d0f76059803107f2046c05d80790a4a2b1c2bf8155012a19f436c83990a56088401e8e8f08060f4c28c8e09010e10bc09083dc958f02ec292866f844216ca292c11b00f20fe4018857f02aa025433e86d921560e6208dc0bb00b208d405d807902361494110803d1506070c0f285e904ca3e6a292c0bb00f2046c11a8391044200f407f8a830386079482f85e90a8216c41c785b70a4a3c6c11680bd04b635fa2bfc0b3197515c601d80831e8e021a08dc0b3215101e605d805900f1006e12583f900620e4400d903f02723ce203cc079049603d405d4115829e025203cc0b304820e442a280790176262c85640ff84fe0a0c0f240798176016405d823500f203d61c8822120d603fa03cc0b3017608ec07a807918fa0f4c65781150a9a15447fa8ca4822b0e442a2803107f214cc1cc86dd0cde141c11d90af0ae232c4331857f143e14646534079816603d41c8854500620fe429983990db6387411d8fdf00f223640b181711922329c24d8ee1196101e611d8ac5158e02ec01883f901ea14cc1cc86d50dc208d41e48ca5022a01e4104902b195d01e601d8b8b00f201fa08ac04d1bfe32ba03cc11b022a01e416581c704b208b4103857b0aa52e2e12d837d04f128162d9822507a63a3400b82f91dfd16ce1e98a0481eb08d405d839101ea16cc07fc221007a2a0c0e182f91fca079413f829d0a8216c42de838f0a4a3c5477f80211fa203fa311c3d31c1103d605d80f50b6708ec068426387a63a2a07ac22120d502ee1fc8031016e2e4429983990dbe1a0c05d80f51df202540aa8ba481eb02ec01883f9172214cc1cc86d50dc202dc11e8ba501ea3c3412e8b9b21b6380a07ac23d0176) (ReplayFast.packedGroup 6 0x73c465490f8a06097c4a484b9132123de32e890891eb23d447b865711f10f86137895a82f30c4c06f817902ea0a842058e2c8627222c18980df207a405a189c313053d0a9614f825702722e441f082a5207d0f865d08139111603647a8813507c2243a5c8c27502722e425d0c27502722e4412b8c0e854b12141524b919e32025c07182a094a33c6471d82a0921f04e412b890f05423c6481f490f8272222c171827f01b238ec4878883149e4242465c1f31ce10a7e171829f111609d41378fc90545228e44f807111bd0a7e78d811d1e36038c13a80df012e095c445829f18762e8481e80b11fb232ea14fc5a50b8617942ef85e917223c6c071827501be025c80783a3053e036413b826f04ae222c171827f1146243c84888cb149f405c09a8a511295232e2e185e50bbe17a45c88f1b053e095c44580df201e038c1d1827504de09dc04b8d471147293c4658e7911453c6e137827511163f241504b918bd209dc13a82e317220a846b38e979c12048a5c8d00f0bca09bc13a888b01be08bc1f18b909197232c1c98dcc9cf3109c78d8fac914722c44518e791119373645588c7062a23a26aacc2b189135261f1822e91bb238432b88dc8ae31d6c2b84c21847e3f22607cc0f1aaa3062607c13d02aa35225e9cbd31b1a2e8a5e9c6310c5e367a46bc8d311be12e446b4a55816e2f4a528c3e71e09293e46f88c5062a22a24a5c36712952936281825f173d236e46d85630ade226a46dc8930aca236a4ffc3890a8127ee2fb8369212127e632e866314ad26463318dcc84af09bc12b895b911609d47e4494b8dbe065a487c367202e351a481c8dd113a159c481431385c60c4a195ce9702450c4e1e98122829b0534448889f062a22320a6c503029a243c195831312952526281825f1162233418a8b9e9217224c2b588dc91db2a8c4ad425785c60a8c2d485a50542037c06c80e320063fcc823888b132242441b3836906ca04bc47682770aaa08d404b890b04ae27e447d8a4d149e29441898657174d095e4a48565128e226449d896f12e2184418981f70b26095a4a4c9fb14aa25b447e89d714a61844189859303ea095a485c9ff174e30842b0855d113a25244858093024a303a610cc210ad625d432b89769843240c4b98093039e3082551caa30abe15b42b4897295472a8c2b1856712d92a8e4b5856f149923b613b82a101be0b8c15185a901c6400c7f990470aaa09d404b893311da04745d18535184202dc5c34991911609d41378faf0542222c55181c70d4d23b64c8855d0ad623b24c8c9cb11620c5c4c84ad3926215ac4dc4ab39206158444e49ff93fe0c5419588910ad623324ffc9ff0626227c2b5890493ff27fc2b0894a91df29545298659147d1b7e36f812e90db21b4465c8ff11960c5445741ff83fe23ba551c01f07da2a8c13582329547007c00c8aa304de081a551c20307da007c11948ef840a1a9a095c1c700c604aa476c89b126a0cac4ba488b86c63dca442c0b315a1220e4418aaf02b22a8a441c15702aa2bf2276cab301662b4a275c64b1495097e12f84eb11da13b447c44eb89d613a4477425f910a220c273888a814f018c12f80a6a04722b445984b911551a9e071902285eb1b04309425786b2095c17a86c30d4d3d9e1fd8f669d7718b475d50a3878e3a2a831c3f90731402e30e864e8cfb14e433e4a0f80be283a4bfc53f12fe17042f581ec9c6338c412a4a13878201e24acc5390a6a36724aac98b12b202d44aa492587f6126c0478fde9233246450981ab124924660df81ad123125565d785351d8516f62d38954896316f42db84b092b325645d84ec3971202d465149e187f6278274ac56d1b03074406849e189322bbc8314987879a3a2a4c0c3d31d2919f611d867c86530f4c7b14325810e020c02e8118863f0c7c194832b064a2782194c31f13320ca44c0431f863e0c8c18d8986937b379c6c08dae93670b9480549b184fe0b84165491386ce067a488c3031d85243e48789b1122213b44de490f9366243c2738912936713a427589b2878b00fc1e2805f0109427685b8d88a11b055c0a78d128c4b0fd431249df8cbe277a33ec3f90cf927ce18889f28d970fec3654e238776388a82ac38720a942161fa908c889b011c226468b804e1a2a82bc3fd20ad3b3e1fa8ece9f970bac74242918bae0a42309c35d0c253d8e2018fca9e13070c852410d80b60432748c3f51d2132e620a8f088ddb10443764c3d87de3d8a5d1ccb9187a01645d14c3d816e30f47d58cb8a09318741f84e1199563d0c0564cbd879a384265cccb9080a32f265cccb9197b30f40598cbc9dbb0eec00d4cb9997a02d47ae8ba287af00a41eb4aef870e4212180c3c715dd06460c88301209130e62de8542973f3b7461c84051eba3eac5cf80b51971112e1e68fb880930124225507f80923f0276ec0b31dba32e280cc3cd20313b7605b8059173d12de299857907ee0e1439586d70dd612dc8574e21848a3b720a5c62d029536ae0ae8e211d4928c60b08a308ed736ac3b5907b8aa215e42088596a0f341e40f4507186e61942836cd771845417600780150105277e32b865d142519f6018867c86430c8450b831913d90c86190832713bd30ae82e8c2a8cfb19f404a506ba0ba417e2138535184541762998537185926864df89a10ac62702225c3cd0896)))) (q (q (ReplayFast.packedGroup 6 0x38c0a6833b067a025c03b807d01b201ec197833f05c609fc14f8517025605e40e081d9156d04ae80b812b1836307c316892b034623fa095c14111fe221c0c18c690c5a31b203bc07d014e038c0a680d900f601dc19d833d065e0b8c13f812b012e2abc0e0811d02662cf20e0d0171fd6252c77983e707d60afa099c097155e0e8c6228c15026605e44a58f531d16107403183df03f904ce2d085690a2e31740c1891d0782317a095c07d014e038c1d1814d053601ec03b833b067a025c6308c450a72309a053c07b00ee053419d833d05c60704091832b097a096462280a70a66317a053c12b029a0cf419d82e3024612f403b807b04b230041958c4500fa1d0c035832f067e04cc0d188fd11fe319432b831513f6087413782a5014d04ce4948887125604ec60a81331d8a12bc71f8c650cae24b22d0c1ad036e221a2b4c8f103462482095c2e3024601f4095425985c6048c03e82590257053419e832f05c604ac02c800f12950966171814d00fa01ec0e081230e8615a4316837d029a0cf419d82e3024612f403d807d04b22b0c848425986760cbc095801104b208aa2b4c33b12aa0a9c2d2837d212207c419e833b097a01ac197833f04fe2554095875b054e003c2e1812f04ae0a944828217113d095e0a9814117ed070603d807d00ee053419d833d065e0cfc1bb82e3021e0a1c091832b0e8612f46308c4b180e095c01a843702a6239446980d70c6a1a34284869f0e160704829908502fe31a47628c1a897b00e404b425798c2312c603843702a622aa0a5c2f50e95029e44c88fd11fe22f42e281f3042d02460ab814f1a3501ee04882570e8601f403b814d067a0cbc17180a702460cac0a5800f00f60df402c86df19fa0a9428480b30a2e339c6648c990c4a32220a5c2e302460534095c33b04fe0df44aa82a70b4a1d6c19240a78122095c03e80e307460474284814d0536036419e832f06fa029c36f80b3016e2d345a88b5b16be2d2c11d814a814f05341be829b01b20cec19e832f05c609fc053812b21210d6e1de8078825702dc0ab8a6914da2a1c11d8539115d0246048807d00ee053419e832f05c609fc09580d906b6225c483837d014e42421adc37d00b222142b8412b80fa04ac3a18077029a0cec19e832f05c609fc091806b06b60a9c2d285c306fa1d6c02c909120ba1b7c0f88cfd11620a9410b888c86b725540914257829a0cf419d825706b626d40db88ae86b7053419e833b067e095c25e874300fa0cbc18382e304fe0d6c4cf88a9131a26744d389a50c22174c33186370ec61d743a786c10bfe222c17b855d125e24344d183671bf50d6e0a6833d06760cfc12b84bd0e8601f403b832f05c60d6c2b483930b4236722b4c4bd135626bc4c789ad0cc617347c6874f11561d8c480439d88020e721adc569116206dc4dc42578e8601f40a6833b067a0cbc19f835b053e024c46b8963074618d41c9825704ee0a9212bc093053e109c2c288db04ee09bc45982568c6b23a446388e711c615a431a87131f19258e0a6807d06760cbc0088e0104610d6e03e812b80ee0534171812b0022038c1ad812300b200f44b1435b86760cbc11d8b1904560df412c9090825701dc0a6835b04762c641be9091016609640958ce086b701dc0a6833b06b601644aa89638166329a4aac221121d16861d180e306550b1e3a9874d0e4639ec29d85a1087101f6244814d06760cf419f82e3090a01f404b8963053e0f4c091829b058e0f3444acc2b20be3552163c14d05c60f4c091829b067e0cf42428963053e0cec25e837d012626ec4aa40a7858e293c44a80a693770a7c13f841f1206424411385f904ae23ac0e780d092ab0ee400d83cd12a9258e03e83d3029a0cec19e809706fa01dc19782e304fe048c06c89072122293c44a80a7112e2cf405a8bea912f02cc05b8b54912b252c0cd842512050d6e0a682e302460a6c19d833d012e01dc5c680b7184d01f617180e300fa048a14fc29f06b5080644b81c7040208aa25ed023097a28f44dd44bd898212f44d5425792c6095c25e84b91129258e4b189670976227a44bc1c71b3208c212bc257112d28f625d89ae94770fac010499180b2244a0ecc5f50bf209dc47640c3829e347a03bc519029a0cf419f82e309b60394091814d067a0cfc26d858901ca0cec21f847f03b20fac25280c300ee243a0ecc14d067a0cfc8584077807a01dc0ec495b9aa6256c0ab8c188c4b060c3124961830e18924adc1411aa5243e01e890b9ace020a483caaf016e29da481c2c71e090afe03181fd857e0b1c0fe80aa86b723fc47284b911e10bde1ad82f692030c5c80948fb839639c2475c8eb156623f2475c8eb1132157444d48eb8aca15ac47d48e391c6198c47348db8b8e174c47348c98b92173c48248ad927215ac4e2488b85ba385a444c6630cb2241a18ac8eb11c20e4c48042a5862a0a92436c8db12050f8644480a311810c5618a856d1e690c5647e856f11310c4e2ad88ec854b242c46c40438086025a14fc29f097612f451e429f94761304520425792c213044b3414d84de053444583e304ea08ba0bcc3670335053614f848504ee09bc13a82e307c20a8c2e1900f208e400c7f9817914a20c4c152829f04ae222c26d903d08e63dcc1b48a4d10da37340a688b3121e232418a88ac9167241445988c31293) (q (ReplayFast.packedGroup 6 0x24cc4e189b5163a145431f4043829a16fc2dd85ad05720abc05885b50ca23a147fa80431da23f8c2a18a2b012e076c09989bf138a27042c9865f12fa09bc4ca409796422c4455c8edd084d010e05885b51fea16b4141828104d2010c5908b11048608cc11f8ab90af63b745158b06808716b42dd804304821902021c23f016216b42df8543145604cc0a685b51fea076c1398275055e3a1415c85bb0ca20aec04b8043085a0c4c1208afe80874304108804283b7076c5924097816216b42df823f0a8628ac13982750b6a3fd41578e85057216ec328814d012e3504476842d13b608440edcb151c462c2a04bc28104fe2c94068862f03b6025a142c2af0b5a3a1449d89d113ae27644ea865f0aca2c92058c0b1050a012c1418281047e03fe07f826d04550a1612c82851642109c5428ab905370f0400d428584b20a1456a80b315690a1612c814d0af20a14787829f15490a162d685bf0a820abc74285b504b229ac52c853300360ee45518273134102c615785ad1d0a16d412c85bf0576150c113829b050a2a8c05882a51afa29ac03c8a5881632a1456b80b115710a9615d82af044e16d42d68e850b7e150c0a6825905360a145518ef9154a29ac14fc0b115910a1615d82b9055e0af4142429b85760abc11385ad0b7e150c74282b90b6a096415e83cd11da0a1656a8a8101622ad212ccf1104af16fc2dd85ad05760ae415785b504b229ac5818e3d0a822c1c3288e851616089c5748f4711da083413a824f085a190412b42598b7e16b412c81cb0a920aec15782590396089c01b85ad1d0a0ae42dd86510b6a053402082850a6e2a8c47689331df210b413a824f150a2cac320820d04ad0a1601b82bb05720abc15e8b2115022b8c2bc85391e263bdc58b83bd1f9a2c3212cc25f04b238f4068425f9c7a2bca12cc14d0af23c3c71e8a66829b16b41578e8504b2097c142823f164616d42df85ad0a860532142c2b9057a0aec1578b27164616d42df85ad1da2150c7a38af484bf16d412c8ff51626016459185bf0b5a09cc1108fe30a862af45158edd1611096615785ad1d0a2c8c2da85bf050609fc12c842d050a23b42a1825f0a810a16141828105090966544828305020964142c26d04e608aa12cc2b9057a0aec1578b2716460a0c13f8259041a2bd471e8abd14262c2412fc04b047e079212ccb2f055e16b474282b90b76194412c8275126224e432e893684b32cbc15c85bb0ca216b44a882570c8209044988669126d095e4a88ee70cb619943338a48826f0aec15c82af057a0a0414281370a0a2a645588183042f192c287892683b735040ed421193f223ba100c3c7205507fe1e1902a83fb0a0413f893f062225120f1c28104fe250c140827f061a0c7449e41db8a722c0a0ecc52b05760ae415782bd150214d42998a6714d6012c839414d87a623b20a5c96d12ca25c432e864c826742ac6a08b02825f0ffc1fb8aa482570f4c7cb40d98ac6212204bca1713da0c244fe407b89fa0dd408486530b72118a03bc35f01f21ada021ca0d0cca28fa007c14d00ee003c1718123053601242a2400f829a04ac19d832f00f60b8c02c814d067a0cec0958043012e0a6c03b81e30266003c197833f04fe036436f80150c45036605384db08fe020c192805d01b204ba04bc14d025601dc0f18133001e0cec19e832f04fe025c235847f00860164041905d129601744fd850304be0df42768324828f078c0ed85e904fe3d3c6cc8a3b01c5025e095807703c604cc007809704fe051c1b283d3091617ec1924147829a04ac19d832f1f9104ae03b82e3023a3952071c6271d7d003e13b800e81b304f40a78adc801f0534242800f01c60cec06c832f040205341be80e3067611ec137829b00ee17a419790910b6215246a4839e801f0b8c007814d06760cf41978123097a121428c812a825f2a6409d8a968257029c09584ab20ba04d2095c99120ba04ba007c26f029a0cf4007888f0256121445b412b88f6053419e88b9012e230419f88c30b8a07043a68e7b0ea61a943a5856f05ba17b419788b50c2209f403b85e905c604ac10b821100d6072c091846f018a22ec2188673087a146c1c8854882570cf40f881f5117e17e41be9090801f025c0a6833d065e0cfc18382e302562414466889d06b239440f986c70d56095405083e11296003c00a80d9090a020c091412b829a0cfc197833d012e11ec0a381d9090a07f4183814b03e604ac0bc874b11be23143608e5083b3051c0a6833f067a0b8c19780770bd20c1c44f87871122228432b864d0b26226c2918f2703fe08142168e970a85051e0a6833f067a025c23d81fd05c60cbc18389fb08de051c0f8848503b2227c448887f06b2394405186c70d5609520ecc5ed05ba05e40ec41fd9192171447441d9918a220446a827d06b2028c07e8e308297076446788e911be2424464814b0381076646e85c50cae23440e090251ca1070616e856f0c0505e62b78e76828f0da427d89910ca605e417f8122826701dc08e900082570b7424286010c0a17242e2856f1431039601a8e91086e42e2048c091203e2ff2053ccfd04ae305409d8c00812f01dc2f48fca80fb3044622814717f901de03b80e50b12053419d82e3024600f4110847f121501ee1b28fc880ef053419e833b00fa01ec053829b01c60e8c04b8895014e) (ReplayFast.packedGroup 6 0x170c2d685f50d5a1acc35786710d821be4367876520223e8c47080c5024601ac1b6811903e20a3c4e981e70406076c5058a3512be0b3418e856104290a3e2ef89e50bb228e41478331059a282a1b6c5df13ca176451c836706da282c4fa856913e50cc62ef89e50bb228e41478a0b063a15a41bd428fa07a0c1c135c3310a3d05360f389d30bbe279413d85db145e28e42e7887301960b4414786ad0d6619c472786f90eca09ac182846d144e12e40a686390b0a09d44d4430590e6173c21a88211046287424685f3086203ec36984571f461424182840f093213cc25f8f3284d7393c2ef89e505a209ec2d484bd035228d4513846d143a17cc3a08077074e07c42ad426781f203f443984751439079e3a18fcb0b52176c0f3826b12bd079e51789e5041207442c480d104ce079a2c4c5611d3a28d22b4c2f1090e39645138667147114a626986428a4b282c291c1bf144d04be094836d025d147e72889f486f70d541bd451b84ee257a282c49f09b913f62ee8fca89db17cc156870308b1136e824865082773a240a7813a842b17540e88214827704ec60844bd8be207dc03b44a781f21afa101c5f904060b2a245c15302b22fea23fcf6d1da910ee294855b071e00821f4c3cd08023eca1f0cd9f12b235821dac1df1c950cf601f8eec86770cf419d43a38bf638620fcc3e71f7d076e0fc81da81eb053c07a8b6100922ddc1d18b7f07763f345bc43a380f22e02102c5591cb60814701439f8c9610541bec55117161b221b2c3bd00350d765248a4b0cca28521a0c2b50562067a19fc0cd051d0cf619e89990cae265a19ec65f0cb6272a19dc9cf133619944e6432b8a4a03b218ac2df05ce07aa189c4990c5a3cfa186c6171d5d0a8628780ba81bf037c15043058b9a183c28f85a283fb12640fe42bf880a0afc7ae8b86857f3eac05a8ca0857b09a405542b987f618b48478eba855f10d480e42a586820e02117c22d045e072417e8f24853f15f417e8e20850b107425383f08507413c0cd40e5850e0392140ce2f1eea390a12fc41b07ee3c3c3a482350a9a3dfc7024259880228ac291830484af0eec03c421180a23c720fec08d217d078e2e484310e39041e1b8810683b70dc483741d98ba20c74146414d8b3a167c21d414b867a410209bc5df1ff9042e2ef82e5054d04160858104822703ec089413381f610c406584570d22044a097c3390d2903fe2e7828f0d6619c437c87650876167c31b40978c963a3a021c043046a16fc2dd85ad05720abc14182bd050209fc2da86511d0a03fc09781cb0a8604cc0a58ab9157a2b0404b822b046209b4137825d07d20fbc476834d085a18fc4ee81368297010c097823505060a0411d822b04ba02cc56b4133956a08ec590412f808608d407f8283050208ac136825d025e2b140598a9c825f16fc2d6828304fe07940f3804b0a8103fe15785ad1d0a16d402182350b7e0aec7f18e3d044e38bc2a1812f01fe034457a8a6715d223b479083c715d903fe0978043046a16ec2d68283050209fc11c813301fe2bfa099c043046a38bc71e812f026616b42df854305760abc7f182271d0a0ae42dd86510b6a09fc476842d029608340e68a8b13de279c32e89ea8297010c0978239046a38bc71e81330b5a16fc2a182bb055e3f8c1138e85057216ec32885b5050209fc4b68947128225ac4b8896505a6052c309835d0b261974361893b0d9e09bc1bd894e825f16b42df8e3d0a86010c11a8e2f05760abc7f182271d0a0ae42dd86510b6a2a1412f8b211656109c10688ed0a6e25b421689710cba259207fc22b04de0d347d0863e812f025c11d823d15cd025e54e82391541010e04b80430b7e16ec2d682b9055e09fc20f85b516422cac3288e85025e03fc0328f3103fe0ed413682690a820ee40ed81e703b21574499412f855e16b474282b90b761944097809717462cac59085b500860164542814d0b7e0efc2a881db04ea09cc125854315e623b4106842d12a225dc32f897283b7268c4e489c7085a19744db412f812e010c02c8a85025e3d6c05b8ab8825f0c1c04b804300b22a140a685bf05760abc0ed855b01fe04bc590822715e608342a881e3126a25d413a81fc83b70c1c021828104fe3cc413782690b2204be2dd85ad0c8103fe5888097812e08fc15782bb057a0ae40218059012e04bc07f8a81156a00941348f31161a05340ed813316060ef483341db812e16b42df8543008609a4701800d08020f341d0412f8086016412c40ff857216ec3288043012e09a4798827304ea16d40a6857900b203fc5548a6f162a0094097824b15f618bc0aa8e9a825f16fc2d6854315da14d4106828512d6164c4b840ff812e09a40218e03009a0abc2d68e8504e616d40a685790b7e03fc2a188ed154637fc371872b079a3504097858a81ff08fc04bc04300b2025c7178256812f16fc2d682830502025c2a18541009603fa04bc2af0b5a3a14021841f0b6a016415d827f1f16089c0ec8097164a3d1c57b41d9938224dc4c289c7016315846c040978086016415d82af083e09fc7c58227057216ec3288097138a262449c88ad1b01025e021805905760abc20f827f1f16089c2d68e850b6a05342bc864b0cae197404b81d9016223b42168ad281630a0413f80d1156a2c7401489831d3627dc28a895a812f0abc2d68e850b76))) (q (ReplayFast.packedGroup 6 0x115e06583a91a310a96274884b0712004c00e85dd1062115c3c08503054a032c69085351a3d115e1c783890716122423a81fb103e20e4428855f08ad11a63f584e9109617541c487bf03a23584234812b090e1444421446987120e343c0850308d217742288839018a03ec23e80731cc9140e3c083890026007441882a50b1113a61c783890a3d044e1c783890446007c009884b02260d3613981ea82270d140ee813710de1efc06280e70f020b5441885d3022606f442141138f02120c2368073022620e217ec01f00260bf4274874303d90bf617a838f07120ccc28f82fc86670fb400f8ff306330ccc11842fd8d22212c3e784bf02560fb41c4801f0fd6175418c8df103a61ac46ac8723069a08b417e82ab20e2214442d851d0cc214ec42184830a051a4617a83ed003e190c2ec863f0c360d2c11842f5897e04ac3c786910d2a1e5c17a86670cc21e643cd85d91f110bd617a878b0d2a1e5c3ca8487003a004c23c80ed026e17d413f85df1d7e0a7c08542f58f2a1a543cb8691097e1e3c1c48013071a007414382cd0d561db407586b30f32190c2ec830708a218fc7c487930c361e6c2eb87670f1a0bd435646b3850e1a543cb8691097e1e3c095838f07120e34314865b17a61e6c1a784271ca618b42ee8d1b01961e4a355c695090e1e5a34ac4bf0f1e04ac33286690cbe1e643ca879b1bfa06ac3c24691897e1e3c09583eb071e0e241c6801907ca007434a86ab0f2e19a432f87950f3617dc7c08dfd0c2a010c057878902621e1431d8ebf1bf217943c6878b06121a42355c4bf0f1e1a54095838f071a17d428c87950cc21e6c34fc0430c7609aa34ac12b07d60f7c26e879909be199423c87968d272b7c31d4691814632ca33bc06d1731122e00f80130bc2122a326c3df0026026231cc3df002609d404d463789f6397a061c3890186312209dc389027518d6009801d01d611ec07944bf87da007c13a826f0459113e1c7838b0aa50a763df881f10963a543f54159871e0e2400f80130a8a150414e81e480fb056403e40c387122c0c58280c3027a055c6a78d9d05fe12fc2278ebe8c4b189431a88450cae210a31ac65d0cc6216a312c85710b2196442046138bc61142307c79f00f6200a155c38f071637d210cc1251a89084e10c82ab0425073e3e181cd039e1f9a039c073103d181e302885b0cc2210a302c6670cb62112300c6670cd2215a2d6c5ad10ae19a442145ff8196343a2fdc8590cb6215a2fcc3751c99176e09585ad0cca196c65588588b7f04ac406880b0cae198c4078cab100916d633188048b5b199433388408b431dfc33287728b3f0e3c1c5880903f61ec22cec38f0716211c0fd87ba8b2717dc30a8ebe8b23202c2ae880683b30b340ec45039096157c40f40d98a06036440b45038abe140a2b4c7e710561dec41b82d10ad116260658cfe8ad3032c08945678aca159c40e4557903a207c32b88248a8f08543e9452389461efa28fc5db0a8d146e244807e8a07157440e44e9803e004c3a184bda0760792246c48d10a1128e3d886650f79123642786651011115e1d48d9686f71ffc40e8665103d0db63f286610fd901ce039878082570dec1b68c77016e0dec0958bdc86f704ac1c5837b08ae432c03c437b87120db4627812b07160dea095c36d0716123425e80190026016425183df07120f941e98623025610bc0408e8d0a8a3b7423d8d371ba626f484444bd80b212f4251c36d15862b0425183ed003e08b4118836b07a6004c00c8676897f0f7c1c7838d0c76406a22bc36d0712313c25f8ccf016e115a25fc38906da12fa25ec3890166333a251c4bd046a0db41c48273057a128c66784bf8166313a251c36d0946006c6398c771c4631e2251c01300320e2c1dc84a2897b0db41c5848d891a316a251c0832195123605980b719b601645e0448b8bca07aa15ec01907ca0af222bc059176911562bc843da1563bda1bdcc5b168e31cc63c8f2118ed0db60098e1286bf0f7c1f28ed2866317842a043178f1e1fbc18b880c8237229408d88a6865716ac79d431d8946399a182c0b7175d0b6e029903882b3053c2ab8d1a817f02fc0aa815902a23002156c3f51f2a3a42152c0f106563fca147c027086e0fd41e08ee485133a4c7ff4271882237b2135c6150bb21902133c2db0ba207347158fd6848b070c1228fe48447176c2a042158fb219943eb42038cca197c4bd41e7844600f40438e0f05c6079205fd08d091630da02dc05b017d076e2558425205906be2e48602822710c408986930879069e2e881cd051a3de480340ff81fe3f2a0a6cf3309e503fe2ef89e50bba286c2ec8a390c0e06bc07f8a0b029a0c1c18889f506c60e0207fc5df13ca06bc43982d10bba286c065827b0bb628bc2ec8a39034e0c7416b86ad0d6619c472786f9060a11b451384b90cce03fa0d7c487144e076c48f81e7035e282a0f3c5dd1436177c4f281db123e176451c8487144e12e423a8a1d0b86099c22a80cd11c23eec37f86c30d5e1c0c27485030be609ec2ed8a2f03ce274c1af8203201a0ab44d481f304e2257a101c28904d62e7a0edc6070bb628bc2ef89e50bba286c2ec8a390b86076c1018a0b06ce40f41838215059e146a10ad00d067e26a415288e08407121c29141db820211d450e85d91472121c51384b90c0e176c51785df13ca) (q (ReplayFast.packedGroup 6 0x7b2085c12b01be0bd40ac807703ba14642d640df801605641ef838f003e004c2fa810b01be010c11181eb0bbe044c4d9826b0639088e1c783890445044e08982f5021614a40ac84d1008617d41ef838f0bbe0c72089c01f0016037c0098f8f00ee0bd409586050226176485d8171871e27fa06fc00b0e8609cc06f410b82160bd4005838f0712007c009822320f1042e184831881bf007c00984bd03d9002e0ac82f50016037c7f981710215037e005807702b20bd409583ed003e037c332865f03ba0bf423a885a83bb04ac26983490549037e005807702b20bd409581dd01be134c152c5e51ce60d2a0eec3ed003e0a9206fc12b071212fc21388570c5e01dc00582f501be16840ee84a30712004c00c807f0ced07761c4842710ae0ce42c2836e801701dc0ac82f5097e04ac1c482c700160db42d6842703ba215c3f485fb0b0a18bc3e6846906ea35640e882730a450dd61c4817304e6128c0e88c230166328a0eec00b06da04ac0ee807686db01dc00582f502b2134c1b6436f84e61f321b6c12b06963e041f6801f1c9a0dbc119434b8696211432f8840869719a43308858839f1ee433487bc801701dc0ac82f50256002c26985d9039e0c241358609068b1ee433087c0861317d40ac838f071a084e021863a839f002c2ec82f502b2134c163852b00ee04ac1c482130b762ba4320834b039d084e2ec85f5071e0e241c6863b1d7e09ac30d836d03a2356418487f50cc21ff2005c2c70a56002c109829d06330c640ac421382b20fac1ef847d0906135a005c2c700ee056417a812b07d60f7c1c48667068a109c2c285830c5e084c26b87e5001615842b6844f08fa206a109c12b07120b1c10480770cb6004c00c848304261f8441281d108d2020c761421387120b1c1048013003215b40418071175d002e2e6838907060e2c0e88d5f1ab207640b8816b02e61ac467f8d3f1e2a308c39186a5011e02e404a853b042619e4290800a868b0b1c2e680770256199c0ac84b305ea0e24213862b06321ebc3dc827b09a211b43da87b70be610c421c86f50df619cc338853103b10c661f583df0b110b1e03b815905ea04ac1c78389002600741c58319058e0ce4274884b0fce1eec333883d03f61344241846d108e121c4158817106e1dec078845686730e242a2884b0cca212218cc38f0712134c18c9095107a19a44244319871e0e342fa84e9107a198434f884c858f01dc0ac82f502560b1c42587e70cca199c2e88849107a13442368483102e01c42438568858f0e242a241dd8cca0dd203bc38903ba15140ee815909660bd425f812b071e0e341c58807008601dc40684d309aa201440085d306721ec40fd8e751012202c2c8865d101e17dc31d83190fbe3e1c16381d304e61f1219cc4bf100e01dc4068389084e010c0ee815905ea0e3c1c6833906960d1431d81cf15d50ce625f82f502b201dc40684d51002174c269880503ba12cc18c87df03a2157c405856b0671157e0ee84bf00ee203417a815909a6201418c87df03a20fb400f85d90c82186c11982ab101215840684319897e04ac2f28ff30c82202c30a82bd8cba203a03bc389084e07740ac82f5097e04ac1c585cd0c5e18ac2c287c50632202c2f686570cc6203c40284d1100209cc3d882690ad60b743e981f3057a356457c853103a21f7c06f87730c061d2c3a6807703c6183a18cc4bf0712109c2c287c5025618bc0ee815905ea0c6413987b086330af41c48d591fe607443ef42bd8712109c2c287c502e6157c61180b3057a328a0eec2f5003e0c6400981dd20f20c1c25f880702b20fac1ef8389084e0d143ef81ed0baa0d2c28e880b0b1318242ee8e66868b0d241a2880d0b0a1f120eec4bf0632201c09583890b1220342e684270c5e16143e285ff101614740ee87b10ad6362228ec80703960e3c00f801307161f7c0f5900503f61ac440487230aba147429d45ff8b120c640ac83eb07be007c00985ff09ae17744d9860903d517fe1c4812b097e162440684270c5e056417a8013003a13444008743090e1f7c3b980f10bfd162618c815909660bd425f84d309aa201440084bf100e072c00f80130b12202c73a90ba8b13174c25f812b0cba203c30a844f0c8220242f2855d0fbe0ce61638f86863305641c7838906620e241f583df071e3904733415985ea05641f684bf06320ce44064319897e04ac1c483190a8a201c1f0862d084d157e2c281d10f8a0d143ef4319863204ac1c484bf084e18b44058663100a367422788090ac60cce21687fe86330e241c7822302560e245e98743003e004c83c827303d90a961a2831882b30bd41528159071204ac5e984270c5a0af41278cc5016631120acc3ed003e05642af8f9f09d204ac1c484270c5a35842c483330b0a073c3dd45898712358421384e912b21f2a0acc38902562f4c00f80130b12056483c4589871204ac5e983ed003e004c2af903b063207b22afc12b0cca18a41f6801f08ea17ea152c3ed054a0bd419cc6430696007c19c8230854b0a941ba451f8256215c32f885b07da007c23a450399561eaa23ac22d07da007c838862104610dd609588570cbe216c300884303721e0423481ab0f560dd408084fb033d11a600c83e5195602a217ec34501be06e43c042a585ea1a4417e8113054a0d147f942a582261fac23482a50c11) (ReplayFast.packedGroup 6 0x3e4111883c81f314ac3dc801f00261d0c22781eb0fca02c441f40f386aa04ac333800b071e0e2c81d87430c1207ec41e87e50bba20fc13d82cd105217c40fb8393102a12243bc82d701f2383204fc099090e027a06cc1ab019b1e9c1c987a2818f06ac3d0409f835606e43b740998bb604ac33281ab0f510246234819880fb10b41bd40778bd61142005c12b071212fc005813900fa01dc04f80910132044c06f8427018e216c3168d1b08f20942063c12b0132031c005865b01b201f40958077013212fc24380de818f002c09c807d01320244089809f097e04ac1c4880d0fbe109c3168d1b018e03343b984811001037e303880f101a1964402409981be01f42fa838f071a084c03e85d90122002c09c83eb07be0e24009801d0c82186c09a809901e6053c6198145182103ce6878cfb02922ff206fc07d0bb20244005813907da0f7c1c4801307ca190c31f8ec70215024604f807d001604e4009801d012101de03e874300fa002c09c8013003a01dc048d00901e501de25f80df01221f7c406807d001604e4095838f07120e340898bd3069e394c2ee8801098201da06fc07d0bb20b1a048c07d001604e41f583df0712004c00e809f01be120426f80f30122002c09c8013013e007403e80df090203cc1ef83eb09be0e243f58831019a346c25d88430262099206fc0df001604e403e809f00260074075811307120246048842682270fac1ef84dd08f2137a048c00b0646027c09c84bf071236341a8824f0121037e00580d983661e0204fc74300fb002c0da801d001604e41f5809f026a12fc0958389101601f440684270c5a198c40281250b7e1e7a03ec4bf101601f402185930bc2179440382a70ad615742cf407d803a002c09c83eb013e04d425f812b07120364405880f0cae203406f811302760af403e413b897e036408987df101604ac4078657101a030c00581390026007426780f304d5044e09584bf01b2037c405880f0cae203409f813a81bf077400540d9825612fc061821501b2146406f82bd0431037e00e800b02720fac04f81350712077409f807c81b304ac10a84bf0186002c04f87f90616010c06c80df03be04e41c4838d0226178c31a845081bf002c09c838f0712004c1c6801d01be133c31d87e901e620bc0668ae081b3002c09c83890026007432180df099e1fa4079882f019a343a04fc00b027212fc09583890026007404f80c301b2085430d82a51ade03cc10c882f0fd2033418d81d90286343a06cc12b097e027c061800b02720e24009801d1016203c32b880d0c360a946b787df01e620042e5826b019a190c73f8307066e147440381590f89030e1a58ee8813f12fc095838f071a394c061809f0b5a202c2da880c813f002c09c83eb07be0e24009801d054a178c07984d90c860cdc04f809081870e341c78e530c42002c09c83df0712004c00e81311bf2030c19a8d6f0c7a0cdc079809f00f9030e0058139026237e41f6801f0c4212fc0958389089e41c42468fdd045a10b42a2824901b2030a092c7ef02720fac1ef8389024a352c26f81a108f61dca098c3eb003a04d431b8130842b17ec332865f10b5077609c864c82770074005813907d60a9409a813a827f0a94005801d02720fac09a83ed003e077409c83df1c760e2410a8155027e304210ac389042a3512153c00b0272004c00e82a701e6111c15e42c78bee18540218ebe857b002c09c8013003a03cc2f184bf025618fc31a861506960af440242a7801612fc1c4838d04321f7c16985cb04d6190c1838f870e9a1abc19f8613100109ae09584bf0016010c09c83df0712004c135880f0cba20142678801019a050c687815501322ff2135c6150bee04e41f583df071e0e241c6801d0c763afc2f1880109b203346fe8d0f02620c3c6fc87ee843304ac1c78389071a197c10c85e308a2133c1a585f70c2a010c74042198432002c09c83df0712004c0858643001604e41f5801d1f2109961c4813907be004c0854219801604e409583eb07be0e2426c826504320de4687421982720fac1c4801d04a237f40988df904d608643ee80cd0fe50866185821884d71e7406687a284cb0e3c1c6814304a217dc1094251906603343f64143871e0e241c68ae10d25037e095800b097e202c06f84cf105e04e41f5838f07120e3400e827f054a04d43fc830b04d6050c3bf80c915c218ec68741438bca09fc09c83df071e0e241c682e304ca0a9c31d825115ca2b840a18aa684d704e4009801d04d603b2152c5e50c360cd4320426b85c6179409c83eb07be0e2400e81350ff20c2c0ef82a31a8a3b0410ac13d1865077e1f6801f03bb0d1c11841138272004c00e80f3022507664178643001604e41c4801f0026007431f8e7f0bca21243f480f3019a044c19b81ed0f9a05660e98cfe82270e2409c83eb07be004c00e81350217026403e40df82720fac1ef8389002600741a588410bee18540218ebf0bc6179426c80f3105e1fa425d8077819a346a005c10b01be002c0e58077097e04ac1f6838f0712044c2a085a70bc216b40ac87e910ae17ec16681d9089e41c4358848d042a1a940ee83b50a450776803842d0acd05661c4812b01be12fc089838f0a82178403b85a70b86002c0e586650cbe147c42d81df089e41c4291848d042a159446541138216002c00f8013069a))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac03b87df0ba20b4c3318805085a0dec3cf847b1002113c24683a90ac61d0435a860280fb02643b9807d034a1e7a03ec0990b7d01ee04c812b1016198c40280770fbe1744039880f09c613dc27d88030f3e03f403e87ef0c220c4403d877301220dec04f86d30125027e04c880b05a61bfc3578767012711dc40040918132202c169807d0fde03f42f6812b01221c1438186bf0eaa03ec7c385630b3d024604c880b01fa17b4039880f001611641dd80af1f6d01f604c80731ec2203a03dc09900e6203c095880b0cc6201427b880309f61e7c07e84e300ee1f7c16985ed04f611ec40086d30dfa1bfc38281e30d7e113c2a7848c80ef01cc04c880f0bee04ac1c7838d04fe1d0c40585c50cc6201403b878f00fa3afc729860b0fde0c5c03d88030122138c27d879f05ee03f40d086c50ee61c0423d86d31001024604c8073101e1d0c40585c50256198c40280770262024c048879e812702643a1880b0b8a04ac331880500ee068c3c7407b80e602644078743101617140958663100a01dc3c7838b00f611bc3cf81a10ee501f604c8743101604ac3318805001617ac2f48801100e0e4c03e4077825601f404c80771002202c0958073101e002c1c78393100e113c2f48543091a072c0f085630a46232c3e983730a2e195203bc389071a039c2688076810b088c403800b090220041c984890ffd01ce04c812b0c92027c31280730cae202c042812b0cae1fa42e8827504de09dc3e687d70f7a0c9c0f982cf039a099c146877f0d621a941078071090a2072042c09f013204ac039865710160fb400f826f0466020616f8363065e0e02039c12b013e1924312842d010220c404c880d01620b7c095809f0c92010c005838f0712006400e85570726212c2f480cd1f0a01cc007838105921524197814680e71e642f4883105be004c00c801d0f0203b40648e6f2002395419787bf010a051c0398a60810302c404f88570132203409586490c4a004c00c8fef0f3211ec3c084770aae09d413b864d0f9e02043df809300de15bc5a040cd87da0fac161836301c502c606f80cd10a2027c42b83890f7e02c42b281f501e6072c2a240f38fd6172c73887be81bf026413b880c819b027c42b87eb0b9604ac3248625071e0e2c0fd82ab0f7e1f640f98179085a207a04fc64902560fac1ef801307ca0074066809f0912120c23e878108e2210c3a1883109ae20e427f87eb01e2139c06585111a4d027e11180cd013e207a066c22300860334324812b0cb2037c41e847901f2121c11187e7090611e4009801d01e211e4415877b01960b4440b800b071611b441b80f30b3a0ea409983c11a4903ce1c4801300320e2c10480851cb9037e306812b0cb217bc00583eb07be0e24009801d0b9a03cc244848308fa1de423887431052135c41a87e501e210c406580df1a5218b469a40f38256196406680f3022604d427e8828826b010c066864908f203e423c8223026a09dc3da41358fc6007c009820903d63a52089c81508f22042079c60d0256196406685ef00160e4c079881481f317d41f683eb0026007424385df1d7e189c1b1832f1f0a03b409b40f380160e4c21a85cd0712004c00e84870e8611b43ba87e101e2204c13d80cb0862037c07986fb0b463e8c2978d3481e70b4400583930ce2403413a87c681bf09ec29b852d1aca0a42066c6490132002c09580df08f22004051c2230906201c1c987fe8133002c09583770132192432d80df042a120c23c8223103e20c41c9884a8133026442d812b019a16b41bb885705b2028c425807d10ae002c1c988311f521d2c3ab8e4f19561eac7b087fb01e6119441c40f38bda03f435f80af82560e3c1c581f10ab612340fb83a90a8e11642718f4281470264066885705b204ac2d6837710b603cc1bd80f90a4615bc227848d0226151c1c6801907ca0e2c65587ab015e028c1d4883909ee049623182c10ca9028e1c580a319a9044e0958377019a026442d844f091a16b442b82d901e603e429180fb06f60dcc83886551956188427184f70f561fec41c835704fa0ea407e84ec81f707d40f9848d0556151a07cc12b071e0e2c0fd848d01f207dc136854681f3215c095837b071e0e2c0fd848d01f6044c07c88308227158c2e486030e96393c237883907521d0428140fb90ae04ac1bd838f071607ec24685630bda1e0407c8831035e1d5c248838b09ee01ec72f87ab094e1fea07cc38f07123902079c0cd025610b42d640cd84460264425800b019a210c241881f072611e441840cd8132027c40f8489037a1e02058c7eb1096007c00987bf03d602c204fc7431096002c00f801307720e4c41885dd0c1207ac14e40998256199c04c809f019a181c83885a70c1203e2066c09f0132002c23c822309060aac085846d06e641c465586550b4e182c31084e3090e182407980cd06ae044c3da882d0eee209c07d87f282270e4c3dd88470ef620dc3fb80fb85aa07d407d83a904fa13b2079c7b31022205c3ba88130fe2206c16a81f50b9e03ec2f9843104fa0d4c0f7409f8132002c04f80f308f232ac2418223021720944268393106503ce095866700160e3c1c586070faa01ec1aa88350be603e481d87430c1207ec41e87e50bba20fc13d82cd105207dc1c9881509121de407d8fc2813f02640958667013e1f543d280f301f3) (q (ReplayFast.packedGroup 6 0xf445a2412b80b232b2092cfab169d044e66f8059178903be0778d06821718cc5d3410797a63682082c3af1fce165204fcf5d16c501ee24f842501850116319804508123ee41d084350a563bbc04f405b8472054403d400b8016016a080c00b08fd03de00584da81c3002c18640d98016041a06bc00b0209034e00586a6818f002c30b40c380160fc2010c00b0041024e0498278816300ec3af409b9fc236c204cc437098902160b086b880ff32c47fa8a2b01c637cc23583c480f70a2c83281d48007035c00180d2803f002c201841d0a2a0fc47668eab016100761ff8f568033082c3364013883610041e183b320a20ec2007c3c71f39002e00e812b0026003c00f800b090611dc417865f106637f40d587a28017007c00e812b0026002c32f8019105e11ec0dc877e8033004c25f8479090e04ca005c01f0086004c007800b08f217640a1400b803e010c007813f00f6004c28c851700fe00740058013001e0e241c6801907ca09b405586431cfa042c2f184511ade06ac17f81990f5901fe03d801f0086003c227807f0b26178c2f2848b0f6a20ac3f18e95102101fe00580130216213441287c110aa11ec2e381f5013501ee03d800e803f003c00f807b8bc205c200fc013085a10d400e800b001e007c0858dfd01b2031a00fc00b002610b400e812b0cbe01ec24381b9003d01ee40e83931091007e3ba83930ef500760058013097e003c00e85e30bc22004403839306650076009801f085a12fc0b88807003a002c009800f07120e3400c838b0ffe0e4c40084cf08a2119423d8e8d10061dcc1d4806f1775007e25f8171100e0074007838f071620242cf82ab03f6156c0f882b3003e03440e882790fbe0d1c151401f897e004c03d880b100e171c47d801d897e004c03d800f071e0e24198880b0b22201c2b5859e802704ac07b84bf001e004c06188050bf20382009c013097e03dc0894013897e03dc0078e750f6202143b9806d0026006403f8223100e026400f801d09aa1d0c40087df03d603c473040f7897e0264007812509aa04040df81ab14521f943d2812f0fea04c407b87b8824b06d409d40e1835a1e7a04cc00f01c2051c04c85e10bb2179425f800f0c860c1c0df880b100e06743ef4099828e038402184bf001e164c09580c3044612fc09581490186002c104800f003e004c00c801d07161d0c72c81eb05660bc404c843b215605645ea812501a105662b08537172601b43be4149900e19844264147808612fc00781470b2603dc3d883450255051e25f800f071e007c009838b0bc217642f28147100e1ec43ef827303f61f140f6880903a616440684147801e176407b81cf0255038625f800f07da007c4028149020206d43ca812f145203843fa87e502621ee41398230826312fc402800f0262051c1788e84828f12fc4028841028e1b4436641319052175c2f085d9107a0744420856b1cda04c413487c8829312fc40281ab0f49051e25f800f058e030a09dc1bf0f29038607085e30275050e2c98832827f20bc42c85e30b2504ee1c4838d09aa114209ac4b50d7504ce3bb81b9100104c642088cb0fa9049603681d10ee1044e40281b70f1d040608081b903762012080c773037e1de2007c00f01ef09cc1f6801f1f3d026600980190a36020a039c1011225003e007838f07161efc04c884b01ee01cc06885610aa62142039c099109601cc42b87bf03a21d0c3f540f780e6215c00f8099002642ea04cc0730446215a039c099101a09bc04c880d00e6216c1b485f702261efc16e85ed071e0e2400f80190fb207cc7b086510ff6169c13e83590a9209d422781cb209a081c42890910aca03dc3518f9a8227044c3ec8099101a09d43df884b0ad6171c4a487ce82270264137880c81bf128406f40ff87de3dea065c15f019503f61fd831281f70e3414240f987f63aea048c02d012103ce018906281db100c56340e78802261a071c3cf0679003e314800e81bf16e422d40cd805a4262031c0630ded032e1fd84ca81930fec75040b187c630f2057c3fd1b55028e11e8e98813f0fec3234093847e08da048c23d02b502061fd90a080fb0fec7704077870e420a007c08100ee04ac03e800f0c4a09dc1b4800b07be0e3c1c4801f002600641f2826f0c7202ac21783b9003619442d3854103d230ac7e3408184ea01da007c42d00ee09dc03b809100ee01cc007826f0fb5003e0398093025601f42ab87c1001e1fb442c856f05ba171403b81f301020ba404f838104ea0c1c0d387d0813f0b742f6836706c61eb43fe846f1076070407e86bf0ead02063e081f30135003e039807d10b21714021807707da0fac04085e904de189c3ed8ebf03e60b24007809a812701f403b8073001604ac04988590216155c3e085c504de1f6c0f9847b013718643c1409380ee024628b908080fb01dc039800b00fa11e4111848302163f2c2d385171c7d01f603b807302560fac1ef801307ca00741af807d050e024442280ff091211f43c1847109ae20cc07880cb09fe12e42878d2681230da47e585a70ca101f61af807704de088c00583df003e004c00c83e504ee09d40f4809b01561d0c00d8c2b0fcd01de04c807700fa201404281bb0ee501f603b809900f711e440080a3001501de04c8073101e0e341c5807b00ee04944014077813216fc03e80991016) (ReplayFast.packedGroup 6 0x3a1c39a8066867302cc5a08331062e2ce42998b45070a15e420c83fb011a1af42838332866f0cc40598317167214cc1c28b4507f62cfc1838b46866b31342a88c4886672d143658b46866302cc0f94317816607cc0598317065f02d45a2431781ce0c5a16ac3fb096602cc0468c55207e31cc57782d4864f117400942af8e0e1ca436582af01f90c5e05982ad030a126420c8049016602d45998b4702a60c5c03e432387f6126c7af8142819712641fa83850af2032a18fc533215d000e087800281973d7c065431d8b6e06b42de41eb9d9607ac2e0431b87ea0ef41cc428787760b6c109c4b70dc5029620c8213014908561fd808d17662ddc5d48287175d070e1e38e868017070c11f8d51007a002c021821486333b2c78343179eca0c4a181c5b307a61464223909303f239d40cf41ad847e070c784830303590c4e24c903282cb100c0b24003886e3a447518002862314440ad40978a1e025a187c3cd05450c361ed801a826f0f4c3118221121e3d14476824b026d0c2e72c8481033d0c2621b8e910e1a09ea183c57903f9067e20184d6833b0f4c28c8e010a8a00f41108f09047e392c1b5819f0b62067217fc5191d690bf61318bc485f70f347b1425b84b63302124ce870e421cf412441a58b4e0692111c223173d0a8e02582a308823bb217ccb1f083a15fa0f2c579073d051e81c83bb028d039629580e503c90b0e017801c82c30584135401d847614d400e809484d70b0c13542f79dce25ec4b384fd0cc2254a17ac0b516650b8e0b38ef485bf0ef41dd8bd485bb143c62742d78776082a0fec1fd05ad0b665bc83bb16fd0b1e1fb82c7072d062e0c5901485af1ca415e42d58e0e01f2169c53305710b4650f8e6b14490b3e0a984371d22054436d84991c3a3d9c63642cd8776246a164cb8d172e054c21b8e91058f1c347b342c58b563fe2042c633047a09ac74d867f07b2387404242c39c3e0212160ca37146615944ae42bd8c5a161a15dc4a501850ace159814102ae3072159cba518c5071685581c4856302d45a342ad816a2cfa155ceb917390aa674f8f66854f1cbc70e8142846302d45e341f3816a2d0a06ec0b51765030605981f2804f00a40138bf880bf106c1e4805f01b9004612082fb1f26058c1f78ed704620044153401f82d63f6c08180c1003d040e0818b9a854f090405e8f93219a0bfc0b182fb07de12b412d86df202e08c416483dc803b1a0400e415582aa08f43178e9a854b3cdc15485eb07490a8e29f8eea853b14e436541d382a615e43168f670e1e1c2c283868d1fa2161c0e9800285232e245b1896116e90a36127809c850f126c02986ec84cb10741324259806e096208dc31f023508b61dd822c834b16ec0d241c7838e3cf20fbc02b03ed068615981a0808f16c4023404f80a6013c5b342859d3e1b2a141cb3f18a60eb4634427f87ea3c7213ec3fd146109ee26683d5098d09ae11e8fec84a302d45d741f3816a2cf202bc53307ee1cac36b90af072a18a486b4055847e094200cc537006e1544208857907ee08b402b907b1e3a1c9c2ca86a906c207cc02a801884cf08e422a42658a2a03b40708504846f08dc28042598a7208e48334255944e39f451242519d9a067a124c421093e030a122c3c1034f0fdc0d342378bf213fa117c41d09fd015e116907b082215442bc859506c20fdc78e805300ae0952116c53307ee1ce20f1c3ad1ac103767fd80dc821b117c0c5810c81ab1a3c06a40bb893a02ea0afc239086e057c0f1422381f22e9a10cc2f9196d06a621b81a881271dac12982210125085683082451c7103d609e80f4817702342bc8f330175084e3438efc841f14e406d420b847241da0cdc19b02123e720d3c20d04720a2c0d342079e1a315a0fdc1391e7107de014802719fd07d601480271a05067e7a090311d79040e76d8fdb04b6040c0cf41f18b5239a20f7c4b321a907560c281d483db391c13c41eb839208b2085c62d021506ae2bb81aa83d309741208eb283cf3e74211806508c2117407741a9817200d424d814101b63a4476781a91c91078e31983f50a723ac40f186dd07b2163a0f1c3f51f2a3ac20c3c2351acd05160a28187017202ec34e8f4883bf026c4f141a78a72069a0eec3f71f8a3a42069c53301a5076630985e31ff1075e383905683ab060c5a541d182a6056206bc495092610cc06b41cf994e14d466f41cd8b5630e20e2cda30a6a358a0a6c49d030605320e0c14f11f106f6805864f0c3e030a0dcc065197102660ae8ea51c3e02620dbc6550c9e0ac42d38e8481330fd404c41b38a2219aa042c3fb0109007e24f801e835f10441be41a58b7206920d0c2bb034106b6025897e8357432411741a7806e075a0d2c5af1221068e12c8ff483430b14481419d807a020c0f38efe82f314940bc89df140d05e65138a250cae288a06bc0d708c505c647a888911ee24120adc35d13be291c32d8a1082b314dc06d415182a6036a0a4c94d12ce196c4b440ef850602a206dc3f501b5037601d802081b73a44386809881a710dc156406388f20bca010c0bd0041011e0e2804700c6425c0f580d301b603740774093847e024a0a3c4e10dc5050e0a0849b00f904fe5f583d117cd04be631812f189904ae0958b9282772e5402c8cae81ab02e40a280d4826732a402c8b8e8263329c02c8b8c825f))) (q (ReplayFast.packedGroup 6 0x1464201826307a60f4463484270a8a41ac63b83bb01ff143c50f40fb98920ef462a403781fe00da06fc0df01f503fe71e80b318de02cc0018c611f9a315c65e8c4b18ea106428c84030aa20b6c373873f016a2d0c1e9826318d231dc700864b0ed2166a033c3c7049100de0598c2d006e260405a8b92806f02cc61680410006360c6848d731af23e8415f80b517263dac6a18d850a1e0512001c067006e000c05a84051eba38f45c94067806e000c71e804101fe101425980670a2e26040738fbd01a2032c05a8b8921560b22065cb6319fe3c84680406781fe15e41fd8037000638f40208419080a02340338d05030a032c67f8385016a3d540c887071faa0afa065c3cd03163432033c0ff0af20fec01b80031c7a010425980670a1a032c1e682811c5e3ae411a8045057d032e05a8037000638f407f8419011a064415f89e101962e247568d5e8323143401b80031c7a01047e98eb90521019e0018e3d006e3fdc05a8b8e806f000c788800301fe101401b80670a2e26047de842707ea02d409bcbbd1afe2f52033c03700ce000c02080ff1a5e36946ed8033086e0fd429b839b0daa1b8416d80b51b763ab45e74135816a2f3a01bc3fb00ce000c02080ff080a00dc29a8135026e0564699862d062e3d745b5415982a606a421b815f021a2e7c75c8d56826f01046d48d1d0d960cb43978b9f1c3a3ae40a18d4c826b00dc0018041080a145c4c08fbd026a04dc05a8b64826f000c020804f01fe09fc05a8b66826b000c2028e8b0772145c7de8981006e03fc20c808d02a600cc09a84b7086e02d437182c705b62f0209ac003080a3a2c1dc85171f7a260401b8535016a2ed410a832d1d722e6201bc067000638f402080ff080a04d44c08e8b07720944001804101fe00dc70d81370dba34dc283829c826f054c21b80b5058e2f6209ac579038a34b46ef8da30c5a0772033c0b500ce0614001804101fe1064202808d026a3d7424c8b6f16ca0fec2bc83850dd61c541898b72826b04dc0a9850d093204d45ee820f176904de0a98185093203fc20c8003080a0c4c38a870920a601f47ae8bb0821b0a147b340ff800602d407f8ff7026d03fe0018e3d008202d40c880ff16e234c469c8d0b1fc63bd429c8235021903fe00180b5032206ac0a980031c7a02d40c88bd1172a1264286815901fd06ae0d581531c7a3f8c756823501fe3aa41dd8dbd1b8e0ae46e141ab886e00d40a98f691bc60b1c6f04191880a12cc4c0819100823a2c5b88edf17b62f7c1dc8153006a0b1a0c8c98101ce2eca09bcf11176504d67fb8002823b14d4196410d82720ae469e40ff82a6377424c850d1bca42ac06d40d981fe036427f4105816a2f6a06cc4a90c3a030a053c3bb042640e2033cf11000500ee75c82808007000c0d580b300ce00ec06c80a70a6604142bc841900860e141fd83d3011a04745558c5b0c5a0c1c19181dd18a6304c5ff810d032104760598067035600ec06c80a7000614cc082838507f60f2c507811d18060c1c605411d800606ac0598067007603640538533020a15e420c838507f6023474881dd059e04d436a410598b231e41e58a0f0a220b3c60440d9816600ec033807f18b2106420081ab07a6098c62d8c53030a062a053c03b0356019c0598c43189a0f2c6588419188e114c2868185206a1c5481b872b189e41b4365403b81b2029c1d381ab0006019c1e980b3189e00ec295906d0cde382409b805d0ab100ee06c80a7016602340d5803b0af20e1c20983231822000c2a8805307f60c1c3658c470e52107428b86e10de212ac08240d98076104c0d58003011a0a1a01dc0a70356000c03383d3096602cc6268533077600ec635851718f2144431682d08077019c05980a7189a000c1dd8f69181200ec08e818509c606ac2998abf157a0e1c1fd83d3014219bc63c85b3216a151461781fd043a089448e908b0aee03640cc8675187d029e209838703560fec03380b3011a01242008a2b01c614ac21a84410892029c55e8abf1812054c0738c6b0932061479187070d0a381c35d8c791aba3d2c2bb82b904a6307418e823503d5029e03380e3086a28ac295804903560fec059857901ce029c601815318da0aa415e40a7800615440d5857900ce038c21a8a2b0a5601240298413070e0fec259808d0932408403b8af10e521c1c371873704a6162c1d78595046a139c2628139014e3fa405f41ab816606ac63481b301ce312a0d9c0b300ce06ac63483cb18ae014c63a800307ea051c78e8c070cde30b20d5c0b318ea10640338003030a31dc32583130e2a1c6c38b871f0e121cfc37986e50d1206cc5d182410356315c03f8a0f1896414c60341ab816631d420c8abb00a640e42a88d5d1896165412981ab01c5062e15786ef0625000e0c5800300ce02cc6378c711892319c024807f09320b520c5c00300ce02cc624840104c5000e0598c71083202cc021806706620e141e984b3011a31bc55b8c7318ce15e4316841d0a2e0c8c0fc8c1903160644602903f086e07747b38c2b0e1600f470482210d1a1b6400b8003010d06460c8857086630fd41c280b3011a105c24c818518e231bc63985791e660c4a033c0b500cd0c5e18f8e351c49019e05983171672296c5a2804306622d042998337083a145c19c849709362cd419987290dc20b6c59d83c708ba) (q (ReplayFast.packedGroup 6 0x25e00182fb016602d459c40939bfe015c371404f816600dc001840300ce0bec0218519093e1074755808d1676315462183f7062e18a47ac843f009d0236001808d0166007c635840304c60cba046c0031f9a000c00f8037011a36f46ee90191f4238f40208da7173e35ec69883bb034e3fdc5e8408d800605bc80c898100860374046802b006a2dc2046c0371c7a40644c08f630772037485583f7093e102c20e80c30aee144c06f801f05f20e6436e85070b0e18a47ac804f888a0402001c01f000602cc0278c631b96260405a8bc8809f013c04f80030166007c62e8517006e15e41e982630796039c70083f318be314462280530aa20eec7118f1d04e208d48178c26809f007c00180b5009e3fdc5e1404f809e26040208e3d080a00dc2bc80030a2e039c7458fbd0772024c0fa808d1b3a03446c8823920e9023600180a5011a35b2049c03700062e745c682591755023601b80031e42078a027cfd3009e38f400180b51719013e00f8037000602d45e18a7114ea145c2028fbd01ce3a2c04e82fc803f02d40278041003d013e00f8417006e000c0598049009e318c59e8c4518be3194507864b00e63142027c01f0092105c01b80b3011a05940278b39168a2cd41c283f70af21274375871505422d1a027c303003f025c02784e3006e028400f83911c7a3e847808199030a14648558545124206fc0dd891710ca049c741401f803e025c02784e3014238f428c90191e0235ac6b481990125007e04b804f003e3e8405c9019006e36d46d6811d1b1502e6027809709c6028428c90191f9a3c040cc8093006e366c6d78ff7075a2ed2049c1850125029601b8003075a363c1338d94813b2edc1dc80191755025e05a804f003e025c71e8037000635d46ec8bc91fa6364c08e8dd0812f013c7fb804f1c7a007c20b803700062f2c5c68bc5012e14d45bd832d0555013e04e804f013f000c060409d806e000c059804f18c615e420b8c65030a143c325809d18a23fd4658854d08a613d204ec0b3009e000c01b8c63003e319420b8097182a192c28781850af22abc5568053014a094c62f855100e6165462287370e7628ac071872b0e3214ac224844109e63b2c18c83d50cea309c7ab8239186d01ce2bc809c809f007c0598073065e007c03980b30562007c20b809700e61464201850f0c96061427180b3014202d40498b350682264c0278fff1e062cda039c5190806105c27180030166028403583d100e604bc627864b030a025c2878c110126013c1a0899318663ffc78140738a323f341e883d30086100c01b80b300e631e462c8c710a1e14cc1dd819d143d02762a8822d0b2901ce01a809d006e15e41fb8385082e1a6c039409d806e0fdc0598c5b18e6014c81c853307763dc2039c18509c602cc050864b0a1e01cc027809306823ffc4c98a27142a0de461a83bb1875024e28784e3042e420473e81b7122a2464332892280e702cc050819918320b34609404f8a1e192c0c284e3014205ac84f8e7d042e23e40d881b510f601cc50a401f882e00dc05980a1012602e40278a95181202745fe838507ee302c1bc850f01762fec00f8bf6813b013c05981370171013e71e80b92032024c2718037030a027c02780cb1a15013e27180930172061404f809d009e041204ed0190139027e050806b1ed6027c0cc8135203203fa09ac037072214e42a281bf0a32248205cc0030171024e0018093017302e400180b31fee3002049c093026a02cc28c8c0909c602840c280b516660f4c605908104ee085c0398086826f0f4417a41359c7a40640498037026a342c09380cb9f9a032a09ac09d01260414027812784ea3f8a027cfcd006e0fdc02780b516ce3c745b641059fee02d45b8409d813a03fe01b8d231f9a347c68c83ad1fee2d9204ed01919fd024e059809305ea024c0598003180214641e983d11f9a302c5fe8bff180a143c1dd8a008127024c001809d1fa602e605a8b68813b3e84049c037000602cc0498bfb1a26345c80c8d0f07ee38f415f8fcd1a2235fc68a40938166027405c8bf90166000c6008cbd17fa00dc6048fcd17fe301479083bb01262cca065c0cb01a102e604e80b9016a38f404fc40b013d02e60018e3d1a050276059809d05ea02cc0018c010a32072c01b83d1181615146bb850f1419027604e8003080a02d47ae8b68813b00dc11c81cb203202e468f85450a6a027205cc0370a72406411c80b90af206140e584e301423f3407f8d250a8a245c78781991ed62d9a07fc0370472388c05a8fa716d902e60e58037000602cc6048d2b2032348c29c8545013b090c4ca4037828a101404e8263020a05140018037080a027413185171f7a039c21380ff1f4209940b481391d160ee402080b516de2ef45ea81371702014c6ff83d5030202e434c812681ff37545e38db70ae6373a04ec145013a3fdc09a409d800602741188ff7028902760a28041006e40647e680ff07a6064402980b517b62dbc5d88bd505b63c740c286e307aa1a5c2c08243170205a404e40ff9f9a03fc0d58191816a2ef207fc145203214642138037039615147d08041032206ac16f81b30a6e03fa0d9c0b517a906ae7d3814483232e8c0e58deb1bce34ec2b983bb0a6e0a2c0ef8bdc828b02cc0018c610a32100c0a28fbd18ad0516059800318c200dc0e581f318de) (ReplayFast.packedGroup 6 0x1a40e5418780be0964028820f006a0b440db83fb00123bac0fe8ff10aa20efc40c86ec827f04fc034c05f04b2083c03481b6827f039c0e5409d80be096410781b7079a072c034cf2103f9017e004809d00be072c02583c31f82004c1938465027d017e034805f036901a61e3820f036e07f42bc800903860f2c390854d03ea01a43a28f0f1e4e08240c3405f83fa083c01a82d1036e0fec02f81f5062e18b40f9405f813a00d41688f69060e14341078415070a06dc2bc83fb1962017c22984f1051104fe0da820f036e00d416881f30c5a192c2858254813b04fc0fa809d0802067a04ec1f308360ee40d183b10a9a04fc0fa8009013a07b407e81b50a2e014c25482a3033f067c0e540fd836e00d4168862d041e0ee42bc83fb082a192c2ca87370de21c2439582af01fa42bc1c981ca83470ee410781b7006a0b44229845d036a126420a81a3080207440f9864b09de0aba0e8c03505a2117428681b4834704fc0e581f5033f0f040fe413fa06e002206fca47085a28da01ac009041e32f40e583850a3207f40db857907ee3f3412c84110aa20eec7908e2300e607d411a8649007a0f4c2a58819144200d437086bb0756125c2728453045e06d201ac009041e32f40e581fd036e3f3412c8f2103ea0eec29983f70a321b543928399072a3bec01a84350bfa3ed4183409f880613641a1819e801304fc0fa809f03960124183811103fa002412c813f03ea037c1eb820e827f027c0e58049060e0f34200813f01c63a9c21a852b02a6083c0f9810d036d027e107800904b2037c04f8319036e07f41dd80188013037c0d181f50012072c7e682d103fa06dc29b83f51e3e1b7428381d1041d00267e682a8800b0fec0048005210d0aa606f82d1036e012418381fd064e06d424c82a90e5e38740f9815300f90aa6107853503a31b2c0f941a383a2068c0e541d181be283c0fe8307079606d40e88fcd05a1074624c850d03a104ce1548fd08007000c099412580060492095c003025504fe001813e8277000c09d432f8006262a192c00315b10c760018aca8633000c548430780062f8217ec003193d0be60018b5a85eb000c5ae42db8006338216bc00319ad0b560018cca85a3000c5f542cf80062b3a166c003191d0b260018c8a858f000c64242bd8006321a158c00318f50ab60018c7e8557000c66c42a1800632fa148c00319250a260018be2850f000c64e428580062d2a138c0031929099e0018c9084cb000c64c4263800632da12cc00317d109460018c828493000c5a9424380063342118c00316a908b60018b4e844b000c52f421d8006328a10cc003194108560018b4c8427000c63e420f80062fca0fec00317dd07d60018b3083e7000c5fa41ed80062a4a0f1c0031935077e0018cde839f000c67241cb80062f9a0e2c003190106fe0018c888377000c64641b780062fc20dac00317d906ce0018cea8363000c67c41ab8006338a0d3c003196906760018cba832f000c65941918006333a0c2c003199906060018b5082e7000c669416f8006339a0b4c00316ad05160018cc6827b000c66e4137800633a209ac00319d904c60018cc2825f000c66a41278006336a08ec00319e904560018b488227000c678410580062d62080c00319e503fe0018cc881bf000c5f240dd800632ba06cc003195903560018ca48197000c65340c1800633da05dc00319dd02e60018b5e816b000c66240b3800632a2058c00314b902960018ada8143000c566409f80062a3204ec003151d025e32584150a1e3a3a049c015001a03aa027c0030af22bbc35d8385198500de001803700b23384001803700b233941e98ad1008615e40278e3d0cde3824110803d17d6321400b832501220862027c00300b23394098804f17d601047e98c85196e073c196404f800608ec0278cc51456012429587311909013e001802f04760ffc29c858b0e5a1ccc36c868307363fb408a8435027204f464280b1192d00de0018b5501262f1c0278bb714e229d41f4811317560eec00c8257006d024e001804f176e10441c38b55083e06842848bc70af2145c5e18bcb0c96384408985590aa2214c2ca87370e761c6404986eb197213cc1ff800d02fe2cf470282690159024e0018b5507aa024c7d58b3c8127000c5e38bcb0a2e2f0c325804f176e10440898073175601245b48a7314ee435404882c3173a04c4046c29f061d013e0018f0d16a900de59e8e3d0261007e05f886c8007024c0278003003e00dc0468435088e110c7d08e3d1e022e7c04b80b5175a2dac5be809d171d0236001804f08163d740018519013e0f9c001804f0816406471e8fcd085e0ee405a8093003e29f4046409f809e000c049840b003e00dc26c84d702e618a45cf90191c7a3f3405a8bcd175a2e3c16b8bb8811b024c046801f006e2f345d68b8f14f200645dc40938006013c20580a10a26127c20e89811f4238f47808f6300a6117c2338f59018e385412180931e2e0a240cb837103d90276145803301aa3ac204bc0031f4e013a049cdf920e208aa029c0d90185013e001801f0166013c0298fcd18a5014e00f80b3009e000c0298c4707a20ab2029c053003e02cc0278ab1011a000c01b839107ee319c78e8f2118522cfc0ce8a82809f000c201808d006e02cc13180671ae2013c04b8093016a2d02049c3bb0125)))) (q (q (ReplayFast.packedGroup 6 0x8e00c8037024a008c03c83db1782095c5ec4023824a105409f8b41167601cc3258b468033004412e813f0032008c5a2401980223cc410284030002107c0de80190047004481383b9079a074200cc13f167e2d1c5a08b3b0a1e14640ac4011800205a409f8009017200441188019024a006c1ed82f4803302e40008169002208c4285862d093204fc00480b1044a012408a802d02ba02bc135823b045a023410a401180220064142813f00120ffc0008169009232f408a821503aa08ec3a340198022100c05c8105000205a409f8009024a095c0cc81d50492146420d82f5037a085a008c403020a02e40008169027e002417a81a90af20044092802504ae092428781550a32059420d822d022a06f40b581c080230bd42528105027e00240248cbd05fe04540fd82148003015c000823100220bec0924011880604fc02b8009020a095c03382488003015c17a80b9027e00241ff862d0a22000411e823b045a085414f80110032049418f8104803302c4112830e802304fc00481570e5e387413d84c90032004408a843701e90006316813f0012055c2bc8fd1019a04cc74d8729022a10d40008023004a1b8483f8eed04920ee46ff810481eb039c092405780ae107409f825d1e1602b400b818f01ea039c09280790772145c7b18e0100be431450185452156042c321817b11fd015e0e98403093e107428a805308a63d8c09f8b4107722d14073812500ae1b8c1d583011675074e09f81d3168d076e047832283a7017c09f8b4101ce18b41fd813f168a049418f872f1c3a050c28b81951669074603c8124839f104419140c3883e030a0acc64b02b104fe7d5813e806b0e441dd8034839702dc621408381161c1c38880830d0631020e1c403083a127c23e8471046e135a012c031004a04920dbcd8f1b260eb46ad41b587f63f7a0d4c0b902d2192c17a41a38a6a14dc6d94181826a06047d58c6c8303060452a419b87823cba0c0c0590269052e05b8008827f0be400182f48033006459a8fab0509006600c813f024a2e040a58078821301943ac8f9d209e0424713414b850a079c16c4019877204fc0928a6314ca0f1c5bc8b7f17022e0c03c8019166a38f45ba413f88020a1420f813f00ca0f0c3ac904f09f2066a09fcb7917022e142008285079a0124073902705022df45c18b7b166a022c0674125976606040928301175210441c38181024a04fc0ca8b77011e2ed45d88579083e03f419180370806127c7b18053040a03dc1dc845308ce2ebc78b8f5909b215441d5847308e21b9c39f907b04a6380c00a800d033e09d41a1814b1c0a03c40ba419f8ea221da0cac9f71ec2076a09fc517024b060420f8f0b024a2eb40c0841f00ca2ea409f8205037a2ed45d781878c96143c0acc551148904fe0c0813f1f562ce209fcbb107fe022c0c0806517520e1c5d68bb50a3200dc24c90870e0e0202092c181024a3c345d44125880600dc5d68405167212640458bb107e62bbc3838081176903f60ca905881cb107c70840cf89320fec57782ae8193047c83e400584a2069c16b8005055502d60458fde814f107c20e850d0a2204d2050c003026d027661d8b37174630fc61a8f211865020e06e8aef01a901a67be865306e602b202fc0371791011616681a905f900e600b80e51acd000e020805f00063c440e2400380be00e400384b3080a000c2bc804500d200ec75c8083028a145c07f8fbd075a04c2041c291012e0642034c00500be3c440cb40058af2000c003803900be0114088815304720a2c002806901ce06447958fd080d33c440a240059faa1c1c38580050d1a033a022c3fb09660604073803b1c5e05a409282350a1a0f34022405f808200e400380030a72017c08a815f035208b475c828480bf00e400383fb00be3ae40348111086e057c0e98ba680d3017c75c8041000e0fec1568633062e06fa02fc05f000e00e429c804103520b34153829c80bf010401c800707f60ac4088843703a60bf201cc00700be00e471e821d04ce0104109832f035100e671e80030072017c00383fb043a3ae415f8633062e034202fc00700be12cc01dc0410075017e00385791c7a0864717823501ce032405940399c7a0852003c0071f42077c0038fa1049e38bc05a8e3d0196028416780370af20f0400c8243078e097a003c039000e00e4001812504c63f340d383ad033900e67888e3d0006085410e80cb1f9a3ec406a40078082000c01c8007022a0b1c7e68251075a06fa003c5390006001c19681cf01723f3486140399e22000c0c080b51f9a04c41d680fe800f00cc11c8003000e3be4082400380be0f4c7568fe3007201ac127824d00820cbc2a28003006e14640fc82730106021c02e81210ab20c2c47681bf033a0344196810080073f8c126832f0082093c4c08ef5027208d4035857907f6162c3978e1d04463f540a2800302b20af202fc3cf1f7210d477a81391fc608d4035857907a2260401b83fb02663f4c5d380450a1a04d201ac54512ad002602f8259041e00240fe81f30aa20eec0e5840101ce03f40da400980d207d4004866f013a023c144806903ea0f4c01a82d1001207b418381530f22002c0be409d80d207d41e9820f00be0964208803505a206dc1fd800903fa382402680a70dda072c24c80e7036901a604e803505a204fc0da8499030e) (q (ReplayFast.packedGroup 6 0xec0c88185082a126404583fd05aa15e404080cd0e0e08ec02790370439006e017800902ba00ec24c801b0772015c01e82211c12021c0878039046a143404c4057893214341978150805f00ec24c84051dea38f409c832f07a600bc06d403f8066002c0e281bb007e002400182c8807f0b340dd830d059100ce0058005027a0af40d980a10012057401d83d3028a10dc09a81370cfa043409980b30a5608d44aa400b800a002c09e82bd007606cc0718a2b086a14ac0a98135021a04da005c005001600cc121800700fe01f2019c00b007601fc12881530076038c515852b086a0aac093810d05ad002e02b8043001500be28480a7085d002e21a800500160024003803b1fc6091c002800700763bd409c8df70a5600bc0dd80dd023a00cc1fd8f230e1e1c2c350868d00b6395c150402f800603641648005000e00ec6fb83cd074e395c04d8ba31fe202ec32280c10516154431889f0800f06ac00382da801711041e68449086a1004002803f074200bc29e805d01160e1c01d849907fa143482b87071c0e40842bb80670376029408e802d1e960584143800b0541019e82b87071c0e0ff40458401210e0c941648f4b035a078a017c00500ba00141c38067005e022c1d3849907fa055c82b87070e22020c70390210d060b247a5857704fa02540f18ba3046a150c0e48fce80cf022c06580dd01b20ff484381d680bb02dc01b403f807e004202bc0e3079a3ee403e4005800a0f4480c807c800b0014046851900ce0af4201805707a610bc16681bf1f7a06ec206864b059201cc1284057800a02347e68251000206fc1648f2100ad00160468067080614640028fbd00ba002400d8091077605cc16b82ab024e01dc04b810304e102460a78403022602ec0b781010a1e025c325809104ca06740b5909f1cfa23e202ec51908063ef41e981f91fc638f413985451d92021c02e81210ab20c2c47680af022500160468fcd00020444259805701620a6c0048e3d1f42001c06c83d7000902c602b807d015f12cc00380ba811b0b5407f808d0012000c0c2408d838a019c0a280110a32053c0c28f39043a40dc3118191026201742878091012e15442ac8197052205ac47940678652017a01bc0370355017e01d805f0002019c0a58007080a0b6c28a8e331f7a0b2471e82d702220f5c06c406781ce02ec01d805f0002000c00481df01fe100c1b28067025d01f6008800880ef069c1288091024d00ee000814b0076390c01d84051c76017c00182d500020b2403b8f29078202ea03bc6db1c3a10dc1fa81531e4601f4050403b80be000c01d8041059100ee02f8003000200ec09c807705aa01f405084990a1a0a3c05d407d880a000c85182d7017601440a3407780be000c0008111018a2e8c25983cd1f7238f407380d9054a0284060864305161434318886708f627a201dc00302da059c16481e3007610d421b844b05a900ee001840509661a2c0508e3d0076428c06c80bb084e15cc16b405f80ae0044004800100be06ac0898077054205b40b381bb050e066c01d818480ef04740208e3d037603740af8f110309017e008800900ae06ac08e80411c7a0a3472181bb01ba0a840af818480af0004008800900ae06ec80c8185023a38f47d080dd054209140894057802200960208008803338cc0044011816e00060008bd500020be420f81a1150e2a1409f8b4300222f1c2018bdd00322ef45ed85590aa20094208819301fa3d8c28a849f00f60b2c1dc81c301ee014c2bb845307561b8c37386d70e7e165c1298e03001a005c02b812507f23cb40798473025614ac18a819e80af039c012c00105f200445e38025009b0f3481340258032000417c841f034200445e38559177a2f3c5ed8bdd080606f43258551024a0b7c51a842d030d006600080111f9a2f1a008c00105f200445e7801906022ef200cc00105f2107c0d08011179e064c5438a8501fa0b2c09f8b4302ae0ff400c86e30cf61b5c0738125004a0b7c796809501e63ca409582350a56416c5b74019800200445e782f9083e039c0928bdb20720134785401180022f6c0008019080200445de8387082a126409f8b4307fa0be420f808b04ba02b40bf80230aee1bac38a831317b9008e20f8f0b002e097405680c3140604b200cc00100222ef41c38415093204fc5a183fd05f2107c04581251e16013413f903902561b8c26190c48023000478682f880030044786800080273cc42008013078607fc7de84651c520e72000c01900be00040118bd680030004011805700fa01dc09d823b0a6a0ae45ef407d827e055c5a2405780ee055c02b4077804604fc5a24057800212641fd80230022022c8628577177e4084383807d17bd0006011800117a1008e0088019000204fc01b83fb00462cfc53d8a7f17722f3412b8125009207bc1618b8f061e15f486240238022107c0d08559027e008c02b8b3b079a04fc5a085510032100401b8011083e000421780e5168e192c42980ce80af00640118401082a00dc2bc8011083e015c03b83b91782192c157818b0de205fc7bb859880ef008c02b808b0032100401b83fb0022107c00083cd178206f432582af1046421a02bc08b00ae0f3400c8401006e033c5ec40578116006401b849907f601dc39b86e315de1c1c008907b04a6380c006804d1bfe0ee4776843520ad) (ReplayFast.packedGroup 6 0x42ac6aa909d005200ec042403780060024259804f0c5a006c15b841f0062009401b827704ea01742a2805e806f000c00484b3009e18b4005842d0082009432a801b056e1424021841f0062016400080371cd6151410d806980d201ac4bc807101bd01ae32f820300e228e2034c95300e2282201bc009009e18b402080250caa00dc50b8a570cbe294a01bc4b3006d017e001805900020dfc174864310fa01b44b7404f800601640008dc11b5e0d6c639403f816e355201bc643003b07a4001401b80060974001841f00620684021802505960164000801b0006107c01881a10086009416585b1001610ac2168e03001a002425980410ec2169431f801d07423bb42f38435006e09d47598380806f000c295841f015a0094259803103421d8402182cb0b4a18fc0048059000200dc125827903c2410a01bc4b3110602dc0868abe803b000c2d885a500b200042a0803300ae18b4022801c8017000c25980410012010c20f8031004a068402c800107d2195401b800b0ec20b2c2d285b10bea0edc31f854100ae18b401f826f04ee09d47018ee71ace083454f8a1315d500fe31685f52182056c299850b1601002e00184b3009e002c1008f3103e23a72005c0030966013c321837f058a010420f803108c62ca4001864307d209b4176800b1c0600fc0ec404f80060adc01b84b30082009432a83e90012107c01881a104ba3c2c78680ad002a003400b855900ae3e0c027805f045609e409482ed13620bbc075803880bf08fc139805e80cf07946264061866a310a02fc62d0a8a14440a48a410ac2290a02ec003083e068413790911db2380a02bc00307f6016400081810932015c509805b98b63c8463c4057989e366c05a8db4808b0f042998a2c806f000c786800300120fa40208059000200dc07d830521860ef46df83db1b7100de001841f00620684021802500120fa401982cb0966010432a803718e6319c6388c490c5a3da428784990af2192c6028cb91496047c01f8642806f000c02c8079060900ce001805900020edc5828b0f06b62ada005c2ed05de123a004c0031f56000c0048059006e0002004c003001201640008fab0016146405b8c608017000c12e841f1e16005c0d280ad031e3c347d5800903420164000855900d2002c20182bb0aee3dbc01980b718ad00ce02281af0c9600ca022c0b718e9002e6e48db71baa061c6eb40098006097420f8f0b002e3e0c05688751f5600c401280090016001c63b400b80063c3420f81a10ab22e8c7d584b300860164000863100160b2c022909105ce0bac001841f1e160034216842b04ea23b47668ebd0bce3bb42a240458c862e8c0018f0d1f560164000842d016e0de47718c56801702dc55d40098006097420f8f0b002e0694056818f00d23e0c259864300120adc2fa80451659002600183e9084e0fd402c80010782107c78580171f0612cc012803104ba02b40c78643034a01a478681a10ab22e8c7d580430596013c00582ef05ca0bc413c823f00b618c400481290452024c01180bf0852237a004c23300123802005c00309663c3420f81a10ab2013c1f4842707ea016400083c11e16005c7c1825d015a063c32181a500d22e8c02b800b18420c4402dcdeb1b8a08446c2400b80060fa420f8f0b002e3e0c12e80ad008600c401281290015015e001841f1e16005c0068f0d04ba016400080d71c0205e40878f071bd637141eb8d848017000c20f81a10596190c785825d1f5610a4011822904f20bb410d89b10a8a024c08d803900160c82027c003083e00c40d08043004a0b2c1f48f0b002e3e0c12e80ad001a3eac13b827521220ba417590690456151409488eb012602fa022cfff062101060018517032900fe006801502c60a5201ecc6b0506319a01dc157189100e605f817d02e100de05b8c6e806702dc6344031800601840c480a8805b314c028802c805f02dc62f402d98ce31746298c4718d609fc61440258006107c130818d0159007605b8aa6803702dc561401986920bca008c3e121563bc46b9400b937a002c0d18d84801742ac29a8d6a801314441888489029201b443d88790cb621a2003c003000b01640084003800a009400180bb000a012400180ff00620404003862d0076044c2bc81571d3608ec33780d08007001c00280490076002c00180090cde283c00c81851dba0aaa00cc00707f60014024801b00320b0c10e401b800e0fec0188edd01aa055c00e4003800e00ec00280490006260477a8fe3036206140d98139046a0b4a005c005004a001c01d80050092283c0054019800a01040048157000d002e01f82d4800f001c005800506060042005c019000b002c02f8005003601ac01b401b8036017c005401b806600e4005802d003600f4017862d0089006e00d82d4807b002c01e8045817626041e58009007f3b7416b403d801618b40858101008a0b8c1e580091dba049a016c02d0a562a0c197402f820203042998190805b00bc0168511020203040c881dd07b2034a016c02f00860c2418e82d501fe0fec28b898107a6002401680851c02065c120825b038e061408c801d010e088410e4039801606fc0e289810796002476e82508067039c005402f8272057477a8008803718b40c8400b800a002c003c037000e052a005c033001600fc00d8185005e002400182d4805f))) (q (q (ReplayFast.packedGroup 6 0x3c840738c448017008c0058007001e31c460c8c550af2023c1c381ce801f000c011800b0c5a0fec20f800901fa064c021800700b200040078a9b182630741d683bf0d9215442bc8c0d0dc621ac10d872b04a600a42ba858c801f000400781430e161b6471280e71899003e24d808f0c5a0fec0008fdf062e039c621400b8006001c02c8001183e31e46398c65124a316a004c0030046001c02c80010042003c8638013001200740058c1f18f23194047849d0369002e001840f070e008c00380590002079460e81db18c500260018043083e068400380650eb23cc482780ef001241147ce8def0852002a009c003000e01640008c17030231ac62e808f07f6126c3168fdf062e314c0098c46801f000c0038023004201640078017003e0f1c01e401f8006001c0118021001e005c21680590002083429a801f004a31e41d68f0d00390096001850f12ca0fa42a2400f8006008c20f800700b200046148c2f181a30c4613800f0af2192c24e850d037100866338c7118e6306462f895b0af210540c183fb1f3203e200bc003003e008c20f800700b2000429a820d002e0084084801d0079008600183e90a8a25944ab83c105ba311a00fc003083e0684003805904da089c00480ac803b304c6288c59030605041fd8579082a38dc38380f918b5005e00180590002083429a8023000e0eb41df8035189a0acc02481771125003e6148c2f01a230c40f28c248017000c74e85270962030a004c2b51e99001e00e800f085a000c00783cd078e0ee401180090086107c01880250342016400080410852001c31486430656031c07084a5057605942318e0b0c8213642bb85a50bb2179409c82cb091e097478582ed1ee63d1413c81f7046a10f474d801a800f000c02080250caa003c1e683c700460024214802f1c06003400b80070016013c6388c670c5e143c275400b8006002402c800100460f1c1e6804100360fdc1dc800b0086107c0188025002218bc105831718c62afc61784a50436015200dcc49188e00dc62740178006016400080b70139004602d8c4e801f000c004800b0046409c012841f00620104321801b001e00b400b862f0caa010c0d08059000200441d1801f059602f401082ef0e8600bc701800d01e20bdc036807110e100be12e80028043000c20f80310342010c01283a30596010424984950866118c0328f311ff609bc136802101d20bca008c9070596045c1788038801f000c0078025083e00c4004800b0046409c321801b0086068402c8001005a15147938011002e18bc00f80bd089a15042d880030086107c0d082cb04360a5c75b8063005309d402e4017800601640008d87186e284c6c84011800601640008487120e045c10d817d017e228c4368016801f000c012841f006200240058023204e190c00d804303420164000802d0022121c237800f040a241c165811705da05f405f88ed1146005e3178d908023000c0058023204e0164000802f0006009420f8031008600240058023204e190c00d80170342016400880290006011c2aa88ed08f21d0c7224011800600240058023204e009420f80310082190c00d802d0086005c05e8655034201640008011007600cc2fa847908da1d0c16580f1001e0bac00681b701560c843178269138500ee00180590002089c17082ef05ce09b41398f3106760c840db4033800623b47868204805b000c02c80011b42374c5098c648053241c10d40178006190c02c800102fa02fc00f8017020e00a400885330066086a014c8d900de218200dc003204e107c02c800107d2100402480bf02fa006c1d0839d001a11ec055826d002d006e0018013040a409c024817d017e0fa40218059000214ac014801f002e09cc13b90010036086c58d862f15f9006e0be801b036e028c08d40298092048c178847b05da3bb4436804b0035008e7d58002803703446948d91065a374a005c0031f56000c786801d0015005e42f806f00e22172005c0030036005c172800b090e11e424184b30012107c02c80010216190c00f80bd00be03c200fc17d017e237c0378862802f000c00d82b70016010c216842b002e00b400f826d04e6380c00683a11dda16f40e6844903d5007e0018017009200a4005842d083e068425985590036008c1bf817d003d008e00184b3083e002c2158017009209747858b29004609e400a817d07de433a016c00300920adc00584b30086107c01880250436012c01d8eed017e11ec1494017800600a4005842d083e068401284b30082156400d82b70012010c01880590002015c3168017043623b473582c107820efc0e540178006002425980410052002c02b862d083e10b40d0855900b200042a288ed04da380c00b8007005a00dc0228f830c8500de0338c428053000c005842b085a12cc00d85090012107c0148049207e00ec01b852b00be0e8201bc06b01a200fc316803680d7000c034c577004500de001841f006e10d4776805f801a3c2a01fcc731bd2281469b403b80060adc00585090012010c20f8031004a086c02582a31dd63bb4257852b086a11ec0618577006e0a4c085403787f609ec74f85868053000c005842d09660104012865500360adc28480090086107c01880590002013c31680370a5600a401f821b2096190c034402980060adc02c800104ee09d41bf805d01a2) (ReplayFast.packedGroup 4 0x2240738c4b00560ef4028841f03422ae455d80fd03260b2c0038c1b0222066c03a8c610412409c0e1800a801b000c7d580030012081c0048c75001231bc001800900b200041df86c90dc61b5c00683f307c61004625802b07324314615400d801a002463b400d80060164000864b00d206ba004c0030046001c02c80010012100c0068013002a004400b801b070a0fdc00c8579082a192c00786d51c4a3064287808f0299006600183f7070a01640008c711c4a1b54034800e802f000c02680088023000c00a8009004601640008c73009a004200acfcd0011004e0048fcd0006008c0068c6b18ce002402c8001007a314c6148f21197a311a007c003000e0164000800f0026304c0f28c1c802741547318c58801f319c60c905518a9003600180090806010c011841f0342001c02c80010a2a3d8c03d819301fa127c0e18eab077215dc814805301ee0b2c007826d04ee087c7d282e11c063cc400a800d08ce03c47ac80ed004e05d4314863d0af6101c44a801307ee429a009cc4f00c2067a007c003083e068407e80430326002424f85151d560b2c7b181c30046002e00185150806107c24f80531ec6001c23984671eb203b4063800b02ea190478582992135002e04f80188013000c00483010006002401180590002002c6318c5118be)) (q (ReplayFast.packedGroup 2 0x315c62582cb00a20ef40158c6f0d921b8c36b8007180e002c63083f504fe0c6c1cb8c2d0a5610d410d80c88017000c0048abb083e068455c80fd000e301c08b830118ae31d428b8c6f0aa215640c982cb0806409c24f81c318ee03dc0058277033d001e00180590002002463a830118ae145c63786c90dd2) (ReplayFast.packedGroup 1 0x3000a000c011800d0012107c0d0805900022ae463a8abb18d20c04073819301fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24305 : (runProg 6 (evenMask 217) (s24305,get4 s24305 0) p24305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h80 h85 h88 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u104 (R u88 Z2895 88) 104) 120)
  have u118 := (R u120 (R u104 (R u88 Z2901 88) 104) 120)
  have u116 := (R u120 (R u104 (R u88 Z2904 88) 104) 120)
  have u128 := (R u120 (R u104 (R u88 Z2905 88) 104) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s24305 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4520,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z979 91),Z5710,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u104 (R u101 Z1932 101) 104),Z6911,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,(R Z3075 u44 44)⟩,⟨⟨(R Z189 u72 72),Z5063,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6014 u116 116),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2265 108),Z7043,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3378⟩,⟨⟨(R u91 Z544 91),Z5182,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1487 85),Z6552,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2430,Z7206,Z2430,Z2430⟩,Z3719⟩,⟨⟨(R u16 Z726 16),Z5432,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6776 u118 118),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2762,(R (R Z7563 u116 116) u128 128),Z2762,Z2762⟩,Z4116⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4585,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u88 Z1027 88),Z5769,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u101 Z1995 101),Z6948,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z300,Z5087,Z300,Z300⟩,⟨Z1354,Z6058,Z1354,Z1354⟩,⟨(R u101 Z2307 101),Z7084,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3495⟩,⟨⟨(R u108 Z611 108),Z5292,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1515,(R (R Z6690 u116 116) u118 118),Z1515,Z1515⟩,⟨(R u57 Z2497 57),(R Z7254 u118 118),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3763⟩,⟨⟨(R u16 Z778 16),Z5467,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1761,(R Z6835 u116 116),Z1761,Z1761⟩,⟨(R u57 Z2926 57),(R Z7758 u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4664,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u85 Z1123 85) 88),Z5841,(R u88 (R u85 Z1123 85) 88),(R u88 (R u85 Z1123 85) 88)⟩,⟨(R u108 Z2145 108),(R Z6991 u128 128),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨(R u65 Z450 65),Z5112,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1388 91),(R Z6098 u128 128),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2348,(R Z7127 u128 128),Z2348,Z2348⟩,Z3589⟩,⟨⟨(R u16 Z675 16),Z5346,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1540,(R Z6727 u116 116),Z1540,Z1540⟩,⟨(R (R Z2588 u116 116) u118 118),(R Z7316 u116 116),(R (R Z2588 u116 116) u118 118),(R (R Z2588 u116 116) u118 118)⟩,Z3830⟩,⟨⟨(R u16 Z800 16),Z5496,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨Z1834,(R Z6855 u128 128),Z1834,Z1834⟩,⟨(R u121 Z2945 121),(R (R Z7793 u116 116) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4312⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4915,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1182 88),Z5964,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u108 Z2205 108),(R Z7024 u118 118),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3274⟩,⟨⟨Z498,Z5156,Z498,Z498⟩,⟨(R u91 Z1422 91),Z6196,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2381,(R Z7160 u118 118),Z2381,Z2381⟩,Z3642⟩,⟨⟨Z691,Z5383,Z691,Z691⟩,⟨(R u27 Z1571 27),Z6748,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2651,Z7525,Z2651,Z2651⟩,Z3875⟩,⟨⟨Z924,Z5606,Z924,Z924⟩,⟨(R u101 Z1891 101),Z6884,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2977 121),(R (R Z7846 u118 118) u119 119),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4536,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z989,Z5715,Z989,Z989⟩,⟨(R u101 Z1938 101),(R Z6915 u119 119),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R (R Z3100 u116 116) u128 128)⟩,⟨⟨(R Z193 u72 72),Z5070,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1319,(R Z6022 u119 119),Z1319,Z1319⟩,⟨(R u108 Z2269 108),(R Z7049 u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3390⟩,⟨⟨(R u91 Z557 91),Z5192,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1501,(R Z6562 u119 119),Z1501,Z1501⟩,⟨Z2435,(R Z7212 u118 118),Z2435,Z2435⟩,Z3743⟩,⟨⟨Z761,Z5442,Z761,Z761⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6796,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2775 u56 56),(R Z7693 u116 116),(R Z2775 u56 56),(R Z2775 u56 56)⟩,Z4136⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4596,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1077 85),Z5774,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u120 (R u104 Z2049 104) 120),Z6954,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,Z3158⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z5092,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1358,Z6066,Z1358,Z1358⟩,⟨(R u101 Z2316 101),Z7090,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3539⟩,⟨⟨Z647,Z5300,Z647,Z647⟩,⟨Z1519,(R (R Z6704 u118 118) u119 119),Z1519,Z1519⟩,⟨(R u121 Z2529 121),(R Z7279 u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3810⟩,⟨⟨(R u16 Z784 16),Z5472,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1773,Z6839,Z1773,Z1773⟩,⟨(R u121 Z2932 121),(R Z7762 u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4244⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4684,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 Z1129 85),Z5851,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u108 Z2157 108),(R Z6997 u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3211⟩,⟨⟨Z472,Z5131,Z472,Z472⟩,⟨(R u91 Z1392 91),Z6130,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2353,(R Z7133 u116 116),Z2353,Z2353⟩,Z3596⟩,⟨⟨Z679,Z5360,Z679,Z679⟩,⟨Z1545,Z6731,Z1545,Z1545⟩,⟨(R Z2592 u118 118),(R Z7349 u116 116),(R Z2592 u118 118),(R Z2592 u118 118)⟩,Z3854⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5502,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u104 Z1851 104),(R Z6872 u119 119),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2949 57),(R Z7834 u118 118),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5005,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5976,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R u108 Z2252 108),(R Z7028 u118 118),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3283⟩,⟨⟨Z505,Z5163,Z505,Z505⟩,⟨(R u91 Z1426 91),Z6362,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2389,(R Z7164 u118 118),Z2389,Z2389⟩,Z3651⟩,⟨⟨Z706,Z5402,Z706,Z706⟩,⟨(R u91 Z1586 91),Z6758,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2661,(R Z7529 u119 119),Z2661,Z2661⟩,Z3886⟩,⟨⟨Z932,Z5636,Z932,Z932⟩,⟨(R u101 Z1896 101),Z6892,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2981 121),(R (R (R Z7851 u116 116) u119 119) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4556,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1011 u24 24),Z5735,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u37 Z1970 37),Z6922,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z3112 57)⟩,⟨⟨Z247,Z5076,Z247,Z247⟩,⟨Z1331,Z6031,Z1331,Z1331⟩,⟨(R u108 Z2273 108),Z7054,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3432⟩,⟨⟨(R u16 Z576 16),Z5215,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1507,(R Z6590 u118 118),Z1507,Z1507⟩,⟨(R u16 Z2451 16),Z7239,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3749⟩,⟨⟨Z766,Z5451,Z766,Z766⟩,⟨Z1712,(R Z6802 u116 116),Z1712,Z1712⟩,⟨(R Z2779 u56 56),(R Z7719 u116 116),(R Z2779 u56 56),(R Z2779 u56 56)⟩,Z4149⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4616,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5780,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u57 Z2067 57),(R Z6958 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3174⟩,⟨⟨(R u8 Z354 8),Z5099,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u91 Z1379 91),Z6082,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2325,(R Z7094 u128 128),Z2325,Z2325⟩,Z3568⟩,⟨⟨(R Z666 u69 69),Z5320,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1529,Z6713,Z1529,Z1529⟩,⟨Z2548,(R Z7285 u119 119),Z2548,Z2548⟩,Z3816⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z5481,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1812,(R Z6845 u118 118),Z1812,Z1812⟩,⟨(R u121 Z2936 121),(R (R Z7766 u118 118) u119 119),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4272⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4704,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1138,Z5856,Z1138,Z1138⟩,⟨Z2168,Z7003,Z2168,Z2168⟩,(R (R Z3259 u119 119) u128 128)⟩,⟨⟨Z481,Z5137,Z481,Z481⟩,⟨(R u27 Z1397 27),Z6148,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2368,Z7139,Z2368,Z2368⟩,Z3616⟩,⟨⟨(R u16 Z683 16),Z5370,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1552,Z6738,Z1552,Z1552⟩,⟨Z2600,Z7383,Z2600,Z2600⟩,Z3861⟩,⟨⟨Z898,Z5536,Z898,Z898⟩,⟨(R u108 Z1859 108),(R Z6876 u119 119),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2953 57),(R (R Z7838 u116 116) u119 119),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4368⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5019,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u88 Z1238 88),Z6005,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u108 Z2257 108),(R (R Z7032 u116 116) u119 119),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3339⟩,⟨⟨Z509,Z5172,Z509,Z509⟩,⟨(R u91 Z1430 91),(R Z6388 u116 116),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2404,(R (R Z7168 u116 116) u119 119),Z2404,Z2404⟩,Z3666⟩,⟨⟨Z716,Z5407,Z716,Z716⟩,⟨(R u91 Z1596 91),(R Z6762 u119 119),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2668 u56 56),(R Z7553 u116 116),(R Z2668 u56 56),(R Z2668 u56 56)⟩,Z4072⟩,⟨⟨Z936,Z5645,Z936,Z936⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6898 u118 118),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u57 (R u27 Z3014 27) 57),Z4476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4569,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1015 u24 24),Z5759,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u37 Z1974 37),(R Z6928 u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z5082,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1349,Z6038,Z1349,Z1349⟩,⟨(R u37 Z2278 37),(R Z7064 u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3445⟩,⟨⟨(R u108 Z600 108),Z5266,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1511,(R Z6664 u118 118),Z1511,Z1511⟩,⟨(R u108 (R u104 Z2472 104) 108),Z7248,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,Z3754⟩,⟨⟨(R Z772 u80 80),Z5462,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1735,Z6829,Z1735,Z1735⟩,⟨(R Z2830 u56 56),(R Z7738 u118 118),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4644,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1113,Z5788,Z1113,Z1113⟩,⟨(R Z2138 u44 44),Z6987,(R Z2138 u44 44),(R Z2138 u44 44)⟩,Z3183⟩,⟨⟨(R u1 Z411 1),Z5106,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1383 91),(R Z6090 u118 118),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2341,Z7123,Z2341,Z2341⟩,Z3574⟩,⟨⟨Z671,Z5326,Z671,Z671⟩,⟨Z1536,Z6721,Z1536,Z1536⟩,⟨Z2560,(R (R Z7290 u118 118) u119 119),Z2560,Z2560⟩,Z3821⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z5491,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1818,Z6851,Z1818,Z1818⟩,⟨(R u121 Z2940 121),(R Z7787 u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4728,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u85 Z1175 85) 88),Z5954,(R u88 (R u85 Z1175 85) 88),(R u88 (R u85 Z1175 85) 88)⟩,⟨(R Z2195 u44 44),(R Z7007 u119 119),(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3267⟩,⟨⟨Z488,Z5151,Z488,Z488⟩,⟨(R u27 Z1401 27),(R Z6160 u118 118),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2377,(R Z7143 u119 119),Z2377,Z2377⟩,Z3635⟩,⟨⟨(R u16 Z687 16),Z5377,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u27 Z1564 27),(R Z6744 u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2645 u116 116) u119 119),Z7512,(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩,Z3866⟩,⟨⟨Z911,Z5576,Z911,Z911⟩,⟨(R u37 Z1885 37),(R (R Z6880 u116 116) u128 128),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2973 121),(R (R Z7842 u119 119) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4416⟩⟩,⟨⟨⟨Z176,Z5040,Z176,Z176⟩,⟨(R u88 (R Z1248 u72 72) 88),Z6009,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u108 Z2261 108),(R (R Z7036 u119 119) u128 128),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3372⟩,⟨⟨(R u27 Z518 27),Z5177,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1475 85),Z6493,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2415,(R (R Z7172 u119 119) u128 128),Z2415,Z2415⟩,Z3713⟩,⟨⟨(R Z720 u80 80),Z5415,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u16 Z1622 16),Z6770,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u37 Z2703 37),(R Z7558 u118 118),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z4096⟩,⟨⟨(R u91 Z967 91),Z5693,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1912 37),Z6903,(R u37 Z1912 37),(R u37 Z1912 37)⟩,(R u121 (R u91 Z3040 91) 121),Z4504⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4524,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z980 91),Z5711,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z6912,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,(R Z3076 u44 44)⟩,⟨⟨(R Z190 u72 72),Z5065,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6016 u116 116),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2266 108),Z7044,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3380⟩,⟨⟨(R u91 Z550 91),Z5184,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1493 85),(R Z6554 u116 116),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2431,Z7209,Z2431,Z2431⟩,Z3722⟩,⟨⟨(R u16 Z728 16),Z5436,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1659,(R Z6777 u119 119),Z1659,Z1659⟩,⟨Z2770,(R (R Z7564 u118 118) u119 119),Z2770,Z2770⟩,Z4120⟩⟩,⟨⟨⟨Z35,Z4587,Z35,Z35⟩,⟨Z1029,Z5771,Z1029,Z1029⟩,⟨(R u101 Z1997 101),Z6949,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u8 Z308 8),Z5088,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1355,Z6060,Z1355,Z1355⟩,⟨(R u101 Z2310 101),Z7085,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3508⟩,⟨⟨(R Z612 u80 80),Z5295,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1516,(R (R Z6694 u116 116) u119 119),Z1516,Z1516⟩,⟨(R u121 Z2516 121),(R Z7255 u119 119),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3780⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z5468,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1762,(R Z6836 u118 118),Z1762,Z1762⟩,⟨(R u57 Z2929 57),(R Z7759 u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4668,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R u85 Z1124 85) 88),Z5845,(R u88 (R u85 Z1124 85) 88),(R u88 (R u85 Z1124 85) 88)⟩,⟨(R u108 Z2154 108),Z6992,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨Z455,Z5113,Z455,Z455⟩,⟨(R u91 Z1389 91),(R Z6100 u128 128),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2350,Z7128,Z2350,Z2350⟩,Z3591⟩,⟨⟨Z676,Z5350,Z676,Z676⟩,⟨Z1542,(R Z6728 u118 118),Z1542,Z1542⟩,⟨(R (R Z2589 u116 116) u118 118),(R Z7317 u118 118),(R (R Z2589 u116 116) u118 118),(R (R Z2589 u116 116) u118 118)⟩,Z3833⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5497,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u104 Z1845 104),Z6869,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2946,(R (R Z7794 u118 118) u119 119),Z2946,Z2946⟩,Z4320⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4919,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1186 85),Z5965,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2222,(R Z7025 u119 119),Z2222,Z2222⟩,Z3276⟩,⟨⟨Z499,Z5158,Z499,Z499⟩,⟨(R u91 Z1423 91),(R Z6218 u116 116),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2382,(R Z7161 u119 119),Z2382,Z2382⟩,Z3644⟩,⟨⟨Z703,Z5388,Z703,Z703⟩,⟨(R u91 Z1580 91),Z6750,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2655,Z7526,Z2655,Z2655⟩,Z3876⟩,⟨⟨Z929,Z5611,Z929,Z929⟩,⟨(R u101 Z1892 101),Z6885,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2978 121),(R (R Z7848 u119 119) u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4544,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,Z5716,Z1004,Z1004⟩,⟨(R u101 Z1940 101),(R Z6916 u128 128),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z3105⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z5072,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1324,(R Z6026 u128 128),Z1324,Z1324⟩,⟨(R u108 Z2270 108),(R Z7050 u118 118),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3412⟩,⟨⟨(R u91 Z558 91),Z5205,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1503,(R Z6566 u128 128),Z1503,Z1503⟩,⟨Z2438,(R Z7213 u119 119),Z2438,Z2438⟩,Z3745⟩,⟨⟨Z763,Z5443,Z763,Z763⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6797,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2776 u56 56),(R Z7695 u119 119),(R Z2776 u56 56),(R Z2776 u56 56)⟩,Z4140⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4600,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5776,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u120 (R u104 Z2051 104) 120),(R Z6955 u116 116),(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,Z3160⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z5093,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u27 Z1364 27),Z6068,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2317 101),(R Z7091 u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3540⟩,⟨⟨Z656,Z5301,Z656,Z656⟩,⟨Z1520,(R (R Z6706 u118 118) u128 128),Z1520,Z1520⟩,⟨Z2541,(R Z7281 u119 119),Z2541,Z2541⟩,Z3811⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z5474,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1786,Z6842,Z1786,Z1786⟩,⟨(R u121 Z2933 121),(R (R Z7763 u116 116) u118 118),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4688,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1132 88),Z5852,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u108 Z2158 108),(R Z6998 u118 118),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3219⟩,⟨⟨Z475,Z5132,Z475,Z475⟩,⟨(R u91 Z1393 91),Z6132,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2354,(R Z7134 u118 118),Z2354,Z2354⟩,Z3604⟩,⟨⟨Z680,Z5361,Z680,Z680⟩,⟨Z1546,Z6732,Z1546,Z1546⟩,⟨(R (R Z2593 u116 116) u118 118),Z7356,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,Z3858⟩,⟨⟨Z883,Z5506,Z883,Z883⟩,⟨(R u108 Z1853 108),(R Z6873 u128 128),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2950 57),(R Z7835 u119 119),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4348⟩⟩,⟨⟨⟨Z141,Z5009,Z141,Z141⟩,⟨(R u88 Z1232 88),Z5990,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u108 Z2253 108),(R Z7029 u119 119),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R Z3288 u56 56)⟩,⟨⟨Z506,Z5164,Z506,Z506⟩,⟨(R u91 Z1427 91),Z6364,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2392,(R Z7165 u119 119),Z2392,Z2392⟩,Z3661⟩,⟨⟨Z707,Z5403,Z707,Z707⟩,⟨(R u91 Z1590 91),Z6759,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2662,(R Z7530 u128 128),Z2662,Z2662⟩,Z3891⟩,⟨⟨Z933,Z5640,Z933,Z933⟩,⟨(R u101 Z1898 101),Z6895,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2982 121),(R (R (R Z7852 u118 118) u119 119) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4560,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1012 u24 24),Z5736,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u37 Z1971 37),Z6923,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u8 Z261 8),Z5078,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1344,Z6032,Z1344,Z1344⟩,⟨(R u108 Z2274 108),Z7058,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3433⟩,⟨⟨(R Z589 u44 44),Z5221,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1508,(R Z6594 u119 119),Z1508,Z1508⟩,⟨(R u108 Z2462 108),Z7242,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3750⟩,⟨⟨Z768,Z5452,Z768,Z768⟩,⟨Z1726,(R Z6803 u118 118),Z1726,Z1726⟩,⟨Z2824,(R Z7721 u119 119),Z2824,Z2824⟩,Z4156⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4620,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5781,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u121 Z2093 121),Z6982,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3178⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z5100,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u91 Z1380 91),Z6084,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2329,Z7118,Z2329,Z2329⟩,Z3569⟩,⟨⟨(R Z668 u69 69),Z5321,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1532,Z6714,Z1532,Z1532⟩,⟨Z2553,(R Z7286 u128 128),Z2553,Z2553⟩,Z3817⟩,⟨⟨(R u16 Z789 16),Z5487,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1813,(R Z6846 u119 119),Z1813,Z1813⟩,⟨(R u121 Z2937 121),(R (R Z7767 u118 118) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4276⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4705,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,Z5860,Z1148,Z1148⟩,⟨Z2170,Z7004,Z2170,Z2170⟩,(R Z3260 u128 128)⟩,⟨⟨Z482,Z5148,Z482,Z482⟩,⟨(R u27 Z1398 27),Z6152,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2371,Z7140,Z2371,Z2371⟩,Z3620⟩,⟨⟨(R u16 Z684 16),Z5371,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u27 Z1554 27),Z6739,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2641 u116 116) u119 119),(R Z7384 u116 116),(R (R Z2641 u116 116) u119 119),(R (R Z2641 u116 116) u119 119)⟩,Z3862⟩,⟨⟨Z901,Z5550,Z901,Z901⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z6877 u128 128),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u57 Z2954 57),(R (R Z7839 u116 116) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4380⟩⟩,⟨⟨⟨Z161,Z5020,Z161,Z161⟩,⟨(R u120 (R u88 Z1240 88) 120),Z6006,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R u108 Z2258 108),(R (R Z7033 u116 116) u128 128),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3341⟩,⟨⟨Z510,Z5173,Z510,Z510⟩,⟨Z1446,(R Z6390 u118 118),Z1446,Z1446⟩,⟨Z2406,(R (R Z7169 u116 116) u128 128),Z2406,Z2406⟩,Z3668⟩,⟨⟨Z717,Z5409,Z717,Z717⟩,⟨(R u91 Z1597 91),(R Z6763 u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2670 u56 56),(R Z7554 u118 118),(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z4080⟩,⟨⟨(R u27 Z941 27),Z5656,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1905,(R Z6899 u119 119),Z1905,Z1905⟩,(R u57 (R u27 Z3015 27) 57),Z4480⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1016 88),Z5760,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z6929 u118 118),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z5083,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1350,Z6040,Z1350,Z1350⟩,⟨(R u37 Z2285 37),(R Z7065 u118 118),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3446⟩,⟨⟨Z605,Z5270,Z605,Z605⟩,⟨Z1512,(R Z6672 u128 128),Z1512,Z1512⟩,⟨Z2488,Z7251,Z2488,Z2488⟩,Z3755⟩,⟨⟨(R Z773 u80 80),Z5463,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1737,Z6830,Z1737,Z1737⟩,⟨(R Z2831 u56 56),(R Z7740 u128 128),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4648,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,Z5796,Z1114,Z1114⟩,⟨(R Z2140 u44 44),(R Z6988 u116 116),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3194⟩,⟨⟨(R u65 Z434 65),Z5107,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1384 91),(R Z6092 u118 118),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2342,(R Z7124 u116 116),Z2342,Z2342⟩,Z3575⟩,⟨⟨(R u16 Z672 16),Z5334,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1537,Z6722,Z1537,Z1537⟩,⟨Z2565,(R (R Z7291 u118 118) u128 128),Z2565,Z2565⟩,Z3822⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z5492,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1821,(R Z6852 u116 116),Z1821,Z1821⟩,⟨(R u121 Z2941 121),(R Z7788 u118 118),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4292⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4732,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u85 Z1176 85) 88),Z5956,(R u88 (R u85 Z1176 85) 88),(R u88 (R u85 Z1176 85) 88)⟩,⟨(R u108 Z2197 108),(R Z7008 u128 128),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3268⟩,⟨⟨Z491,Z5152,Z491,Z491⟩,⟨(R u27 Z1402 27),(R Z6164 u119 119),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2378,(R Z7144 u128 128),Z2378,Z2378⟩,Z3637⟩,⟨⟨Z688,Z5379,Z688,Z688⟩,⟨(R u27 Z1565 27),(R Z6745 u118 118),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2646 u119 119),Z7516,(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3868⟩,⟨⟨Z918,Z5591,Z918,Z918⟩,⟨(R u37 Z1888 37),(R (R Z6881 u118 118) u119 119),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u121 Z2974 121),(R (R Z7843 u116 116) u118 118),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4420⟩⟩,⟨⟨⟨Z181,Z5041,Z181,Z181⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6010,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2262 108),Z7037,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3373⟩,⟨⟨(R u27 Z522 27),Z5178,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1481 85),Z6498,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2418,Z7178,Z2418,Z2418⟩,Z3715⟩,⟨⟨(R Z721 u80 80),Z5417,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1628 u24 24),Z6773,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7559 u119 119),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z4100⟩,⟨⟨(R u91 Z971 91),Z5695,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1913 37),Z6906,(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u121 (R u91 Z3041 91) 121),Z4508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4528,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z982 91),Z5712,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u104 (R u101 Z1935 101) 104),(R Z6913 u116 116),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,(R Z3077 u44 44)⟩,⟨⟨Z191,Z5066,Z191,Z191⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6018 u118 118),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2267 108),Z7047,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3382⟩,⟨⟨(R u91 Z554 91),Z5190,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1496,(R Z6556 u116 116),Z1496,Z1496⟩,⟨Z2432,Z7210,Z2432,Z2432⟩,Z3724⟩,⟨⟨(R u16 Z733 16),Z5440,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6778 u128 128),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2771,(R (R Z7565 u118 118) u128 128),Z2771,Z2771⟩,Z4124⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4588,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1032 88),Z5772,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u101 Z1999 101),Z6950,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z326,Z5089,Z326,Z326⟩,⟨Z1356,Z6062,Z1356,Z1356⟩,⟨(R u101 Z2311 101),Z7086,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3512⟩,⟨⟨Z621,Z5296,Z621,Z621⟩,⟨Z1517,(R (R Z6698 u116 116) u128 128),Z1517,Z1517⟩,⟨(R u121 Z2519 121),(R Z7261 u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3793⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z5470,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1763,(R Z6837 u119 119),Z1763,Z1763⟩,⟨(R u121 Z2930 121),(R Z7760 u118 118),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4672,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1126 85),Z5846,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u108 Z2155 108),Z6995,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R Z3209 u118 118)⟩,⟨⟨Z459,Z5128,Z459,Z459⟩,⟨(R u91 Z1390 91),Z6114,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2351,Z7131,Z2351,Z2351⟩,Z3593⟩,⟨⟨Z677,Z5352,Z677,Z677⟩,⟨Z1543,(R Z6729 u119 119),Z1543,Z1543⟩,⟨(R (R Z2590 u116 116) u118 118),Z7343,(R (R Z2590 u116 116) u118 118),(R (R Z2590 u116 116) u118 118)⟩,Z3835⟩,⟨⟨(R u65 Z866 65),Z5498,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1848,(R Z6870 u116 116),Z1848,Z1848⟩,⟨(R u57 Z2947 57),(R (R Z7795 u118 118) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4931,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1188 85),Z5967,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2250 108),(R Z7026 u128 128),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3277⟩,⟨⟨Z501,Z5159,Z501,Z501⟩,⟨(R u91 Z1424 91),Z6256,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2385,(R Z7162 u128 128),Z2385,Z2385⟩,Z3645⟩,⟨⟨Z704,Z5397,Z704,Z704⟩,⟨(R u91 Z1584 91),Z6754,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2656,(R Z7527 u116 116),Z2656,Z2656⟩,Z3879⟩,⟨⟨Z930,Z5616,Z930,Z930⟩,⟨(R u101 Z1894 101),Z6887,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2979 121),(R (R (R Z7849 u116 116) u118 118) u119 119),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4548,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,Z5732,Z1005,Z1005⟩,⟨Z1958,Z6918,Z1958,Z1958⟩,(R u57 Z3106 57)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z5073,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1329,Z6029,Z1329,Z1329⟩,⟨(R u108 Z2271 108),(R Z7051 u119 119),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3415⟩,⟨⟨Z560,Z5212,Z560,Z560⟩,⟨Z1504,(R Z6586 u116 116),Z1504,Z1504⟩,⟨(R u16 Z2439 16),(R Z7214 u128 128),(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3746⟩,⟨⟨Z764,Z5444,Z764,Z764⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6800,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2777 u56 56),(R Z7696 u128 128),(R Z2777 u56 56),(R Z2777 u56 56)⟩,Z4144⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4604,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5777,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u120 (R u104 Z2054 104) 120),(R Z6956 u118 118),(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,Z3172⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z5095,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u27 Z1377 27),Z6078,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2320 101),(R Z7092 u118 118),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3563⟩,⟨⟨Z660,Z5302,Z660,Z660⟩,⟨Z1526,(R (R Z6708 u118 118) u128 128),Z1526,Z1526⟩,⟨Z2544,(R Z7283 u116 116),Z2544,Z2544⟩,Z3813⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z5478,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1788,Z6843,Z1788,Z1788⟩,⟨(R u121 Z2934 121),(R (R Z7764 u116 116) u119 119),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4252⟩⟩,⟨⟨⟨Z88,Z4692,Z88,Z88⟩,⟨(R u88 Z1133 88),Z5854,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u108 Z2159 108),(R Z6999 u119 119),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3233⟩,⟨⟨Z478,Z5135,Z478,Z478⟩,⟨(R u27 Z1395 27),Z6145,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2355,(R Z7135 u119 119),Z2355,Z2355⟩,Z3613⟩,⟨⟨Z681,Z5366,Z681,Z681⟩,⟨Z1548,Z6734,Z1548,Z1548⟩,⟨Z2594,Z7357,Z2594,Z2594⟩,Z3859⟩,⟨⟨Z894,Z5507,Z894,Z894⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z6874 u116 116),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u57 Z2951 57),(R Z7836 u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4360⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5011,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z5992,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R u108 Z2255 108),(R Z7030 u128 128),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3317⟩,⟨⟨Z507,Z5165,Z507,Z507⟩,⟨(R u91 Z1428 91),Z6366,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2401,(R Z7166 u128 128),Z2401,Z2401⟩,Z3663⟩,⟨⟨Z714,Z5405,Z714,Z714⟩,⟨(R u91 Z1591 91),(R Z6760 u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2663,Z7533,Z2663,Z2663⟩,Z4052⟩,⟨⟨Z934,Z5641,Z934,Z934⟩,⟨(R u101 Z1899 101),Z6896,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 (R u27 Z3003 27) 57),Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4564,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1013,Z5737,Z1013,Z1013⟩,⟨(R u37 Z1972 37),Z6926,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z272,Z5079,Z272,Z272⟩,⟨Z1345,Z6034,Z1345,Z1345⟩,⟨(R u108 Z2275 108),Z7059,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3441⟩,⟨⟨Z593,Z5261,Z593,Z593⟩,⟨Z1509,(R Z6598 u128 128),Z1509,Z1509⟩,⟨(R u104 Z2463 104),(R Z7244 u116 116),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3752⟩,⟨⟨Z770,Z5458,Z770,Z770⟩,⟨Z1733,(R Z6804 u119 119),Z1733,Z1733⟩,⟨(R Z2827 u56 56),Z7735,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z4164⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4624,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,Z5782,Z1095,Z1095⟩,⟨Z2117,Z6983,Z2117,Z2117⟩,Z3180⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z5103,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u91 Z1381 91),(R Z6086 u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2332,Z7119,Z2332,Z2332⟩,Z3570⟩,⟨⟨(R Z669 u69 69),Z5322,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1533,Z6715,Z1533,Z1533⟩,⟨Z2554,(R (R Z7287 u116 116) u118 118),Z2554,Z2554⟩,Z3818⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z5488,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1814,(R Z6847 u128 128),Z1814,Z1814⟩,⟨(R u121 Z2938 121),(R (R Z7768 u119 119) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4280⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4708,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1169 u21 21) u24 24),Z5861,(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,⟨(R Z2193 u44 44),(R Z7005 u116 116),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R (R Z3262 u119 119) u128 128)⟩,⟨⟨Z484,Z5149,Z484,Z484⟩,⟨(R u27 Z1399 27),(R Z6154 u116 116),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2374,(R Z7141 u116 116),Z2374,Z2374⟩,Z3632⟩,⟨⟨(R u16 Z685 16),Z5372,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u27 Z1558 27),Z6742,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2642 u116 116) u119 119),(R Z7386 u119 119),(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩,Z3863⟩,⟨⟨Z908,Z5572,Z908,Z908⟩,⟨(R u37 Z1875 37),(R (R Z6878 u116 116) u118 118),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u57 Z2955 57),(R (R Z7840 u118 118) u119 119),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4396⟩⟩,⟨⟨⟨Z165,Z5028,Z165,Z165⟩,⟨(R u120 (R u88 Z1242 88) 120),Z6007,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u108 Z2259 108),(R (R Z7034 u118 118) u119 119),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3351⟩,⟨⟨Z511,Z5175,Z511,Z511⟩,⟨(R Z1469 u21 21),(R Z6394 u119 119),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2407,(R (R Z7170 u118 118) u119 119),Z2407,Z2407⟩,Z3707⟩,⟨⟨(R Z718 u80 80),Z5410,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u91 Z1598 91),Z6765,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2672 u56 56),(R Z7555 u119 119),(R Z2672 u56 56),(R Z2672 u56 56)⟩,Z4084⟩,⟨⟨(R u27 Z945 27),Z5671,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1910 37),(R Z6900 u128 128),(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R u121 (R u91 Z3029 91) 121),Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4580,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1021 88),Z5767,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z6930 u119 119),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z5085,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1351,Z6046,Z1351,Z1351⟩,⟨(R u37 Z2291 37),(R Z7066 u119 119),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3449⟩,⟨⟨(R u108 Z606 108),Z5271,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1513,(R Z6674 u116 116),Z1513,Z1513⟩,⟨(R u57 Z2490 57),Z7252,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3756⟩,⟨⟨(R Z774 u80 80),Z5464,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1759,Z6833,Z1759,Z1759⟩,⟨(R u57 Z2915 57),(R Z7755 u116 116),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4652,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1115,Z5805,Z1115,Z1115⟩,⟨(R Z2141 u44 44),(R Z6989 u118 118),(R Z2141 u44 44),(R Z2141 u44 44)⟩,Z3203⟩,⟨⟨(R u65 Z437 65),Z5109,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1385 91),(R Z6094 u119 119),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2345,(R Z7125 u118 118),Z2345,Z2345⟩,Z3578⟩,⟨⟨(R u16 Z673 16),Z5340,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1538,Z6725,Z1538,Z1538⟩,⟨Z2577,(R (R Z7292 u119 119) u128 128),Z2577,Z2577⟩,Z3823⟩,⟨⟨(R u16 Z796 16),Z5493,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1822,(R Z6853 u118 118),Z1822,Z1822⟩,⟨(R u121 Z2942 121),(R Z7789 u119 119),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4304⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4905,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u85 Z1177 85) 88),Z5958,(R u88 (R u85 Z1177 85) 88),(R u88 (R u85 Z1177 85) 88)⟩,⟨(R u108 Z2201 108),Z7022,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3270⟩,⟨⟨Z495,Z5154,Z495,Z495⟩,⟨(R u27 Z1403 27),Z6172,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2379,Z7158,Z2379,Z2379⟩,Z3639⟩,⟨⟨Z689,Z5380,Z689,Z689⟩,⟨(R u27 Z1566 27),(R Z6746 u119 119),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2649,(R Z7518 u116 116),Z2649,Z2649⟩,Z3873⟩,⟨⟨Z920,Z5601,Z920,Z920⟩,⟨(R u101 Z1889 101),(R (R Z6882 u118 118) u128 128),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2975 121),(R (R Z7844 u116 116) u119 119),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4424⟩⟩,⟨⟨⟨Z182,Z5045,Z182,Z182⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6011,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2263 108),Z7039,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3375⟩,⟨⟨(R u27 Z531 27),Z5180,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1482 85),Z6512,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2427,Z7182,Z2427,Z2427⟩,Z3716⟩,⟨⟨(R Z723 u80 80),Z5425,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u88 Z1634 88),Z6774,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7561 u116 116) u118 118),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z4104⟩,⟨⟨(R u91 Z973 91),Z5696,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1914 37),Z6907,(R u37 Z1914 37),(R u37 Z1914 37)⟩,Z3052,Z4512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4532,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z985,Z5714,Z985,Z985⟩,⟨(R u101 Z1936 101),(R Z6914 u118 118),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u108 Z3094 108)⟩,⟨⟨(R Z192 u72 72),Z5067,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1307,(R Z6020 u118 118),Z1307,Z1307⟩,⟨(R u108 Z2268 108),Z7048,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3388⟩,⟨⟨(R u91 Z555 91),Z5191,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1500,(R Z6558 u118 118),Z1500,Z1500⟩,⟨Z2433,(R Z7211 u116 116),Z2433,Z2433⟩,Z3742⟩,⟨⟨Z739,Z5441,Z739,Z739⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6795,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2774 u56 56),Z7691,(R Z2774 u56 56),(R Z2774 u56 56)⟩,Z4128⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4592,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1039 u116 116),Z5773,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u120 (R u104 Z2045 104) 120),Z6953,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,Z3155⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z5091,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1357,Z6064,Z1357,Z1357⟩,⟨(R u101 Z2313 101),Z7089,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3538⟩,⟨⟨Z640,Z5297,Z640,Z640⟩,⟨Z1518,(R (R Z6702 u118 118) u119 119),Z1518,Z1518⟩,⟨(R u121 Z2525 121),Z7278,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3799⟩,⟨⟨(R u16 Z783 16),Z5471,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1765,(R Z6838 u128 128),Z1765,Z1765⟩,⟨(R u121 Z2931 121),(R Z7761 u119 119),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4676,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1127 85),Z5850,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u108 Z2156 108),Z6996,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R (R Z3210 u118 118) u128 128)⟩,⟨⟨Z471,Z5129,Z471,Z471⟩,⟨(R u91 Z1391 91),Z6116,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2352,Z7132,Z2352,Z2352⟩,Z3594⟩,⟨⟨Z678,Z5357,Z678,Z678⟩,⟨Z1544,(R Z6730 u128 128),Z1544,Z1544⟩,⟨(R Z2591 u116 116),Z7347,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3841⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5500,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z6871 u118 118),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u57 Z2948 57),(R (R Z7796 u119 119) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4332⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4989,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1229 88),Z5974,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u108 Z2251 108),(R Z7027 u116 116),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3280⟩,⟨⟨Z504,Z5162,Z504,Z504⟩,⟨(R u91 Z1425 91),Z6358,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2388,(R Z7163 u116 116),Z2388,Z2388⟩,Z3649⟩,⟨⟨Z705,Z5401,Z705,Z705⟩,⟨(R u91 Z1585 91),Z6755,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2657,(R Z7528 u118 118),Z2657,Z2657⟩,Z3881⟩,⟨⟨Z931,Z5632,Z931,Z931⟩,⟨(R u101 Z1895 101),Z6891,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2980 121),(R (R (R Z7850 u116 116) u118 118) u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4552,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1010 u24 24),Z5733,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u37 Z1969 37),Z6921,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z5074,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1330,Z6030,Z1330,Z1330⟩,⟨(R u108 Z2272 108),(R Z7052 u128 128),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3417⟩,⟨⟨Z565,Z5214,Z565,Z565⟩,⟨Z1506,(R Z6588 u116 116),Z1506,Z1506⟩,⟨(R u16 Z2445 16),Z7238,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3747⟩,⟨⟨Z765,Z5445,Z765,Z765⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6801,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2778,Z7699,Z2778,Z2778⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4612,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5778,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u104 (R Z2059 u72 72) 104),(R Z6957 u119 119),(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,Z3173⟩,⟨⟨(R Z352 u69 69),Z5096,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1378 91),Z6080,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2322 101),(R Z7093 u119 119),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3564⟩,⟨⟨(R Z665 u69 69),Z5317,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1527,(R (R Z6710 u119 119) u128 128),Z1527,Z1527⟩,⟨Z2547,(R Z7284 u118 118),Z2547,Z2547⟩,Z3814⟩,⟨⟨(R u16 Z787 16),Z5479,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1791,(R Z6844 u116 116),Z1791,Z1791⟩,⟨(R u121 Z2935 121),(R (R Z7765 u116 116) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4264⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4700,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1135 88),Z5855,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2162,(R Z7000 u128 128),Z2162,Z2162⟩,(R (R Z3258 u119 119) u128 128)⟩,⟨⟨Z480,Z5136,Z480,Z480⟩,⟨(R u27 Z1396 27),Z6147,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2367,(R Z7136 u128 128),Z2367,Z2367⟩,Z3615⟩,⟨⟨(R u16 Z682 16),Z5367,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1549,Z6737,Z1549,Z1549⟩,⟨Z2598,(R Z7358 u116 116),Z2598,Z2598⟩,Z3860⟩,⟨⟨Z896,Z5508,Z896,Z896⟩,⟨(R u104 Z1857 104),(R Z6875 u118 118),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z2952 57),(R (R Z7837 u116 116) u118 118),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4364⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5016,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5994,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R u108 Z2256 108),(R (R Z7031 u116 116) u118 118),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3326⟩,⟨⟨Z508,Z5171,Z508,Z508⟩,⟨(R u91 Z1429 91),(R Z6386 u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2403,(R (R Z7167 u116 116) u118 118),Z2403,Z2403⟩,Z3665⟩,⟨⟨Z715,Z5406,Z715,Z715⟩,⟨(R u91 Z1592 91),(R Z6761 u118 118),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2667,(R Z7535 u116 116),Z2667,Z2667⟩,Z4056⟩,⟨⟨Z935,Z5642,Z935,Z935⟩,⟨(R u101 Z1901 101),(R Z6897 u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 (R u27 Z3012 27) 57),Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4568,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1014 u24 24),Z5741,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u37 Z1973 37),Z6927,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z5081,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1347,Z6036,Z1347,Z1347⟩,⟨Z2276,Z7062,Z2276,Z2276⟩,Z3443⟩,⟨⟨(R u108 Z595 108),Z5262,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1510,(R Z6658 u116 116),Z1510,Z1510⟩,⟨(R u108 (R u104 Z2466 104) 108),(R Z7246 u119 119),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3753⟩,⟨⟨(R Z771 u80 80),Z5461,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1734,(R Z6805 u128 128),Z1734,Z1734⟩,⟨(R Z2829 u56 56),(R Z7737 u116 116),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z4180⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4628,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1112,Z5786,Z1112,Z1112⟩,⟨Z2135,Z6986,Z2135,Z2135⟩,Z3181⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z5105,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u91 Z1382 91),(R Z6088 u116 116),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2335,Z7122,Z2335,Z2335⟩,Z3572⟩,⟨⟨(R Z670 u69 69),Z5324,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1535,Z6720,Z1535,Z1535⟩,⟨Z2557,(R (R Z7289 u116 116) u128 128),Z2557,Z2557⟩,Z3820⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z5489,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1817,Z6850,Z1817,Z1817⟩,⟨(R u121 Z2939 121),(R Z7784 u118 118),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4284⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4724,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1170 u21 21) u24 24),Z5862,(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨(R Z2194 u44 44),(R Z7006 u118 118),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3265⟩,⟨⟨Z485,Z5150,Z485,Z485⟩,⟨(R u27 Z1400 27),(R Z6158 u118 118),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2376,(R Z7142 u118 118),Z2376,Z2376⟩,Z3633⟩,⟨⟨(R u16 Z686 16),Z5376,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u27 Z1559 27),Z6743,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2644 u116 116),(R Z7391 u128 128),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3864⟩,⟨⟨Z909,Z5574,Z909,Z909⟩,⟨(R u37 Z1876 37),(R (R Z6879 u116 116) u119 119),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u57 Z2956 57),(R (R Z7841 u118 118) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4412⟩⟩,⟨⟨⟨Z175,Z5037,Z175,Z175⟩,⟨(R u120 (R u88 Z1245 88) 120),Z6008,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R u108 Z2260 108),(R (R Z7035 u118 118) u128 128),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3359⟩,⟨⟨Z512,Z5176,Z512,Z512⟩,⟨Z1470,(R Z6398 u128 128),Z1470,Z1470⟩,⟨Z2414,(R (R Z7171 u118 118) u128 128),Z2414,Z2414⟩,Z3708⟩,⟨⟨(R Z719 u80 80),Z5411,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1606,Z6769,Z1606,Z1606⟩,⟨Z2700,(R Z7557 u116 116),Z2700,Z2700⟩,Z4088⟩,⟨⟨(R u27 Z954 27),Z5691,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1911 37),Z6901,(R u37 Z1911 37),(R u37 Z1911 37)⟩,(R u121 (R u91 Z3038 91) 121),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4584,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 Z1026 88),Z5768,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z6931 u128 128),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z298 u69 69),Z5086,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1353,Z6048,Z1353,Z1353⟩,⟨(R u101 Z2304 101),(R Z7067 u128 128),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3471⟩,⟨⟨(R u108 Z607 108),Z5276,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1514,(R Z6684 u119 119),Z1514,Z1514⟩,⟨(R u57 Z2493 57),(R Z7253 u116 116),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3757⟩,⟨⟨(R Z775 u80 80),Z5466,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1760,Z6834,Z1760,Z1760⟩,⟨(R u57 Z2924 57),(R Z7756 u118 118),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4656,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u85 Z1122 85) 88),Z5840,(R u88 (R u85 Z1122 85) 88),(R u88 (R u85 Z1122 85) 88)⟩,⟨(R u108 Z2144 108),(R Z6990 u119 119),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨(R u65 Z443 65),Z5110,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1387 91),(R Z6096 u119 119),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2346,(R Z7126 u119 119),Z2346,Z2346⟩,Z3579⟩,⟨⟨(R u16 Z674 16),Z5341,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1539,Z6726,Z1539,Z1539⟩,⟨Z2587,Z7310,Z2587,Z2587⟩,Z3824⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z5494,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1828,(R Z6854 u119 119),Z1828,Z1828⟩,⟨(R u121 Z2943 121),(R (R Z7792 u116 116) u119 119),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4308⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4911,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1180 88),Z5960,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u108 Z2203 108),(R Z7023 u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3271⟩,⟨⟨Z497,Z5155,Z497,Z497⟩,⟨(R u91 Z1421 91),Z6194,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2380,(R Z7159 u116 116),Z2380,Z2380⟩,Z3641⟩,⟨⟨Z690,Z5381,Z690,Z690⟩,⟨(R u27 Z1570 27),(R Z6747 u128 128),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2650,Z7522,Z2650,Z2650⟩,Z3874⟩,⟨⟨Z922,Z5602,Z922,Z922⟩,⟨(R u101 Z1890 101),(R (R Z6883 u119 119) u128 128),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2976 121),(R (R Z7845 u116 116) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4428⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5057,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6012,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2264 108),Z7042,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3376⟩,⟨⟨(R u91 Z541 91),Z5181,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1483,(R Z6518 u116 116),Z1483,Z1483⟩,⟨Z2429,Z7205,Z2429,Z2429⟩,Z3718⟩,⟨⟨Z724,Z5431,Z724,Z724⟩,⟨(R u88 Z1643 88),(R Z6775 u116 116),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2760,(R (R Z7562 u116 116) u119 119),Z2760,Z2760⟩,Z4112⟩,⟨⟨(R u91 Z977 91),Z5700,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1915 37),Z6908,(R u37 Z1915 37),(R u37 Z1915 37)⟩,(R Z3073 u44 44),Z4516⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24305 ok24305)
