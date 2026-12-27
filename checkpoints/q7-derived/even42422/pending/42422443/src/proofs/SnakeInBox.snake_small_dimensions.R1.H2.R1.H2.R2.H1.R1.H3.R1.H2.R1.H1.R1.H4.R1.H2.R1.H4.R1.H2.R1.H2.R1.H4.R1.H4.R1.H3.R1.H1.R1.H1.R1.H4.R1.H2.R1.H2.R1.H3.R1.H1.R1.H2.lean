import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s42720 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 8191237177614407335996) (lf 57349)) (node (lf 12416524425) (lf 963877534721294388) (lf 12416524425) (lf 12416524425)) (node (lf 811075) (lf 1144052857240010876) (lf 811075) (lf 811075)) (node (lf 197920146899044) (lf 1062924286097997832) (lf 197920146899044) (lf 197920146899044))) (node (node (lf 5570256915) (lf 3350935) (lf 1153042459476590672) (lf 5570256915)) (node (lf 106114751733905) (lf 1135032463510175844) (lf 106114751733905) (lf 106114751733905)) (node (lf 14430134419) (lf 5369126926) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762365821102) (lf 792718200033984526) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10404369013426501148690) (lf 3359091) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12416622761) (lf 1116998270368809024) (lf 12416622761) (lf 12416622761)) (node (lf 6241869851) (lf 98418102419504) (lf 6241869851) (lf 6241869851)) (node (lf 16712114361) (lf 8191075029336124031002) (lf 16712114361) (lf 16712114361))) (node (node (lf 53330676293663) (lf 878294296783290396) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100905971885) (lf 9298167905236374257692) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371954918371161194654) (lf 1112518863486812228) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 115457138711704186634747966) (lf 8117450185926272122912) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1543577607) (lf 3522841) (lf 8707854098070271393852) (lf 1543577607)) (node (lf 1351139265865973805) (lf 1135014320964337722) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 12027664488512300269574) (lf 16576307214) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846282987) (lf 7231844327605877866504) (lf 16846282987) (lf 16846282987))) (node (node (lf 116560313385106) (lf 3342663) (lf 116560313385106) (lf 116560313385106)) (node (lf 1532083) (lf 774704907478728732) (lf 1532083) (lf 1532083)) (node (lf 16443482325) (lf 140754065293326) (lf 16443482325) (lf 16443482325)) (node (lf 111830139851395718072385586) (lf 846773490995822606) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4093911069) (lf 3416479) (lf 4093911069) (lf 4093911069)) (node (lf 138001528627387) (lf 1135030261064368224) (lf 138001528627387) (lf 138001528627387)) (node (lf 68725987057749) (lf 1071955129416925232) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816731) (lf 8191201130125690634266) (lf 17114816731) (lf 17114816731))) (node (node (lf 123708011454623) (lf 878294296917508126) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228243487) (lf 131954818482216) (lf 4228243487) (lf 4228243487)) (node (lf 12987084341976450596896) (lf 129754385449030) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 70927023841377) (lf 8191345248612301635616) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 92918464454791) (lf 3375405) (lf 999906875724660804) (lf 92918464454791)) (node (lf 61027123585039) (lf 125357748936804) (lf 61027123585039) (lf 61027123585039)) (node (lf 1925327) (lf 98415418064904) (lf 1925327) (lf 1925327)) (node (lf 139104396091621) (lf 846751501434454024) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14429642887) (lf 3408215) (lf 14429642887) (lf 14429642887)) (node (lf 466967) (lf 954849992085504030) (lf 466967) (lf 466967)) (node (lf 14967038103) (lf 1062947928685772826) (lf 14967038103) (lf 14967038103)) (node (lf 8121131109) (lf 1153024867290284046) (lf 8121131109) (lf 8121131109))) (node (node (lf 1302559) (lf 107213927612460) (lf 1302559) (lf 1302559)) (node (lf 68723570860061) (lf 1144024266716463128) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053652125) (lf 103362079621180) (lf 139103053652125) (lf 139103053652125)) (node (lf 114852675792889672658288700) (lf 990876586591518746) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8265006124671490523280) (lf 109964250382376) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 35738221944865) (lf 1008916279371497518) (lf 35738221944865) (lf 35738221944865)) (node (lf 15504023779) (lf 135805524607056) (lf 15504023779) (lf 15504023779)) (node (lf 141304358969537) (lf 9445579739234849751088) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 17985536004) (lf 3506485) (lf 129749620490310) (lf 17985536004)) (node (lf 1369121227842879528) (lf 1026938375871692886) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 5302181903) (lf 98416625664014) (lf 5302181903) (lf 5302181903)) (node (lf 69826438324271) (lf 1062924286098456584) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12416458905) (lf 3514795) (lf 12416458905) (lf 12416458905)) (node (lf 1368215) (lf 109962840899630) (lf 1368215) (lf 1368215)) (node (lf 14295834777) (lf 87966299349024) (lf 14295834777) (lf 14295834777)) (node (lf 16443547861) (lf 129749620490254) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606352326811) (lf 878287699444989976) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557187765) (lf 900822190524940316) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825364418591) (lf 1153024870713393212) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104664527069) (lf 792721500716531744) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15503532199) (lf 1035935128222482476) (lf 15503532199) (lf 15503532199)) (node (lf 106115557105825) (lf 9298167925027583557696) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099008066820260036) (lf 1153057309057876060) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 9482770506746634698944) (lf 1062946276331094064) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 548871) (lf 3293453) (lf 103359462293564) (lf 548871)) (node (lf 15772016813) (lf 131954483036212) (lf 15772016813) (lf 15772016813)) (node (lf 1613893) (lf 1135039062526099552) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 6493947543058389352456) (lf 1925227) (lf 1925227))) (node (node (lf 10403111059) (lf 3522881) (lf 1071986461069115472) (lf 10403111059)) (node (lf 7084346957107568115856) (lf 1135033563021803622) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 64327672045637) (lf 120958292295694) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192107185) (lf 84667764260878) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 837756402579759250) (lf 3539315) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526425) (lf 123158725263456) (lf 12953526425) (lf 12953526425)) (node (lf 14832853203) (lf 135801497845808) (lf 14832853203) (lf 14832853203)) (node (lf 8523849851) (lf 6936768489915630878746) (lf 8523849851) (lf 8523849851))) (node (node (lf 53330676293657) (lf 878304192388087836) (lf 53330676293657) (lf 53330676293657)) (node (lf 9298023808194401697964) (lf 1117024659453181980) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1843297) (lf 1153029268759904324) (lf 1843297) (lf 1843297)) (node (lf 141304358985951) (lf 9445615759235775758368) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 4764852231) (lf 3326235) (lf 8781650081564498575420) (lf 4764852231)) (node (lf 1548461) (lf 963877535526600768) (lf 1548461) (lf 1548461)) (node (lf 13490487432) (lf 98415417606152) (lf 13490487432) (lf 13490487432)) (node (lf 1941613) (lf 8191075019440519381000) (lf 1941613) (lf 1941613))) (node (node (lf 2080579607) (lf 3260747) (lf 2080579607) (lf 2080579607)) (node (lf 11363716799950966136882) (lf 109961632940060) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 2007253) (lf 806241100657721370) (lf 2007253) (lf 2007253)) (node (lf 2007251) (lf 990888681219162126) (lf 2007251) (lf 2007251))) (node (node (lf 10478164998020239958042) (lf 3383707) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819325083) (lf 136355549151352) (lf 12819325083) (lf 12819325083)) (node (lf 12839492374438441861204) (lf 1153018270221000752) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2072701) (lf 882790194058133530) (lf 2072701) (lf 2072701))) (node (node (lf 106113677893777) (lf 109964250300446) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575599) (lf 1117024660258488360) (lf 12953575599) (lf 12953575599)) (node (lf 123710025212065) (lf 140754065293382) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023611969) (lf 8707863089876363362336) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 110512261111943) (lf 3440943) (lf 8191345268403510935620) (lf 110512261111943)) (node (lf 12819243183) (lf 138551888470140) (lf 12819243183) (lf 12819243183)) (node (lf 1053962173398220994) (lf 135798813491208) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 139104396091565) (lf 8707709954294892953608) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10330428900450345598984) (lf 3178845) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 974871) (lf 1144001176435408926) (lf 974871) (lf 974871)) (node (lf 16711868629) (lf 1153006175592538138) (lf 16711868629) (lf 16711868629)) (node (lf 8389566549) (lf 999906875724562446) (lf 8389566549) (lf 8389566549))) (node (node (lf 18144022421519) (lf 107215269789760) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738221912093) (lf 7895918118056491204636) (lf 35738221912093) (lf 35738221912093)) (node (lf 9298167940976811278492) (lf 1112510066856788028) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224768237) (lf 1153006175592775706) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 15369412777) (lf 1026927928699289640) (lf 15369412777) (lf 15369412777)) (node (lf 70922862469153) (lf 9298023803242437673012) (lf 70922862469153) (lf 70922862469153)) (node (lf 6778806341) (lf 135805658841168) (lf 6778806341) (lf 6778806341)) (node (lf 141304224751841) (lf 8191237171017337569328) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1216014782356905990) (lf 3424567) (lf 1062970465587003462) (lf 1216014782356905990)) (node (lf 106114751783085) (lf 1135024766928781398) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040845519) (lf 96760446189582) (lf 16040845519) (lf 16040845519)) (node (lf 13503584176538449985582) (lf 999873890375827464) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1515673) (lf 3539307) (lf 1515673) (lf 1515673)) (node (lf 1515577) (lf 109963243552820) (lf 1515577) (lf 1515577)) (node (lf 16711950489) (lf 1112511164489383968) (lf 16711950489) (lf 16711950489)) (node (lf 1040503) (lf 1071977664975962126) (lf 1040503) (lf 1040503))) (node (node (lf 855771900802187414) (lf 878307490654584856) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 103916399665325) (lf 1080969474154692636) (lf 103916399665325) (lf 103916399665325)) (node (lf 105785658228184424395685918) (lf 107764152582212) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9445872513900345131228) (lf 8781442900588476366880) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1035923583082487942) (lf 878307492130979886) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 141300197695649) (lf 1144046259633373248) (lf 141300197695649) (lf 141300197695649)) (node (lf 7449927751) (lf 1071986461069115443) (lf 7449927751) (lf 7449927751)) (node (lf 3195139) (lf 8707854091473201627184) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597575) (lf 3244303) (lf 1071960072789737532) (lf 1597575)) (node (lf 128655344124076) (lf 878307492936286266) (lf 128655344124076) (lf 128655344124076)) (node (lf 11953940565910645915652) (lf 9372081019704308629600) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960547) (lf 693629114774667272) (lf 7449960547) (lf 7449960547))) (node (node (lf 12147990675) (lf 3227973) (lf 8781650099156684619868) (lf 12147990675)) (node (lf 8855301943827497287824) (lf 138554572824700) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1531287651155091524) (lf 135804584968206) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 132507124990128) (lf 846764694902669326) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 981886983952621714) (lf 3424633) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622809) (lf 136352864796792) (lf 16711622809) (lf 16711622809)) (node (lf 16846151899) (lf 1112510066051481648) (lf 16846151899) (lf 16846151899)) (node (lf 8523833435) (lf 8117360110635189665818) (lf 8523833435) (lf 8523833435))) (node (node (lf 88521357631633) (lf 963877533110681628) (lf 88521357631633) (lf 88521357631633)) (node (lf 1564735) (lf 9372062967922403770396) (lf 1564735) (lf 1564735)) (node (lf 70925010329681) (lf 7986610246) (lf 70925010329681) (lf 70925010329681)) (node (lf 140203773386943) (lf 1062937480237989920) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 11208302727) (lf 3440927) (lf 9445804925813288452156) (lf 11208302727)) (node (lf 15906250925) (lf 131954280783936) (lf 15906250925) (lf 15906250925)) (node (lf 876635) (lf 1112473779482869768) (lf 876635) (lf 876635)) (node (lf 68726792429613) (lf 7231916385199915925512) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10268893331) (lf 3211601) (lf 10268893331) (lf 10268893331)) (node (lf 12685090997) (lf 131951865495580) (lf 12685090997) (lf 12685090997)) (node (lf 16443416773) (lf 1112496870435356698) (lf 16443416773) (lf 16443416773)) (node (lf 2056419) (lf 1153018270220419086) (lf 2056419) (lf 2056419))) (node (node (lf 12684861595) (lf 3539327) (lf 12684861595) (lf 12684861595)) (node (lf 1548349) (lf 1144050654458658936) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441811996) (lf 882808889044140092) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889558125) (lf 8707745992987516633114) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 123705863905425) (lf 1035935127282958366) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819325087) (lf 7084387488397454164012) (lf 12819325087) (lf 12819325087)) (node (lf 17248821469) (lf 135804450734160) (lf 17248821469) (lf 17248821469)) (node (lf 70926620958785) (lf 9445795903220870905888) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 110512261243017) (lf 3178801) (lf 8707863109667572662340) (lf 110512261243017)) (node (lf 16040452263) (lf 1008922877850550356) (lf 16040452263) (lf 16040452263)) (node (lf 129757137707204) (lf 1062947927477813256) (lf 129757137707204) (lf 129757137707204)) (node (lf 130307497500845) (lf 882780299124572168) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10330428900450345598984) (lf 3162463) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515687) (lf 1134999474738790440) (lf 1515687) (lf 1515687)) (node (lf 15101255833) (lf 1112485875721568288) (lf 15101255833) (lf 15101255833)) (node (lf 7852433461) (lf 5369282574) (lf 7852433461) (lf 7852433461))) (node (node (lf 34636696870927) (lf 123158389719136) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570810909) (lf 1080956280014962716) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690034775) (lf 1112511166368432188) (lf 53332690034775) (lf 53332690034775)) (node (lf 139105067180221) (lf 9445723842328297963546) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15302295720) (lf 1135014319756378152) (lf 15302295720) (lf 15302295720)) (node (lf 96718788228421268288176160) (lf 9298023806540972556346) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 13134604257418382426180) (lf 140754065293392) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 141304224555201) (lf 96762392526896) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 97317584773257) (lf 3359035) (lf 1071978764487606342) (lf 97317584773257)) (node (lf 106114751783057) (lf 131956428505155) (lf 106114751783057) (lf 106114751783057)) (node (lf 22549241934) (lf 103366105989134) (lf 22549241934) (lf 22549241934)) (node (lf 132507192058031) (lf 8707854069482969071624) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1269787) (lf 3309933) (lf 1269787) (lf 1269787)) (node (lf 8120639541) (lf 864793392700719162) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867253227672) (lf 1071955128343183392) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2089207) (lf 1153051255569743886) (lf 2089207) (lf 2089207))) (node (node (lf 999903581619609750) (lf 1008913529116033048) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 139100906021021) (lf 1117002669220626460) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202833862815) (lf 990899676335603763) (lf 140202833862815) (lf 140202833862815)) (node (lf 9335178535360133824700) (lf 846764696245076000) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3288670217) (lf 1035935128356700206) (lf 3288670217) (lf 3288670217)) (node (lf 9445602264933595545760) (lf 1144037464077221984) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1108016365720846502) (lf 693629111150690312) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3416479) (lf 8781650074967428808752) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 4630585349) (lf 3375385) (lf 1062952873400860732) (lf 4630585349)) (node (lf 4094042157) (lf 1026927929907249210) (lf 4094042157) (lf 4094042157)) (node (lf 1026932878649893058) (lf 1117024664419237990) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906726115) (lf 8781343808202534502408) (lf 15906726115) (lf 15906726115))) (node (node (lf 14295670937) (lf 3162439) (lf 9445804952201567518828) (lf 14295670937)) (node (lf 483379) (lf 1144052856904466556) (lf 483379) (lf 483379)) (node (lf 121510330785989) (lf 130853897093134) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007733) (lf 990879885126008846) (lf 1007733) (lf 1007733))) (node (node (lf 51129505521691) (lf 3187075) (lf 51129505521691) (lf 51129505521691)) (node (lf 94905178124558541550665754) (lf 131955757809750) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 1062947930162167856) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 7231970438291049119770) (lf 16980599019) (lf 16980599019))) (node (node (lf 106113677910169) (lf 131954482839580) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523358271) (lf 1144024267119116318) (lf 8523358271) (lf 8523358271)) (node (lf 53332555735073) (lf 135804450734150) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445881518900173848766) (lf 999887084515360800) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1188963496369373188) (lf 3277089) (lf 1062957271447289924) (lf 1188963496369373188)) (node (lf 26941189316623) (lf 1144021520621748288) (lf 26941189316623) (lf 26941189316623)) (node (lf 1794253) (lf 846775145363636232) (lf 1794253) (lf 1794253)) (node (lf 13429788191944845590572) (lf 8707655911099364409352) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10671546515) (lf 3375445) (lf 10671546515) (lf 10671546515)) (node (lf 16443220149) (lf 783713206245113886) (lf 16443220149) (lf 16443220149)) (node (lf 12618104422856248672278) (lf 98416626106394) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1859763) (lf 990895278289027086) (lf 1859763) (lf 1859763))) (node (node (lf 14832378013) (lf 107212853870620) (lf 14832378013) (lf 14832378013)) (node (lf 68723839311931) (lf 8264843990133075312664) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890928797) (lf 103362079539260) (lf 123709890928797) (lf 123709890928797)) (node (lf 68727329366109) (lf 990876586591436826) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8264866511433774596240) (lf 1135014319085289502) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 17114325151) (lf 131954818514988) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564941984) (lf 135804584968272) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304359002353) (lf 8117414165925346115632) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 900812294652502150) (lf 3375413) (lf 9445795923012080205892) (lf 900812294652502150)) (node (lf 26941189365801) (lf 1117009268907638868) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449747535) (lf 1112519958971924488) (lf 7449747535) (lf 7449747535)) (node (lf 9298240007368015970476) (lf 9445615746041636225032) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1253527) (lf 3375457) (lf 1253527) (lf 1253527)) (node (lf 1466519) (lf 864785696119324716) (lf 1466519) (lf 1466519)) (node (lf 15101239497) (lf 1112496870838009888) (lf 15101239497) (lf 15101239497)) (node (lf 16712114357) (lf 130849266253838) (lf 16712114357) (lf 16712114357))) (node (node (lf 86441664369572614550798358) (lf 16107724944) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 95509714830349899919687708) (lf 9297933718055750565916) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 69825498701855) (lf 1112518862949941308) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224719037) (lf 9445795899922336022554) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3154452519) (lf 878307491996762156) (lf 3154452519) (lf 3154452519)) (node (lf 106115691421857) (lf 1135017070146060352) (lf 106115691421857) (lf 106115691421857)) (node (lf 134706081079493) (lf 1062970466325332060) (lf 134706081079493) (lf 134706081079493)) (node (lf 141303419248833) (lf 1071953475719970864) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 96767761850504) (lf 3506491) (lf 1153052355081388102) (lf 96767761850504)) (node (lf 132503030833321) (lf 1144037463741677664) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107603027) (lf 4698038286) (lf 6107603027) (lf 6107603027)) (node (lf 140203773452463) (lf 8781713103371979554824) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10404224882845128286226) (lf 3285391) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825541145) (lf 1135009370343440442) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 1112492473865175088) (lf 1794139) (lf 1794139)) (node (lf 8658034805) (lf 7231844337501482516506) (lf 8658034805) (lf 8658034805))) (node (node (lf 35736342749213) (lf 1116999920173121560) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557073053) (lf 1080981568782778396) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202699579551) (lf 1112511166905303108) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023726687) (lf 8781496943784004911136) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 11342766217) (lf 878304193998700596) (lf 11342766217) (lf 11342766217)) (node (lf 1597507) (lf 1144040762612105318) (lf 1597507) (lf 1597507)) (node (lf 8121016421) (lf 882780298318823432) (lf 8121016421) (lf 8121016421)) (node (lf 3178761) (lf 9445804919216218685488) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155653) (lf 3195149) (lf 8707746011679214305340) (lf 155653)) (node (lf 101716705222793) (lf 1008913530995081268) (lf 101716705222793) (lf 101716705222793)) (node (lf 1614019) (lf 9150621006130030886998) (lf 1614019) (lf 1614019)) (node (lf 1621361843396968488) (lf 1071931485486956552) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 1237139) (lf 3375425) (lf 1062971565098647632) (lf 1237139)) (node (lf 132504104607913) (lf 1144039662764933220) (lf 132504104607913) (lf 132504104607913)) (node (lf 8043744303020015894674) (lf 12013142030) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372026984762097385646) (lf 846761396367736846) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 102815008792731) (lf 3391859) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622745) (lf 1135012668878323776) (lf 12416622745) (lf 12416622745)) (node (lf 6376087635) (lf 96765009772592) (lf 6376087635) (lf 6376087635)) (node (lf 17249018041) (lf 8707583863400931000346) (lf 17249018041) (lf 17249018041))) (node (node (lf 35736342732825) (lf 878296495806578716) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100905971869) (lf 9371954881531346681884) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918371161129118) (lf 1071964470836232243) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 115457138711704186634616894) (lf 8191237162221244547104) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4764803079) (lf 3162395) (lf 8781641074365243818044) (lf 4764803079)) (node (lf 1450157) (lf 1144021520219095098) (lf 1450157) (lf 1450157)) (node (lf 12027736546106338197510) (lf 16576462899) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1958123) (lf 720650711867850760) (lf 1958123) (lf 1958123))) (node (node (lf 116560313417874) (lf 3162443) (lf 116560313417874) (lf 116560313417874)) (node (lf 1466515) (lf 810733704497758236) (lf 1466515) (lf 1466515)) (node (lf 1810645) (lf 806232304564568090) (lf 1810645) (lf 1810645)) (node (lf 2023669) (lf 882802288551657486) (lf 2023669) (lf 2023669))) (node (node (lf 6241394717) (lf 3441021) (lf 6241394717) (lf 6241394717)) (node (lf 12685107355) (lf 1144037460319125600) (lf 12685107355) (lf 12685107355)) (node (lf 53332555767837) (lf 1112519961656279088) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816699) (lf 8707709964190497603610) (lf 17114816699) (lf 17114816699))) (node (node (lf 88521223381137) (lf 878296495940796446) (lf 88521223381137) (lf 88521223381137)) (node (lf 8523341871) (lf 1144024267790204968) (lf 8523341871) (lf 8523341871)) (node (lf 12987084341976316379168) (lf 135805524607046) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 70927023841345) (lf 8707854082677108604960) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 110510650499207) (lf 3391789) (lf 1062957271447371844) (lf 110510650499207)) (node (lf 11142112670088899641358) (lf 126457260564582) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1794243) (lf 135798813409288) (lf 1794243) (lf 1794243)) (node (lf 132507057823949) (lf 846751502105542664) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7895918115861830975622) (lf 3424599) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 974905) (lf 963857191340261406) (lf 974905) (lf 974905)) (node (lf 1108007568553951382) (lf 1112518860668239898) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131093) (lf 107756837699598) (lf 8121131093) (lf 8121131093))) (node (node (lf 18144022454287) (lf 107214061830190) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738221977645) (lf 1080987066072563736) (lf 35738221977645) (lf 35738221977645)) (node (lf 9298167940976811344076) (lf 135802303152188) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 114852675792889672121417788) (lf 999883785980477466) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1306097771362959395) (lf 954870334661230632) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 70922862567473) (lf 1144024268192858158) (lf 70922862567473) (lf 70922862567473)) (node (lf 15772459235) (lf 130849266335795) (lf 15772459235) (lf 15772459235)) (node (lf 141304358904033) (lf 882802288686039088) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 17985536028) (lf 3522869) (lf 130849266335814) (lf 17985536028)) (node (lf 1369129474381430828) (lf 1035945575126450262) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7449862223) (lf 135800021008398) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291503) (lf 1071931485487415304) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1319065) (lf 3539297) (lf 1319065) (lf 1319065)) (node (lf 2023591) (lf 131953073455150) (lf 2023591) (lf 2023591)) (node (lf 16711852185) (lf 98417028759584) (lf 16711852185) (lf 16711852185)) (node (lf 16443547829) (lf 130849266335758) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606352326807) (lf 878288798956634136) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557187757) (lf 1080966175619760156) (lf 106115557187757) (lf 106115557187757)) (node (lf 105785658228184424664186958) (lf 1153024867290767420) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139104664527037) (lf 8117360113933724549152) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11745419399) (lf 131954482970668) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728433) (lf 9371954901322555981888) (lf 141300197728433) (lf 141300197728433)) (node (lf 1892455) (lf 1062971569863491678) (lf 1892455) (lf 1892455)) (node (lf 9482770504547611443392) (lf 1071953475720052784) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 548883) (lf 3326221) (lf 990895278289109052) (lf 548883)) (node (lf 15772115117) (lf 1116999922052169780) (lf 15772115117) (lf 15772115117)) (node (lf 1459221260487139394) (lf 1144046261780856928) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7449976939) (lf 6936669400828223897608) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161207443) (lf 3547567) (lf 1153051255569743952) (lf 14161207443)) (node (lf 8855301943827497320616) (lf 1144040762276560998) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12544308438262509879364) (lf 135804450734094) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303419363505) (lf 1062934181702746126) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 981871590655615122) (lf 3252619) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711688377) (lf 125357748519012) (lf 16711688377) (lf 16711688377)) (node (lf 16846135515) (lf 990888681219186736) (lf 16846135515) (lf 16846135515)) (node (lf 8389615723) (lf 7231916395095520575514) (lf 8389615723) (lf 8389615723))) (node (node (lf 10625756950164884652056) (lf 878307490923020316) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401632412) (lf 1135039057962696732) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332690051153) (lf 1153057307447263300) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358887647) (lf 87966299504672) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4764917767) (lf 3490077) (lf 9445732868219250393148) (lf 4764917767)) (node (lf 1941677) (lf 1008913531800387648) (lf 1941677) (lf 1941677)) (node (lf 647235) (lf 135798812950536) (lf 647235) (lf 647235)) (node (lf 68726792478821) (lf 8707583853505326350344) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 5838675991) (lf 3293515) (lf 5838675991) (lf 5838675991)) (node (lf 11363716799950966136882) (lf 963856091828633628) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 134705007206597) (lf 1112485875318915098) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007219) (lf 999895880608120846) (lf 2007219) (lf 2007219))) (node (node (lf 10805813403) (lf 3408255) (lf 10805813403) (lf 10805813403)) (node (lf 138001528610971) (lf 138554572406908) (lf 138001528610971) (lf 138001528610971)) (node (lf 12839366271999406669852) (lf 1153057306105086000) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889607277) (lf 882790194729222170) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 123705863938193) (lf 963877533244899358) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953575583) (lf 6862999537914772619308) (lf 12953575583) (lf 12953575583)) (node (lf 17248821471) (lf 120952453726259) (lf 17248821471) (lf 17248821471)) (node (lf 70926889590881) (lf 8781650066171335786528) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 92919001391241) (lf 3457327) (lf 8707854102468317904964) (lf 92919001391241)) (node (lf 16040468655) (lf 139651399532611) (lf 16040468655) (lf 16040468655)) (node (lf 14832738501) (lf 990866690986631176) (lf 14832738501) (lf 14832738501)) (node (lf 132507057627309) (lf 8781496930589865377800) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1261025489527685128) (lf 3195229) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 93696104730989123072213014) (lf 109962438246440) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430150809) (lf 792721498770374688) (lf 14430150809) (lf 14430150809)) (node (lf 8389566517) (lf 1062957271447273486) (lf 8389566517) (lf 8389566517))) (node (node (lf 34636831121423) (lf 13423370384) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723839311917) (lf 8264852999531353325596) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298154428528259072156) (lf 999902477677985843) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224768221) (lf 8191345245313766752282) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 15369412781) (lf 1035935127954047016) (lf 15369412781) (lf 15369412781)) (node (lf 96716463925156082222497824) (lf 1144024268595511348) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852630117) (lf 140746078945331) (lf 7852630117) (lf 7852630117)) (node (lf 141304224751809) (lf 8707746005082144538672) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1216014783430647814) (lf 3473719) (lf 1071977664975962182) (lf 1216014783430647814)) (node (lf 106114751783081) (lf 1144031966183538774) (lf 106114751783081) (lf 106114751783081)) (node (lf 15973728463) (lf 98418102239246) (lf 15973728463) (lf 15973728463)) (node (lf 13503584176538181550126) (lf 1062924286098538504) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 101715631349897) (lf 3178861) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543157) (lf 1008905282241953844) (lf 4362543157) (lf 4362543157)) (node (lf 16711753881) (lf 1062947929088426016) (lf 16711753881) (lf 16711753881)) (node (lf 974951) (lf 1062971565098647566) (lf 974951) (lf 974951))) (node (node (lf 999887088878043286) (lf 109964250251288) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 103916399665309) (lf 1026930676673052700) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202833862875) (lf 135802839941188) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445872513900345131196) (lf 9445525687243228184608) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1384489) (lf 109964250431534) (lf 1384489) (lf 1384489)) (node (lf 141300197630113) (lf 1144030867007455316) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449927719) (lf 1071986465699643500) (lf 7449927719) (lf 7449927719)) (node (lf 3227907) (lf 8781641067768174051376) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597587) (lf 3260687) (lf 1153024867290366012) (lf 1597587)) (node (lf 15704998060) (lf 109964250529850) (lf 15704998060) (lf 15704998060)) (node (lf 125907840344261) (lf 1080990369707769956) (lf 125907840344261) (lf 125907840344261)) (node (lf 8255299691) (lf 8117261021547782684680) (lf 8255299691) (lf 8255299691))) (node (node (lf 14295670931) (lf 3260741) (lf 9445732885811436437596) (lf 14295670931)) (node (lf 8855301943827363070096) (lf 139654084452478) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14832804051) (lf 129754385448974) (lf 14832804051) (lf 14832804051)) (node (lf 1153054011731837104) (lf 882793492458504206) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1286173) (lf 3449251) (lf 1286173) (lf 1286173)) (node (lf 9150449853405299277976) (lf 138551888052348) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14967070875) (lf 999895880608145456) (lf 14967070875) (lf 14967070875)) (node (lf 8523833403) (lf 8707655920994969059354) (lf 8523833403) (lf 8523833403))) (node (node (lf 106113677910173) (lf 1008913529384468508) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592315) (lf 9372080982320913285148) (lf 4362592315) (lf 4362592315)) (node (lf 53332689952801) (lf 16576544838) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445881521099734106334) (lf 1071944679626948640) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 91269532549255) (lf 3490079) (lf 107757508804676) (lf 91269532549255)) (node (lf 130304812916909) (lf 131954483134528) (lf 130304812916909) (lf 130304812916909)) (node (lf 1486246157188972610) (lf 720650710592782344) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1639378441399517284) (lf 792708305905909768) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10671562903) (lf 3244369) (lf 10671562903) (lf 10671562903)) (node (lf 12685090997) (lf 1116978479159509020) (lf 12685090997) (lf 12685090997)) (node (lf 1761367) (lf 84667093377050) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 882808885621522446) (lf 2056403) (lf 2056403))) (node (node (lf 14832345243) (lf 3309953) (lf 14832345243) (lf 14832345243)) (node (lf 35738222026805) (lf 1144052853481914492) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053766869) (lf 1112496872717058108) (lf 139103053766869) (lf 139103053766869)) (node (lf 70926889492573) (lf 8781532969282489057306) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 123708011454617) (lf 131951999082526) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325179) (lf 9297996777246626889772) (lf 17114325179) (lf 17114325179)) (node (lf 15101304993) (lf 122052099571763) (lf 15101304993) (lf 15101304993)) (node (lf 14167680482238421270592) (lf 7231970450385677025328) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 756688309946753158) (lf 3211569) (lf 8781650085962545086532) (lf 756688309946753158)) (node (lf 16040583343) (lf 1026937276360065108) (lf 16040583343) (lf 16040583343)) (node (lf 1695823) (lf 1112518859460280328) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167116) (lf 8117450172732132589576) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1261038684137005064) (lf 3211615) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1515671) (lf 1144006673993547816) (lf 1515671) (lf 1515671)) (node (lf 16711868617) (lf 846764694902824992) (lf 16711868617) (lf 16711868617)) (node (lf 16980582645) (lf 120952453644302) (lf 16980582645) (lf 16980582645))) (node (node (lf 52228882915343) (lf 125357412974692) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570745373) (lf 900814493943431196) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690034719) (lf 1062952873400696883) (lf 53332690034719) (lf 53332690034719)) (node (lf 139105067049149) (lf 8707863086577828479002) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15302295724) (lf 1144021519011135528) (lf 15302295724) (lf 15302295724)) (node (lf 96718788228421268019740704) (lf 1144024268998164538) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 130307497681093) (lf 999920075568562268) (lf 130307497681093) (lf 130307497681093)) (node (lf 141303956250849) (lf 990888681219342384) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 10738606216) (lf 3391803) (lf 1153043558988234822) (lf 10738606216)) (node (lf 132504104607919) (lf 131956429316192) (lf 132504104607919) (lf 132504104607919)) (node (lf 184724396580942) (lf 135802302988302) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735759) (lf 8781641045777941495816) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 17044376608787) (lf 3342701) (lf 17044376608787) (lf 17044376608787)) (node (lf 4362543145) (lf 109963646206010) (lf 4362543145) (lf 4362543145)) (node (lf 1117010369560772760) (lf 1071944680231256096) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2023655) (lf 1153052355081388046) (lf 2023655) (lf 2023655))) (node (node (lf 999903581552459926) (lf 1026927927625547800) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115557138605) (lf 1135017067730141212) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699612375) (lf 990899682174271556) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872510601273245884) (lf 8117414157129253093408) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 3825541129) (lf 1116999921649516590) (lf 3825541129) (lf 3825541129)) (node (lf 9445602264933595480224) (lf 131956697792612) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 135255434215590) (lf 720650709317566472) (lf 135255434215590) (lf 135255434215590)) (node (lf 3514795) (lf 9445732861622180626480) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 565253) (lf 3408153) (lf 1071960072789819452) (lf 565253)) (node (lf 59927477755949) (lf 1035935129162006586) (lf 59927477755949) (lf 59927477755949)) (node (lf 1026937276696404162) (lf 1135043461646352504) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16846266603) (lf 9445426594857286320136) (lf 16846266603) (lf 16846266603))) (node (node (lf 14295670941) (lf 3211591) (lf 14295670941) (lf 14295670941)) (node (lf 417827) (lf 131951597060120) (lf 417827) (lf 417827)) (node (lf 14832804051) (lf 135805658841102) (lf 14832804051) (lf 14832804051)) (node (lf 958547) (lf 999887084514967566) (lf 958547) (lf 958547))) (node (node (lf 4093878299) (lf 3219847) (lf 4093878299) (lf 4093878299)) (node (lf 11585104751532957909018) (lf 1144031962760986710) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725987057755) (lf 1062946277069520944) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 846761397039104026) (lf 16980599003) (lf 16980599003))) (node (node (lf 123705863954585) (lf 1116999920441557020) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228341807) (lf 1135039058096914462) (lf 4228341807) (lf 4228341807)) (node (lf 70925010313249) (lf 122052099489843) (lf 70925010313249) (lf 70925010313249)) (node (lf 9408965512754617893054) (lf 1062937480238071840) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1188972292462395396) (lf 3326241) (lf 1071964470836248644) (lf 1188972292462395396)) (node (lf 34637904994319) (lf 116561655914580) (lf 34637904994319) (lf 34637904994319)) (node (lf 1925325) (lf 1112492471180820488) (lf 1925325) (lf 1925325)) (node (lf 1639378441399468076) (lf 8781442887394336833544) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 14429642899) (lf 3391829) (lf 14429642899) (lf 14429642899)) (node (lf 16443220149) (lf 810734804009386014) (lf 16443220149) (lf 16443220149)) (node (lf 12618104419007622332438) (lf 84670381948954) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9224480056518695862450) (lf 999902477677985806) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121508719763613) (lf 86871082819614) (lf 121508719763613) (lf 121508719763613)) (node (lf 33539064504365) (lf 1080949682676662296) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709890863261) (lf 135802303070268) (lf 123709890863261) (lf 123709890863261)) (node (lf 68726792364093) (lf 1062934181703106586) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8265006124671624773784) (lf 1144021518340046878) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1581121) (lf 1080987067414741036) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 129749620490291) (lf 6913040483) (lf 6913040483)) (node (lf 141304359002337) (lf 8191201142220318539824) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 900812294652559497) (lf 3391797) (lf 9445804930211334963268) (lf 900812294652559497)) (node (lf 35737416622125) (lf 1135023667417153620) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465167) (lf 1153019920025387016) (lf 5436465167) (lf 5436465167)) (node (lf 9298226494919463764140) (lf 74772159971336) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 88520954929289) (lf 3408225) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564839) (lf 109962706681900) (lf 1564839) (lf 1564839)) (node (lf 16711950549) (lf 87965628260384) (lf 16711950549) (lf 16711950549)) (node (lf 16980549861) (lf 140746078863374) (lf 16980549861) (lf 16980549861))) (node (node (lf 86441664369572614550765582) (lf 136352529252472) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 95509714830349899919622172) (lf 900815593455075356) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 69825364451415) (lf 1071960072789655603) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304224653533) (lf 6936768493214165762080) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6912548903) (lf 109964250415148) (lf 6912548903) (lf 6912548903)) (node (lf 106115691323553) (lf 1144024269400817728) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443613413) (lf 1112518865097424988) (lf 16443613413) (lf 16443613413)) (node (lf 9482770506747171700960) (lf 1153018270220599344) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 96767761850504) (lf 3522875) (lf 999920069864292432) (lf 96767761850504)) (node (lf 106114751766673) (lf 1035953271707844708) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107619411) (lf 12013060110) (lf 6107619411) (lf 6107619411)) (node (lf 9372026984762366017742) (lf 9445795890026731372552) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10404368998033204142098) (lf 3309935) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8120639529) (lf 109964048859200) (lf 8120639529) (lf 8120639529)) (node (lf 6376104027) (lf 882803945067020336) (lf 6376104027) (lf 6376104027)) (node (lf 8658034745) (lf 720660607472500762) (lf 8658034745) (lf 8658034745))) (node (node (lf 53328528793629) (lf 1135014318682636312) (lf 53328528793629) (lf 53328528793629)) (node (lf 139101174472877) (lf 9371909845535072895004) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202699514015) (lf 1062957271447273523) (lf 140202699514015) (lf 140202699514015)) (node (lf 70927023726655) (lf 9445579730438756728864) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 97318121824393) (lf 878307492533633076) (lf 97318121824393) (lf 97318121824393)) (node (lf 565315) (lf 136355549610104) (lf 565315) (lf 565315)) (node (lf 6913040425) (lf 74771488423944) (lf 6913040425) (lf 6913040425)) (node (lf 3211529) (lf 882808885755805756) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 548869) (lf 3244301) (lf 8781532987974186729532) (lf 548869)) (node (lf 828759099802173576) (lf 1026927929504596020) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1728707) (lf 1135039061855010902) (lf 1728707) (lf 1728707)) (node (lf 197918938923048) (lf 1152996279987585032) (lf 197918938923048) (lf 197918938923048))) (node (node (lf 1269907) (lf 3408193) (lf 1071978764487606352) (lf 1269907)) (node (lf 132503030800529) (lf 131956831969382) (lf 132503030800529) (lf 132503030800529)) (node (lf 1744981) (lf 16576544782) (lf 1744981) (lf 1744981)) (node (lf 9372022478413690945710) (lf 882790193923571726) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 102814874558611) (lf 3424627) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622837) (lf 1144019868133081152) (lf 16711622837) (lf 16711622837)) (node (lf 6376087579) (lf 135801497763888) (lf 6376087579) (lf 6376087579)) (node (lf 1153058410315284664) (lf 8781370839695903424538) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 53328528777241) (lf 810733699330375708) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100905906333) (lf 1080989265364287516) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371954918370892693662) (lf 1071964475467087940) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457138711701987074490430) (lf 8707745996286051516448) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1543626759) (lf 3195163) (lf 9445723861019995635772) (lf 1543626759)) (node (lf 12685025453) (lf 109964250579008) (lf 12685025453) (lf 12685025453)) (node (lf 98531217821735768159698950) (lf 135805658841139) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925347) (lf 720650712538939400) (lf 1925347) (lf 1925347))) (node (node (lf 116560313417880) (lf 3195211) (lf 116560313417880) (lf 116560313417880)) (node (lf 1482805) (lf 837755302262030364) (lf 1482805) (lf 1482805)) (node (lf 16443416773) (lf 1112477079225761818) (lf 16443416773) (lf 16443416773)) (node (lf 2056437) (lf 96761721257998) (lf 2056437) (lf 2056437))) (node (node (lf 51131384602653) (lf 3539325) (lf 51131384602653) (lf 51131384602653)) (node (lf 16845873339) (lf 131956697333860) (lf 16845873339) (lf 16845873339)) (node (lf 68725987057693) (lf 1153018270220443696) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 8781496940485470027802) (lf 16846119099) (lf 16846119099))) (node (node (lf 106113677893785) (lf 878297595452440606) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341855) (lf 1080989266169593896) (lf 8523341855) (lf 8523341855)) (node (lf 15101321437) (lf 130849266253875) (lf 15101321437) (lf 15101321437)) (node (lf 70927023808609) (lf 8781641058972081029152) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 92919001325703) (lf 3440941) (lf 1071964470836330564) (lf 92919001325703)) (node (lf 11142328850567662002214) (lf 16107765955) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1925315) (lf 74772159815688) (lf 1925315) (lf 1925315)) (node (lf 132507057823917) (lf 8117414143935113560072) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1253401) (lf 3490135) (lf 1253401) (lf 1253401)) (node (lf 417815) (lf 1008893187614048286) (lf 417815) (lf 417815)) (node (lf 15101255893) (lf 1071941381091909658) (lf 15101255893) (lf 15101255893)) (node (lf 8121131061) (lf 107757508788238) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636831121435) (lf 107214464483380) (lf 34636831121435) (lf 34636831121435)) (node (lf 35738221977629) (lf 1135039057694261272) (lf 35738221977629) (lf 35738221977629)) (node (lf 8265136760400524181660) (lf 990895278289027123) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 114852565098911132447113276) (lf 1062934181703188506) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12148121769) (lf 963877533915988008) (lf 12148121769) (lf 12148121769)) (node (lf 70922862567457) (lf 7084387492795500675124) (lf 70922862567457) (lf 70922862567457)) (node (lf 1053968771944571074) (lf 130853897093200) (lf 1053968771944571074) (lf 1053968771944571074)) (node (lf 141304358904001) (lf 882802289357127728) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 147337511141380) (lf 3359031) (lf 140746078945350) (lf 147337511141380)) (node (lf 1369129474381430824) (lf 131955758227542) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 6375989263) (lf 87964353036302) (lf 6375989263) (lf 6375989263)) (node (lf 13503584176538450182222) (lf 1152996279988043784) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 12416393353) (lf 3539301) (lf 12416393353) (lf 12416393353)) (node (lf 2023575) (lf 837768496401563700) (lf 2023575) (lf 2023575)) (node (lf 16711950537) (lf 135800424103968) (lf 16711950537) (lf 16711950537)) (node (lf 16443416757) (lf 140746078945294) (lf 16443416757) (lf 16443416757))) (node (node (lf 122608365609119) (lf 878294296514854936) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557187741) (lf 900825489059872796) (lf 106115557187741) (lf 106115557187741)) (node (lf 105784551419033653416149022) (lf 1153057306910392380) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104664395965) (lf 8191147090228696973344) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15503581351) (lf 1116999921515298860) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728417) (lf 1117024661869101120) (lf 141300197728417) (lf 141300197728417)) (node (lf 7449927779) (lf 1112518865231642718) (lf 7449927779) (lf 7449927779)) (node (lf 9482761497348356702400) (lf 1153018270220681264) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 9518817198302440767492) (lf 3162383) (lf 999902477678067772) (lf 9518817198302440767492)) (node (lf 12483674284) (lf 1135014320561684532) (lf 12483674284) (lf 12483674284)) (node (lf 1459212463387459588) (lf 9298276029010826690656) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7315742819) (lf 7231817306008113594376) (lf 7315742819) (lf 7315742819))) (node (node (lf 14161240211) (lf 3178821) (lf 1153052355081388112) (lf 14161240211)) (node (lf 8855234388183685070992) (lf 136355549569144) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1531287651155091538) (lf 122052099334158) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 141303419347121) (lf 1071941381091704846) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 981886983952629915) (lf 3375481) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416524441) (lf 126457260146790) (lf 12416524441) (lf 12416524441)) (node (lf 14832853147) (lf 990890336124108848) (lf 14832853147) (lf 14832853147)) (node (lf 8389615707) (lf 792718201510559770) (lf 8389615707) (lf 8389615707))) (node (node (lf 10625756967207516225564) (lf 109964250284060) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298010295745849426076) (lf 1144046257217454108) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010329693) (lf 5369282611) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358756543) (lf 990879885126320160) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 4765048839) (lf 3359007) (lf 8781713131959281877052) (lf 4765048839)) (node (lf 15906349229) (lf 1026927930309902400) (lf 15906349229) (lf 15906349229)) (node (lf 745551) (lf 693629112828510216) (lf 745551) (lf 745551)) (node (lf 59930565189677) (lf 8781370829800298774536) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 5838725143) (lf 3342667) (lf 5838725143) (lf 5838725143)) (node (lf 1387172460663054386) (lf 1008892088102420508) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 14832804037) (lf 846775146571595802) (lf 14832804037) (lf 14832804037)) (node (lf 2056439) (lf 1062946276330831886) (lf 2056439) (lf 2056439))) (node (node (lf 103914654638235) (lf 3441023) (lf 103914654638235) (lf 103914654638235)) (node (lf 16845856923) (lf 139654084034686) (lf 16845856923) (lf 16845856923)) (node (lf 12839492374438441861148) (lf 882808885621522483) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889607261) (lf 8117450182627737239578) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 123708011454621) (lf 1008913529518686238) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114341567) (lf 7084360466799689891884) (lf 17114341567) (lf 17114341567)) (node (lf 15101321377) (lf 120958292295760) (lf 15101321377) (lf 15101321377)) (node (lf 70926889590849) (lf 9445732852826087604256) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 110511187435657) (lf 3506479) (lf 8781641078763290329156) (lf 110511187435657)) (node (lf 131403519221927) (lf 139651400097918) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906480325) (lf 999873890375589896) (lf 15906480325) (lf 15906480325)) (node (lf 139104127590605) (lf 9445579717244617195528) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1261038684137005078) (lf 3277149) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1515699) (lf 131952670801960) (lf 1515699) (lf 1515699)) (node (lf 15101255881) (lf 806241101060374560) (lf 15101255881) (lf 15101255881)) (node (lf 7852564565) (lf 1071964470836232206) (lf 7852564565) (lf 7852564565))) (node (node (lf 52229017165839) (lf 116561319952468) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723839311901) (lf 9371657643955939688476) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298167940976408625308) (lf 999902483382517820) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224768189) (lf 8707854079378573721626) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 12081004712) (lf 131954482937896) (lf 12081004712) (lf 12081004712)) (node (lf 96718788228421268288241712) (lf 1080987067951611956) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315693637) (lf 140749501890640) (lf 7315693637) (lf 7315693637)) (node (lf 141304224686305) (lf 8781532981377116962864) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1216014783430770703) (lf 3506487) (lf 1153042459476590662) (lf 1216014783430770703)) (node (lf 97318524493969) (lf 1026943873429831776) (lf 97318524493969) (lf 97318524493969)) (node (lf 184724396580942) (lf 135801497583630) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735787) (lf 1071931485487497224) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10805780617) (lf 3195245) (lf 10805780617) (lf 10805780617)) (node (lf 3825639465) (lf 131953476108340) (lf 3825639465) (lf 3825639465)) (node (lf 1117015867253227720) (lf 1112518861070893088) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 974935) (lf 1071978764487606286) (lf 974935) (lf 974935))) (node (node (lf 8191210140627843104918) (lf 954870333587488792) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100906021045) (lf 1035937875927810076) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202833862871) (lf 107764152664132) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445872513900345000124) (lf 7231970441589584003104) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2751782921) (lf 954870335063883822) (lf 2751782921) (lf 2751782921)) (node (lf 7121298999747529801888) (lf 1144031966519083094) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6912794663) (lf 1112519965682810988) (lf 6912794663) (lf 6912794663)) (node (lf 3252619) (lf 9445723854422925869104) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 13020315782) (lf 3293455) (lf 990895278289190972) (lf 13020315782)) (node (lf 15704998062) (lf 963877535123947578) (lf 15704998062) (lf 15704998062)) (node (lf 125908377215173) (lf 1117024664285020260) (lf 125908377215173) (lf 125908377215173)) (node (lf 13355992209000642732130) (lf 8191047997842755108872) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 12147990681) (lf 3293509) (lf 8781713149551467921500) (lf 12147990681)) (node (lf 1466419) (lf 1135043458626453624) (lf 1466419) (lf 1466419)) (node (lf 14295916741) (lf 135805524606990) (lf 14295916741) (lf 14295916741)) (node (lf 140753663541424) (lf 87965628104718) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 2214830107) (lf 3506553) (lf 2214830107) (lf 2214830107)) (node (lf 1531963) (lf 139651399680126) (lf 1531963) (lf 1531963)) (node (lf 14698569883) (lf 999897535378866224) (lf 14698569883) (lf 14698569883)) (node (lf 8255266875) (lf 8781442897289941483546) (lf 8255266875) (lf 8255266875))) (node (node (lf 123705863954589) (lf 1026927927893983260) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592303) (lf 1080958479172468766) (lf 4362592303) (lf 4362592303)) (node (lf 70925010329633) (lf 120952453644339) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445881521099734106302) (lf 1153009474127577120) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1122313) (lf 3178785) (lf 990899676335620164) (lf 1122313)) (node (lf 15906349229) (lf 1116999922857476160) (lf 15906349229) (lf 15906349229)) (node (lf 1695949) (lf 806232303356608520) (lf 1695949) (lf 1695949)) (node (lf 1639370194860933164) (lf 792708306576998408) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10268893319) (lf 3293521) (lf 10268893319) (lf 10268893319)) (node (lf 1515701) (lf 1144000076923781148) (lf 1515701) (lf 1515701)) (node (lf 52232641470535) (lf 98416626024474) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056371) (lf 103358791122958) (lf 2056371) (lf 2056371))) (node (node (lf 121508719730843) (lf 107212585435160) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026797) (lf 6346382606463792283672) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053766813) (lf 103358791122995) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889492541) (lf 9445615755937240875034) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 123708011454609) (lf 131954482855966) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819226783) (lf 1080969475228434476) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474209) (lf 122057803939920) (lf 141302345474209) (lf 141302345474209)) (node (lf 14167680481138641207360) (lf 846773491667009584) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 900803498022609030) (lf 3309873) (lf 9445732872617296904260) (lf 900803498022609030)) (node (lf 1071961176731410598) (lf 1035944475614822484) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436465223) (lf 1071931485487259656) (lf 5436465223) (lf 5436465223)) (node (lf 9298240007368016167084) (lf 8707745983091911983112) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10805780631) (lf 3318163) (lf 10805780631) (lf 10805780631)) (node (lf 1564851) (lf 783720902826508332) (lf 1564851) (lf 1564851)) (node (lf 14430052505) (lf 1112492472791433248) (lf 14430052505) (lf 14430052505)) (node (lf 16712114405) (lf 122052099489806) (lf 16712114405) (lf 16712114405))) (node (node (lf 52228882882575) (lf 126456924602470) (lf 52228882882575) (lf 52228882882575)) (node (lf 95507501207548606221221916) (lf 8264916049926136627228) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 69825498701911) (lf 1062952878165819452) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224719085) (lf 8781650062872800903194) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125356406571176) (lf 878300894926897196) (lf 125356406571176) (lf 125356406571176)) (node (lf 96718788228420168508112928) (lf 1080987068354265146) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 15906676963) (lf 1112511168515915868) (lf 15906676963) (lf 15906676963)) (node (lf 141303956250817) (lf 999895880608301104) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 11812348040) (lf 3440955) (lf 1071986461069115462) (lf 11812348040)) (node (lf 132503030849681) (lf 1117015865977405536) (lf 132503030849681) (lf 132503030849681)) (node (lf 22549364817) (lf 107764152565774) (lf 22549364817) (lf 22549364817)) (node (lf 140203907735727) (lf 8707863076682223829000) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 32437673631771) (lf 3162479) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543129) (lf 1008908580776837178) (lf 4362543129) (lf 4362543129)) (node (lf 1117015867253129368) (lf 1153057305031344160) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2023639) (lf 6493974574551758274586) (lf 2023639) (lf 2023639))) (node (node (lf 1318945) (lf 1035935126880305176) (lf 1318945) (lf 1318945)) (node (lf 106115557138589) (lf 1144024266984898588) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202699612319) (lf 1112510067393658948) (lf 140202699612319) (lf 140202699612319)) (node (lf 2089087) (lf 8191201133424225517600) (lf 2089087) (lf 2089087))) (node (node (lf 10920724719606218145800) (lf 1135014320159031342) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 9445602264933327044768) (lf 1144039663100477540) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 135255904018598) (lf 792708304429236232) (lf 135255904018598) (lf 135255904018598)) (node (lf 3547567) (lf 8781713125362212110384) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1105927) (lf 3424537) (lf 1153024867290447932) (lf 1105927)) (node (lf 7315267629) (lf 131954483085370) (lf 7315267629) (lf 7315267629)) (node (lf 1026937276964839618) (lf 1144050660901109880) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1941739) (lf 6493974564656153624584) (lf 1941739) (lf 1941739))) (node (node (lf 98966516727954) (lf 3227975) (lf 98966516727954) (lf 98966516727954)) (node (lf 417811) (lf 711654512695427100) (lf 417811) (lf 417811)) (node (lf 14295916741) (lf 140746078707726) (lf 14295916741) (lf 14295916741)) (node (lf 958515) (lf 1062937480237678606) (lf 958515) (lf 958515))) (node (node (lf 6241361947) (lf 3375485) (lf 6241361947) (lf 6241361947)) (node (lf 12819341499) (lf 131956428898400) (lf 12819341499) (lf 12819341499)) (node (lf 51133398294557) (lf 1112518862144634928) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980598971) (lf 846761397710192666) (lf 16980598971) (lf 16980598971))) (node (node (lf 106113677910161) (lf 1135014318951071772) (lf 106113677910161) (lf 106113677910161)) (node (lf 4228341791) (lf 1144046257351671838) (lf 4228341791) (lf 4228341791)) (node (lf 70925010214945) (lf 122057803939910) (lf 70925010214945) (lf 70925010214945)) (node (lf 2105473) (lf 1071944679627030560) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1188972293469052934) (lf 3457315) (lf 1153029265336877124) (lf 1188972293469052934)) (node (lf 61027123601455) (lf 117661167542358) (lf 61027123601455) (lf 61027123601455)) (node (lf 1695939) (lf 882803942382665736) (lf 1695939) (lf 1695939)) (node (lf 139104396091627) (lf 9445525674049088651272) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10671546503) (lf 3490133) (lf 10671546503) (lf 10671546503)) (node (lf 2007221) (lf 837756401773658142) (lf 2007221) (lf 2007221)) (node (lf 12618104422856248573974) (lf 135800021450778) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007157) (lf 1062952873400696846) (lf 2007157) (lf 2007157))) (node (node (lf 14832607389) (lf 107212988088350) (lf 14832607389) (lf 14832607389)) (node (lf 68723570860085) (lf 1080958478769815576) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218653) (lf 103359462211635) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658419804) (lf 1071941381092065306) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8265006124671624773776) (lf 878296496611885096) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356260913) (lf 1135039059036438572) (lf 35738356260913) (lf 35738356260913)) (node (lf 7181475939) (lf 129754385449040) (lf 7181475939) (lf 7181475939)) (node (lf 141304359002305) (lf 8707709976285125509168) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 3020136453) (lf 3424565) (lf 120952453726278) (lf 3020136453)) (node (lf 35737416622121) (lf 1144030866671910996) (lf 35737416622121) (lf 35737416622121)) (node (lf 6375989319) (lf 1153057303420731400) (lf 6375989319) (lf 6375989319)) (node (lf 9298240007367613317292) (lf 990866690986786824) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10268893321) (lf 3440993) (lf 10268893321) (lf 10268893321)) (node (lf 1564823) (lf 1008900884195442732) (lf 1564823) (lf 1564823)) (node (lf 15101239449) (lf 98417028677664) (lf 15101239449) (lf 15101239449)) (node (lf 16980549845) (lf 120952453726222) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521357615255) (lf 138551552508028) (lf 88521357615255) (lf 88521357615255)) (node (lf 95509714816837451367415836) (lf 7895990175650529263644) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 52232909938719) (lf 1112519962461585468) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304224653501) (lf 7231916398394055458848) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6912598055) (lf 1008913530458210348) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744817) (lf 1080987068756918336) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676933) (lf 1071977664975962163) (lf 15906676933) (lf 15906676933)) (node (lf 9482770506747171700928) (lf 990888681219424304) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1204243) (lf 3277117) (lf 1062970465587003472) (lf 1204243)) (node (lf 132504104607917) (lf 131956697751652) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698586323) (lf 7986528270) (lf 14698586323) (lf 14698586323)) (node (lf 9372026984762366017710) (lf 9445804897225986129928) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10404369013426501156891) (lf 3342703) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8120639513) (lf 1008911879311720512) (lf 8120639513) (lf 8120639513)) (node (lf 6241869907) (lf 1112496871911751728) (lf 6241869907) (lf 6241869907)) (node (lf 13872528070710259515448) (lf 720660608143589402) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 35736342749209) (lf 1144021517937393688) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472861) (lf 1080987066340999196) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918371161194702) (lf 1062957276212330564) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 69826438225983) (lf 882793492593016864) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12416589993) (lf 109964250480692) (lf 12416589993) (lf 12416589993)) (node (lf 581699) (lf 138554572865660) (lf 581699) (lf 581699)) (node (lf 8121016361) (lf 74772159512584) (lf 8121016361) (lf 8121016361)) (node (lf 3227913) (lf 882808886426894396) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155655) (lf 3260685) (lf 9445615774628938547260) (lf 155655)) (node (lf 12550791341) (lf 1035935128759353396) (lf 12550791341) (lf 12550791341)) (node (lf 1859779) (lf 1117024664016584800) (lf 1859779) (lf 1859779)) (node (lf 197920146898984) (lf 5903651732698609958920) (lf 197920146898984) (lf 197920146898984))) (node (node (lf 1728659) (lf 3440961) (lf 1153043558988234832) (lf 1728659)) (node (lf 132504104607889) (lf 1117019164512288870) (lf 132504104607889) (lf 132504104607889)) (node (lf 51132995625029) (lf 120952453488654) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303419363565) (lf 84667093172238) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 120409073901723) (lf 3506547) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526441) (lf 116561655496788) (lf 12953526441) (lf 12953526441)) (node (lf 14967087323) (lf 98418102501424) (lf 14967087323) (lf 14967087323)) (node (lf 2056315) (lf 9445453626350655242266) (lf 2056315) (lf 2056315))) (node (node (lf 53330676293661) (lf 878300893853155356) (lf 53330676293661) (lf 53330676293661)) (node (lf 7084401006900703232156) (lf 1080990364875931676) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9371950412022486253726) (lf 1112519962998456388) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358985967) (lf 8781532972581023940640) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 2617368583) (lf 3277083) (lf 8707863105269526151228) (lf 2617368583)) (node (lf 15906250925) (lf 954870336271843392) (lf 15906250925) (lf 15906250925)) (node (lf 13490495625) (lf 74770213355528) (lf 13490495625) (lf 13490495625)) (node (lf 2056427) (lf 8117288043145546956808) (lf 2056427) (lf 2056427))) (node (node (lf 1237015) (lf 3244363) (lf 1237015) (lf 1237015)) (node (lf 1387141674337476658) (lf 864776900026302492) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 1745093) (lf 792718200235491354) (lf 1745093) (lf 1745093)) (node (lf 2007267) (lf 96762392346638) (lf 2007267) (lf 2007267))) (node (node (lf 6241624093) (lf 3359103) (lf 6241624093) (lf 6241624093)) (node (lf 138001394393243) (lf 131956831551590) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718556701) (lf 1153019922709741616) (lf 68725718556701) (lf 68725718556701)) (node (lf 9372081034554964132026) (lf 9445579727140221845530) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 123705863938201) (lf 878307491057238046) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953575611) (lf 1080990365681238056) (lf 12953575611) (lf 12953575611)) (node (lf 141302345490653) (lf 140749501890630) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023808577) (lf 9445723845626832846880) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 110511187370119) (lf 3408175) (lf 1153029265336959044) (lf 110511187370119)) (node (lf 11879702695) (lf 136352865214584) (lf 11879702695) (lf 11879702695)) (node (lf 1925339) (lf 98415418146824) (lf 1925339) (lf 1925339)) (node (lf 139104396091597) (lf 8191201120230085984264) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 31338296188937) (lf 3539287) (lf 31338296188937) (lf 31338296188937)) (node (lf 516119) (lf 131951999713310) (lf 516119) (lf 516119)) (node (lf 14430150857) (lf 1071955127940530202) (lf 14430150857) (lf 14430150857)) (node (lf 8389566565) (lf 990899676335603726) (lf 8389566565) (lf 8389566565))) (node (node (lf 52229017165851) (lf 107214867136570) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723839311925) (lf 6346391615862070296604) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298167940976811344028) (lf 990895284127760444) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 114852675792886373586534460) (lf 1071941381092147226) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15369347241) (lf 1008913530189774888) (lf 15369347241) (lf 15369347241)) (node (lf 70922862534689) (lf 9297996781644673400884) (lf 70922862534689) (lf 70922862534689)) (node (lf 1876069) (lf 130849870561360) (lf 1876069) (lf 1876069)) (node (lf 141304224751857) (lf 8117450194722365145136) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1215997190170861574) (lf 3408183) (lf 999920069864292422) (lf 1215997190170861574)) (node (lf 1369129474381414440) (lf 1117010368419266646) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 7449731087) (lf 98417028366350) (lf 7449731087) (lf 7449731087)) (node (lf 13503516619794991923246) (lf 990866690986868744) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1253513) (lf 3309929) (lf 1253513) (lf 1253513)) (node (lf 9076653869361316282518) (lf 864790094165835828) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101141145) (lf 1112510064977739808) (lf 15101141145) (lf 15101141145)) (node (lf 991351) (lf 1062970465587003406) (lf 991351) (lf 991351))) (node (node (lf 122608365592731) (lf 878297595049787416) (lf 122608365592731) (lf 122608365592731)) (node (lf 139101174472891) (lf 8265006121918684200988) (lf 139101174472891) (lf 139101174472891)) (node (lf 105785658228184424664121374) (lf 107756837699635) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139104127525053) (lf 8707655924293503942688) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15503515783) (lf 1135014320024813612) (lf 15503515783) (lf 15503515783)) (node (lf 106115288670369) (lf 1135039060378615872) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913024071) (lf 1071978764487606323) (lf 6913024071) (lf 6913024071)) (node (lf 3162371) (lf 8191345257408394657840) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3211535) (lf 1062952873400778812) (lf 1204359)) (node (lf 15704899756) (lf 1144021519816441908) (lf 15704899756) (lf 15704899756)) (node (lf 1459221259480481796) (lf 9372063005305799114848) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255283307) (lf 693629114103578632) (lf 8255283307) (lf 8255283307))) (node (node (lf 12147957907) (lf 3195205) (lf 8707863122861712195676) (lf 12147957907)) (node (lf 8855301943827497320592) (lf 138554572243011) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1531287650685304900) (lf 122057803939854) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 140753663541484) (lf 792721498568917006) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 981886983818403986) (lf 3408249) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711622825) (lf 16107765904) (lf 16711622825) (lf 16711622825)) (node (lf 14967070931) (lf 990888683031461936) (lf 14967070931) (lf 14967070931)) (node (lf 8389615675) (lf 792718202181648410) (lf 8389615675) (lf 8389615675))) (node (node (lf 10625756967207516209176) (lf 954870333855924252) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298023808193998979228) (lf 9298275991627431346204) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332690051105) (lf 12013142086) (lf 53332690051105) (lf 53332690051105)) (node (lf 140204578824415) (lf 999887084515278880) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 10134560903) (lf 3408159) (lf 9445795918614033694780) (lf 10134560903)) (node (lf 12685025453) (lf 1035935129564659776) (lf 12685025453) (lf 12685025453)) (node (lf 876623) (lf 806229004821676040) (lf 876623) (lf 876623)) (node (lf 68726792478765) (lf 6936768480020026228744) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5838659591) (lf 3178833) (lf 5838659591) (lf 5838659591)) (node (lf 1387172460931489842) (lf 1026906486611935260) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 16443482325) (lf 882803943590625306) (lf 16443482325) (lf 16443482325)) (node (lf 2023651) (lf 1071953475719790606) (lf 2023651) (lf 2023651))) (node (node (lf 121506840682651) (lf 3506559) (lf 121506840682651) (lf 121506840682651)) (node (lf 9224227824150620029082) (lf 1135043455203901560) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492372788973043740) (lf 882808893070671932) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68727732019293) (lf 8191237158922709663770) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 106113677861009) (lf 1026927928028200990) (lf 106113677861009) (lf 106113677861009)) (node (lf 12819325103) (lf 9297969755648862617644) (lf 12819325103) (lf 12819325103)) (node (lf 141302345490593) (lf 120954265763920) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926889394241) (lf 8781713116566119088160) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 110512261177481) (lf 3522863) (lf 9445723865418042146884) (lf 110512261177481)) (node (lf 131404458762415) (lf 963886881576763476) (lf 131404458762415) (lf 131404458762415)) (node (lf 15906611405) (lf 1112511162878771208) (lf 15906611405) (lf 15906611405)) (node (lf 139104127590573) (lf 882780298453483528) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1261038683667218440) (lf 3342685) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1564857) (lf 1116985076229275688) (lf 1564857) (lf 1564857)) (node (lf 16711950551) (lf 792721503333777440) (lf 16711950551) (lf 16711950551)) (node (lf 7852564533) (lf 1153029265336860686) (lf 7852564533) (lf 7852564533))) (node (node (lf 17044242358287) (lf 117660831580246) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570810925) (lf 900812294920142876) (lf 68723570810925) (lf 68723570810925)) (node (lf 1826911) (lf 999902479355985980) (lf 1826911) (lf 1826911)) (node (lf 139105067180253) (lf 8781641055673546145818) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15302230184) (lf 1116999921246863400) (lf 15302230184) (lf 15302230184)) (node (lf 96718788228421268288241696) (lf 1135039059573309492) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564549) (lf 140746079264848) (lf 7852564549) (lf 7852564549)) (node (lf 141304224686273) (lf 9445615768031868780592) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 9961593105864873598982) (lf 3522871) (lf 1062971565098647622) (lf 9961593105864873598982)) (node (lf 132503030849705) (lf 1035951072684589152) (lf 132503030849705) (lf 132503030849705)) (node (lf 184724396580942) (lf 103358119960590) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735783) (lf 1152996279988125704) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12416393353) (lf 3244397) (lf 12416393353) (lf 12416393353)) (node (lf 3825639449) (lf 1135006071808557108) (lf 3825639449) (lf 3825639449)) (node (lf 1008923978503880856) (lf 1071944679626792992) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2040055) (lf 1071986461069115406) (lf 2040055) (lf 2040055))) (node (node (lf 999903581619609754) (lf 963877532842246168) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 103916399599773) (lf 131954818383900) (lf 103916399599773) (lf 103916399599773)) (node (lf 123710025162911) (lf 135802840023108) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445872513899808129212) (lf 846764695573987360) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3825606697) (lf 1008913530592428078) (lf 3825606697) (lf 3825606697)) (node (lf 9445602264933595545776) (lf 131956429357152) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135255904018658) (lf 1153052355081388083) (lf 135255904018658) (lf 135255904018658)) (node (lf 3318163) (lf 8707863098672456384560) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 73733) (lf 3326223) (lf 999902477678149692) (lf 73733)) (node (lf 1417261) (lf 1008913531397734458) (lf 1417261) (lf 1417261)) (node (lf 954875284611965122) (lf 1135039062794535012) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16040960235) (lf 8707556831907562078216) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295474329) (lf 3342661) (lf 8781713150650979549278) (lf 14295474329)) (node (lf 434227) (lf 1144050657881211000) (lf 434227) (lf 434227)) (node (lf 1745107) (lf 130849266098190) (lf 1745107) (lf 1745107)) (node (lf 140753663525040) (lf 87966299193358) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 33537319477275) (lf 3539321) (lf 33537319477275) (lf 33537319477275)) (node (lf 11585104751533025091634) (lf 1008923973939626070) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16846119067) (lf 1062946276330856496) (lf 16846119067) (lf 16846119067)) (node (lf 17114833147) (lf 9445525683944693301274) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357598865) (lf 1035935127148740636) (lf 88521357598865) (lf 88521357598865)) (node (lf 4362592287) (lf 1080969474288910366) (lf 4362592287) (lf 4362592287)) (node (lf 70925010313297) (lf 120958292295750) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445881521099733975230) (lf 990879885126402080) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9740061028098481635332) (lf 3211553) (lf 999906875724578884) (lf 9740061028098481635332)) (node (lf 1433647) (lf 1135014321366990912) (lf 1433647) (lf 1433647)) (node (lf 1679555) (lf 806241099449761800) (lf 1679555) (lf 1679555)) (node (lf 1639378441399517228) (lf 8117360100739585015816) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 14429659287) (lf 3342673) (lf 14429659287) (lf 14429659287)) (node (lf 1548469) (lf 774706006990356510) (lf 1548469) (lf 1548469)) (node (lf 52232641372183) (lf 84667764465690) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 103359462211598) (lf 1859795) (lf 1859795))) (node (node (lf 12684894365) (lf 85771571191836) (lf 12684894365) (lf 12684894365)) (node (lf 35738222026781) (lf 7084252369413516525592) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218709) (lf 103366106071100) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889361469) (lf 84667764621338) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 7084274890716363292816) (lf 1116999920575774750) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 17114325167) (lf 9298023798844391161900) (lf 17114325167) (lf 17114325167)) (node (lf 17248821409) (lf 122053777408080) (lf 17248821409) (lf 17248821409)) (node (lf 141304359002361) (lf 846773492338098224) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 900812294115631238) (lf 3326257) (lf 8781713136357328388164) (lf 900812294115631238)) (node (lf 1450033) (lf 131955624009812) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 1071955126732570632) (lf 6376005711) (lf 6376005711)) (node (lf 8855504637150434525356) (lf 8781532959386884407304) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268893321) (lf 3342687) (lf 10268893321) (lf 10268893321)) (node (lf 1466535) (lf 810742500590780460) (lf 1466535) (lf 1466535)) (node (lf 16711868569) (lf 882803943993278496) (lf 16711868569) (lf 16711868569)) (node (lf 16712114389) (lf 129749620408334) (lf 16712114389) (lf 16712114389))) (node (node (lf 86440483642843358226989070) (lf 16107307075) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 95509714830349899919687724) (lf 1080958479038251036) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 53332690001951) (lf 1062952874139287612) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224719069) (lf 8781713113267584204826) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1368103) (lf 878304193461829676) (lf 1368103) (lf 1368103)) (node (lf 106115691421873) (lf 1008916280579457088) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789637) (lf 1062970465587003443) (lf 15369789637) (lf 15369789637)) (node (lf 141303956119745) (lf 1062946276331012144) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 11812470929) (lf 3473723) (lf 1153051255569743942) (lf 11812470929)) (node (lf 106114751766697) (lf 1135030264486920288) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167571) (lf 135802839924750) (lf 5839167571) (lf 5839167571)) (node (lf 132507191861423) (lf 8781650052977196253192) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 50029859676187) (lf 3211631) (lf 50029859676187) (lf 50029859676187)) (node (lf 8120705081) (lf 131953878761530) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867118911640) (lf 846775148047990832) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2039929) (lf 6936696432321592819738) (lf 2039929) (lf 2039929))) (node (node (lf 18144022470681) (lf 131954482806808) (lf 18144022470681) (lf 18144022470681)) (node (lf 139101174472885) (lf 8265105201110486532124) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202699579599) (lf 999906881429028932) (lf 140202699579599) (lf 140202699579599)) (node (lf 70927023824991) (lf 8707709967489032486944) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 11879653543) (lf 1144021519413788718) (lf 11879653543) (lf 11879653543)) (node (lf 9445602263833815416992) (lf 131956832010342) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1108016365720846502) (lf 846751500762988552) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3383707) (lf 9445795912016963928112) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1006706695) (lf 3490073) (lf 8191345264005464424508) (lf 1006706695)) (node (lf 7315365933) (lf 1116999922454822970) (lf 7315365933) (lf 7315365933)) (node (lf 12027736550504854511682) (lf 1144052859924365436) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943843) (lf 6936696422425988169736) (lf 16040943843) (lf 16040943843))) (node (node (lf 116558702772370) (lf 3293511) (lf 116558702772370) (lf 116558702772370)) (node (lf 1482931) (lf 756690508969213980) (lf 1482931) (lf 1482931)) (node (lf 14832804037) (lf 140749501890574) (lf 14832804037) (lf 14832804037)) (node (lf 1007699) (lf 1071944679626637326) (lf 1007699) (lf 1007699))) (node (node (lf 51131384569883) (lf 3391869) (lf 51131384569883) (lf 51131384569883)) (node (lf 105016045559963) (lf 1117015862554853472) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718605853) (lf 1071953475719815216) (lf 68725718605853) (lf 68725718605853)) (node (lf 17114816747) (lf 8117414153830718210074) (lf 17114816747) (lf 17114816747))) (node (node (lf 123705863954577) (lf 1144021518205829148) (lf 123705863954577) (lf 123705863954577)) (node (lf 8523341883) (lf 1008916278968844328) (lf 8523341883) (lf 8523341883)) (node (lf 12987084341976450695200) (lf 135804584968262) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70927023841401) (lf 1153009474127659040) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1188972293469052932) (lf 3457321) (lf 990899676335702084) (lf 1188972293469052932)) (node (lf 61026184060943) (lf 123158725681248) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794255) (lf 74771488727048) (lf 1794255) (lf 1794255)) (node (lf 139104127639781) (lf 7231970428395444469768) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14429708439) (lf 3359063) (lf 14429708439) (lf 14429708439)) (node (lf 516153) (lf 109961767157790) (lf 516153) (lf 516153)) (node (lf 14967038163) (lf 990890334647713818) (lf 14967038163) (lf 14967038163)) (node (lf 8389599349) (lf 1071960072789655566) (lf 8389599349) (lf 8389599349))) (node (node (lf 990895282853224602) (lf 107213659177000) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570860077) (lf 8265006119719660945432) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053717661) (lf 103366106153020) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672658419772) (lf 1153006175592693786) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8265006124671624741008) (lf 878307491728326696) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738222010417) (lf 9150422825756193669166) (lf 35738222010417) (lf 35738222010417)) (node (lf 7181459491) (lf 129750358917200) (lf 7181459491) (lf 7181459491)) (node (lf 141304358969585) (lf 8781496952580097933360) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 17985404932) (lf 3473717) (lf 122052099571782) (lf 17985404932)) (node (lf 35737416605737) (lf 1008923977362178134) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449731143) (lf 84665818103822) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 999873890375745544) (lf 1957999) (lf 1957999))) (node (node (lf 10805780617) (lf 3490145) (lf 10805780617) (lf 10805780617)) (node (lf 2023615) (lf 131952939237420) (lf 2023615) (lf 2023615)) (node (lf 16711852233) (lf 87968916750368) (lf 16711852233) (lf 16711852233)) (node (lf 16980549813) (lf 122052099571726) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014166282395) (lf 139651064135806) (lf 105014166282395) (lf 105014166282395)) (node (lf 95509714830349899516968988) (lf 1080962877084827676) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 69825364451359) (lf 1153024867290284083) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224522429) (lf 792721500045443104) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11745435815) (lf 1026927928967725100) (lf 11745435815) (lf 11745435815)) (node (lf 141300197744801) (lf 9150593972437638709312) (lf 141300197744801) (lf 141300197744801)) (node (lf 16443547845) (lf 1071977669606621276) (lf 16443547845) (lf 16443547845)) (node (lf 9482770506747171569856) (lf 999895880608383024) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1812127763) (lf 3309885) (lf 1071977664975962192) (lf 1812127763)) (node (lf 132503030833297) (lf 1117018065000661092) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 16576462862) (lf 14295916691) (lf 14295916691)) (node (lf 8855513644349823500462) (lf 720660604922314766) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10404369013426366930962) (lf 3482023) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953526453) (lf 131954281414720) (lf 12953526453) (lf 12953526453)) (node (lf 8255152219) (lf 96761721282608) (lf 8255152219) (lf 8255152219)) (node (lf 17249018101) (lf 8117288053041151606810) (lf 17249018101) (lf 17249018101))) (node (node (lf 53328528793625) (lf 878288799225069596) (lf 53328528793625) (lf 53328528793625)) (node (lf 103915996946589) (lf 9150593952646429409308) (lf 103915996946589) (lf 103915996946589)) (node (lf 8265145767599913156766) (lf 1062957272185798724) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 115457138711704186634747998) (lf 882793493264105504) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 11879653513) (lf 954870335466537012) (lf 11879653513) (lf 11879653513)) (node (lf 680003) (lf 139654084493438) (lf 680003) (lf 680003)) (node (lf 8120999977) (lf 990866690986328072) (lf 8120999977) (lf 8120999977)) (node (lf 3326217) (lf 8117450201319434911804) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p42720 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43ee22590faa437101c35d521991da18da90bc30907d948562c6852ca4270c1c1f75211885a23ac478891911aa208c40480fb00060192907c2b5014148268f6900923da48240908f8aa41b086c830520b8a260442904c21923da480e217806310122354478863720c121f647c887ca3eb220440551ed885e116c8fa91ed1dae3ad431b88f111aa202422d84571daa480c74a8161240a3a1a903c485013e031401c52058236018a901c8f111aa20248f352018946029241cc8f91071232e48d88caa3ff128c2a251ed88b647d48f651fd8c4611228fdc5ab0b0547e62838582a3ef141c3c585a70b0547d676b821b1d6947ce311820ea3e3165c23a51ed885e47b431b88f111aa202422d8eb500c646e408d81131da63a1c8f7c0850ee547b622d8ed6a3d70c548f4c6230429479e0908062a3cb02148f1c5130215478600b8060a38f10bc8e351df8dea1bc42c351dd887210d48edc6f50de215f28ecc0ef040201628ebc4a709dd471609d81c0a357005c01d51a98646043287bd0f708aa116c7618edb0896165c76950f7a356115422d842f238a46a422590f723aa3b5c8dc8ed2a3ab11548e8c45b1d6943de22a845908b610bc8e8859923aa10ec21c8ed91d2a3b5c87b91d700c5475676c8ed7087647548ebc217043a472475251d5887210d42c4878b0afa202446a88f1086e18dc31a87290a42171c74a83e50fbe1f8426984c90d162c1c8d18074a3a7027c1ba80a0a3a3112c22a845b1da5209e47c8826a39f128c09e8546a39b1e2c2c1474d8e9a1d6435d51cb8452073a8e4c24b041d45c647588f112322354411880922e1471e8d88060a38b11548e1c45708b63b528e0c4a7013d46e639d91b8a37f038c25391bd810a027a8ddc0e3094e04dc04f51b9843e049c8dbc637236b42ac03151b387be0fa417351b1a15618da8d7c2a30029439e00b81f121cd46b63f286750fbd46ae22691a988aa116c76151a791aa21528b3c01b22cd45ae225916aa1af113c86b51a58b3211d22c2c8d511e116062c2843f0b0119ce22084470afd19b6339866d0891446637883b322311e5e3788796a347109c20d51a1861e08128cfc80d12321fe28cec11d1ec5466e2d48548a33322b42195197911e22c28cac01b232701848c8c46f231f202c44088b6a31b047408d8fb8a3170eb41f747fd92161ff28a1c4850a85249e8a18926a313203c8c3c91b11d9447688e82aaa30b13d427787bf0dae1c128c1c3ad0f8a0fd2788c1231e210c6614c80f50631460614c8318a2ff0b4c1678168a2fb24a449347058dde0c3c382517b8a0a054c07d517985ba0fd28bbc1ad07e545d60d483f2a2e74594030517180be45be00180faa2db203c447c91b111d45ae24f8416a2d342bc400516780be10348b2c80b1102225a8b1c89d121620428b0c8d1123222ba444c8891116249242ec91310b921c649488709c0f0474703515f83c217ca8aec8850795216e071809e8fe31fc442d82aaa247448c155515b8dde1c128acc0ed00a944463779110a2af03b40dd515589261aea8a9c0e301394546377830f2221453e1db867ea29b0c1c1d6828307dd22fe04c854490c7450c45f47f58fea218a155c2970555452e37887170f2545264879147924222ea8a2d137019d447e379911ea28724a4486483f91fe20fa8a0c2ff07dd44fe324876ea27b221c488c913122144ee36d876ca273034489bc7f3122944d638b876aa26719140e85131a236243a0b7c4a3014505ae0b582dd02dd44be13f8696a25b200c48d8836a2571fd444451298b821782889d11301a12076489881ca24f1bbc36a911f05a21c12892c6ef0db20c143825123a2420332480c92110351fde3fb89010d41448688d881aa23f17042f9511d910a446e490885aa2331c8c3cb511785da0a5c0f690bb055921963fb88650595445606690b9859642e440c5113903a244c44351118da61c12887c6b505cd207e38b86ba8fe71fcc40f510d85421bc439186baa217039c02c51098736441e387831785320c5a882c929117d440e38b8794a203187410750ff8b66038c09c81c08ee71434085476f8ee61a943b750fd872a0f4c1fbc2cb2172220a1f9c3f7059e0fca60dcbe518361e8c60e50fb827243e62568544a1ef044c08e8e8721eb0584879c0850215239e37085e0861b0c3410247ef8fde239a878c8ef21df242c44850ed860e0814875c2db07dd12f637684bc909723fc42550e983c217d2873c06121cb0984429c8031236214a871c24b0cfd43861fd85cd0032103a3f6c061100a1fb4448840ea1bf173431a50dd85fe0fc286dc80721b323e446650d78c3a112286ac0df0139434e28786baa1a30c7c0af8108a19f0af43b650cd8052432e11f806aa193144c22450c78e7618e2862c0230075430e18483f4a18312e435088c1217f248448150bd9232226285dc2cb10b242e64948864a16f00a403550a387721c5c85150b5900242ce48c880ca163036c17350af9232208a856c8251236203a855c8f111aa2022854c5210d921d0246fc8e111bd429e1c98299066a0c5a852c4770971428e37885710f761e5a850c6f303c20b9a84fc3b30e460cba60cc39703020f4a33cc6f10cf217de0f285f6975330642fd8ba8a13b130c05b84f685530bac14b83430551300e37586ed18052efe1c98395177d426e17583330799) (q (ReplayFast.packedGroup 6 0x22648e484230bd2406a951c71d04254a863fd880f007201a48fdc0c5028206e2148d019052247ea949c02f25454a46030806b042e08dc0ff929305190a462258403022616cc24f854d0a8a142c3b586db0839093e1ed824f05214a061fe8421007212cc06285b3093e13ba8fdd1fb1d423adc9428df725024a22946c1ff039d4a260389288a5033adc9428df725023acc00d807107fa1734076840f112222344858919100a2264032821703fe014c8e4801d1d7e17a42115281a50a109c6fb51fba50247ec94692911f6d4a3694091fb25424a32951c03105cd4a5694a809ea54300a423888af123220340348141085201c42d980ed027206e2946d28123f64a3294fc60b0cd14a3e00d83fd0b9a103c448888d12162464402889900ca4a3c211528d9ffa0ff4946529d8b8e18ea8fdd1fb25334a6494dc4271c854a6601483fd002e017c40588011006220448c891b114220343fd8421084642dc03491ab074202b469e8d410bd24a628fdc471115e246440690b7046e47ea94cc1dd03e62126165886912262124122529788d2141c2d4857ea3f711c4458891b1006112c2018063042e04e4256820f083a111c31385df23f54a560078052a52747243475281a5023edc8b59291a50e3eca940d16b25014a2e20790f1a1e218d2940d28b00e24a447fe8e430b664a02948d285250e38fa947c2170bd2472480d528b87fa4a2c7fe928d8036017c4058881112e173420752818036017c401891b0ff6202c44088a100520ff48b3842100721214940528ba50a4a1c71f928981da07fc02d528780364a0a942c01725051ffe44087fea50749fc238528189660314277527f916249f6934805ea4f708dc107516b880645aa8e4c623239149e639d852ca4ef008c8d550bf85961a8485f8866a4eb0bfc939c309013949c628486baa3db47b422e845f210949be090811b1df921be165888b10dd480e3f092030fc5209648d8824a4db49b408f81251df949b67cb81171e813dce31282149e3f3dcc08a81231e3d3dce7b9811d1ded49ae3fd92699236200a933c80312361fec92f5265880a1122931c48509ed10662018418a4c33ffc3999006a4bf005c920509f842a23e6150909e919b28ac51c87a51469224e46688f91125497608d81271e95496e3908796a4b31cec31b4853802e07c4030885304cd495e4298262a3ff0eac8ff8170865f0a841d8832ea4ab0484093811b1dfd494e39d8b028c431ac431085f30d0949465828afd0f4a2c0290cc59b0a594846150832ea3ff0b4c1f651e592361ca490c51b78782098a8b8c6270d75208e8b8846108aa208c75b48f1823a479478e482391e245c4230845d08aa3b7c77091b702c23a2408d882290ab16a428391fe90471154230845d1dbe117c77181611d12050410d842f242218dc21680631012200446a891910aa208c07e83150672098c927c23723d146de8b8846108aa46dc089811b024e3a248f78edca36f45c423084551dc2117c771845d236e3b7a926c0df037146de10d842f236e46e476e51b788a610bc8fb91b71dc9215e4408856a49706f40dc830907dd492615a81cca48f049c83e51b78e6a46da922c12f23dd49060f890c491e345c422a846111e23ada481c9030d4148de04280a291e323c48b8846108aa10bc76e91b91dc120ce470883291e345c4230845d08aa3b7c2d288f0a3f71dac2a548f1a2e2118422a8ee1085e086c8fd863711e22354404917108c211548f38e96a3f745c491b87290436117422a842f24823e6409091e71012235447886350b8e47ec8209243880612b420e52418a0e48ba91bc21b08c211542258e97246e3b1291fc01b0b9a1fb291ec52b23a3232c45848ed91da246c458441b8806106a8b8d17123a2402201fc4850a9500f601f8001007948ee2908b1ca47303140df5237824247ea24cc4ab0932187a461c913118548d62038625089148ce31386250d7547ee031880911aa23c421790dea38f1e2c8fd519b8a0e466a41dc8811075187e310861f0d7545c68e391712466418439d905ca467471c8b8845b1dae1cec769522b878206328b8c219238e48ac8b89235246e418439a90650b6a1ca49199033027212b42a652378e52115c837873520e616d409c84a30a9948d639485070b5204e42a451718432112c8b89237246a418291bc219085e115c8379237206d45c6225922b043210bc8b89061206648de00d920ca46b40cc919c01b085e48369068060a2e3116c76b845908b6112c21c8219238e114c217842d0e6a3b6476d8ec3239a05040b08e87023645c486f522ba456470e8e1905f08ca3b42918c1f11cb548b617f83eca45748ac8e387290a0e48b4830873524624192916c45b1dae116c91685072456471c394842b0e6a3b6c2d38543090a127c8b38ec2a463169c917c4a30a8548ae10c842f089648ac22d90611f1640cc90691e6a45748b49158ed6a45b048474a522b889608642178ec300c6483640488d511e2437a8f6c90120c6118c82f490188b2115c83848bb920222ea8e3d1ed201247b490691c6a45304e42a2522780261122912c0c5013d4826289810ca39b16bc8e651c7a41247b48e352238f22160a910c5070a92151436e876b243f1c7410a521d8f161a02901c6d30ee1471e217906124063b448e391b90236119400d905d1e6e417c819850d0b52) (ReplayFast.packedGroup 6 0x140407f92d7801621a2339d0192036182c1489015022606b40d381ab0ce64b1c9698065000200140958f1d0a0221b4804889b25ab17a421152d38c16085c0ff80530512007411b90090bd2108c33392d19132227a339d0192036182c1489015101216143398637259f1ccc966c5b7203919ce40090092032085c0d581ad0226406c3058291202a0ff443484fb202e16bc339868f03fe0a4a910d01b24424022964d0f31e39493643d8316a44340643058291202a4b2491092cd23c2493472152cd87fa085c92692c7023a23c478e9017010a13ec436810b101e111c965d27b216d4b2669f8d4302264884963807101be07fc0df805325230f6c94852c79c864b1600b805ea44300a41fe860b1012200444c90bd10d213ec80b85e90cca10943ba84b30b01246606f805285233adc48c8291085e04e480c8465202e16a428390fb1ffa006c03088090b0a18dc394919b08964882940c07125014b0e05980eb076a091c17352c1803e01a295fc071036e4af69488052a57708748f052b9842e4722070c0d501c20b9a926c07124994ade00f806a85230a4475b523f91121d02148c919027234fc6a18291247e47840308e4300363ff406f84ad089612ac052809f083a003c0e485d700a649c40cf90faa47f0a44911c141100242cc03480292011488631a91ed8b9a3ff2148c5b3052147968de8f1c8523246469f8d430522203c934806100363ff4490c4ad089643ec47ec4ab083a23de284850b0bae1aea148d01912320a4447b901723da406c47e850d1e3a054c034806d000208dc030880123d242bc49048fd923247949108919052204e440491a711fa2004857901912320a4447b901723da406c09c823723d2488c490c3151242141403480070201488648c829104ae04e47218075037a0eec42951ed8c1608fc8fb80610002001400d806b1ffa203c87d84f910d923de48c85a90a0e23dc407926923cb018400d90fb1ff923de09c8919052216a4283923f11ee01ac00080611012469c47ec2630776455a47bc5a90a0e406409c8919052223dc80d84690afe222c11b86232442112c7fe801b00c2200485e91ec91ef141c2d4860b047e47942c18775125223dc47e9269102e4a2e0309285800201aa8f2c435214a466c8f2880ea47f095c721807523c206f440488010776469c8598263214a08fc2c1901b075a1e2c9255223a3de3c728fbc8012166202444c860b047e24a4035806d0abe002443451eda01212cc8e6c02908414296234901b2012427611f90b6a137054c8bd8933800e01a2494c60b047e19a2490c14101e2054c47c90170b52141c2348582923f07ec10182e69237007c40090b300d5246680c8217043a3edc14891c92036119c75b46218d5a18823f6c01b0fd9244e37a909c92171154942490988aa11c2483c3fb247d241623491cc920711a4911440d87f61032208c3fb0821102e1fd840a881f0fec207431b85320c6a25cc6ed0971240637690a48dfb1b9c37e44bb8dda12ea3c1c6e90f051e1637487848eff1ba43bf47818dd21e02212c3fd0849107e1fe841e88470ff421148ff8bf22fea157c297055d0a9e14b82a6855b0a5c156442187fa108247ac393213523868f688a588aa2402445c46923ed21ee445887a909f222c427482191162082440c913114920f6489883c9053220441448179102205a436c91b10d9003648d800c918b238446248bd91c222f2415c8e11055070e47f81c291d3248448148d59242247a439c92110e5210e4908842905b24a441648d191aa24ca43fc8d510fd1fae48587ea913b242c44e4869923221a23f3c9190fcd22ae48c88f49153246446846a192121a82453c9070d41229648286a08c2b23a430a4433915210ca451c8a7086521b6452843290d722ac2194869914610ca165c86d0595219e43582ca907b21a416547e990ce0b2a0e1c83d038500363f4800c8fd71fac00647e78fce00328d1c3fb0b9a006494550b788c242da8afc40323454536379915ea2071bc488150e98f8a4532601c6f321d11e4e37887928f371bc43cd47958de21e52241c4050905105e20184168f331bc43cc45f38de617ca2fbc6f30bed17be37985ee85531b3c15445f18de617c22fac6f30be9171620385c4883b100c20e44c38dea130a255c403095522b63e39150901b08ac880480b8dce300a339ce4300460ff400b805f101620044408919115a22844068433216e01a427d82370282405c10785ad0ce612cc21052b5890a1512148c29120114ace111820ea5630b9c07092af856a0272956c88f0ff54aae11181ce8957112c25585df08394aa62d990f8a4e3142c93852a783d64a962e381cea533037c947c1ff00a543e622590f8a48705048f7429185223ada47dc435087e151244cc8d511f5200e225924285230a442da8fb707d6406440180711132044c940c0ed038122664488ffd00524a3c80c48918896100c24f8427082d200e7db80291c86224440185b5093e112c20181131a8634fc2a2854d0a1614243ab86bb0bae1072401ce4300523edc401889191323ff2401ce43002e017c401891b0ff6202c44088a100524a64940429185223ff47db889125494a5606f9294a5230f9c949489180e23ff400d901900520ff42e6840f1122242c402881125214a9680c80291f6e390c44cc3fd21c248fc44682171232))) (q (ReplayFast.packedGroup 6 0x6c976811300ca2004859807f26674bf485b52f580fe4bcc97a5331923e014a997c44f265b1d6c329532b8bba1062127c231049d4ca6407926900c54bd603f822b25e94c9e2db87e4a64b0eec0df532390020192990c5dd08394bd697a8ffd20124bb40898e43002e019440290ef0ffa200485e840f1d6e390c0118461263f49dc2fd84228f371f943f187170f354c76233931ba5fa4ada98cc3b30e461e6a98bc45f25a94c56474881aa62717042f85311886a110432b52f5a5ea01fa987c20f046e0982986c4a708394c2e3448656a3ef119c8fb52eda5da3ada933d26700bd4bd622692f4a613125425286baa5db4bb47fe807f0036044c983d30700bd4af628080fe849f1a2403881ff051a093c149824d01d64af2983c8012166203411b9305a16e4022858c4fb0a5503ae07590b0a607225c980d1f500bd4bfe85e888ca5ef42f421152ed80fe4bb430b844d042e177497592f70cb6195c34392a30ed94bae10b861d25d54bf611b880ca5f70ebc90852f99c86246c96352f7889a176432d86dd08394bb69769008a5eb177420e809b03a54bb680d846700fe17a408992eca5e7113495fc4a7257d4bc693e889aa5df1b743b652ed805211342ee84190846226c9348427258d4bae22685dd0cb614fc20e52e98f1615f2973c725065d4b9617380bd817202f400a52e3a16601a2970c827102601a296fc1eb04c14b7693d806aa5b7003c02a52d78e664072967c3bb0375432623490c8a57f109c20b52ad8e6618da925d2ad081d48e6076805aa4474a4c02951f7803e432a8f6c07107d606da7dbc3eb00e206fa4d9c12b21e523c612482e680ff01fc75b485b86524ac2339c6850b020a462f184b3084901fe03f8461201101fe1489015203234fc6a18673010201fc91191e11c860184031801b022604747fe8f1d0806057c0ae8085256218ae01880148c1f08dc959460d8a0203f2294c08500290fde26c81c080ff406433980810522405469f8d4300fe478472180df00c2018c00d8113023a3ff478e8403010a43cc084809f013a10e4392851509620ad435d85d7002a10649498043074e06da040c21d25723eda03fc291202a406440288070ffa43644d98fb7043a01fc089811d11e23c7480b808521e613ec0848443065202041fb85890a52180e242885a87ef34fc6a183f7257e18ac7db43f789f64074925858d00ea14a406f8485013d020680c8291202a1ccc80e85b70522405480c8733203a01fc089811d1e3a021408489b3065243cc22188050ffa34fc6a192da80ff40644d98fb7043a201c86c88090b0a0a4480a807f0b12020431b823b886214b2040c07f20320a44967901480ff26cc7db9019043a201c86c88050ffa200485790b31012469c2c28673052240540ba8d3d1a8201fc31d863708621834307852d0a5e1214366823b0f3a0fdc11b91e9062a180c06f80811e3a236e09591bc81031e740ba8d3d1a8203fc07e8153010223a446d85a08c57390c03a8017247108ee80c88090b0a26cc7db821d0c7612142e388012166469c33980e30476457c8f6423b9f6e390c03a801f037e01ac1dd823704ce47a40f583a72282074203fc9b31f6e406410e88050ffa200485790b310121fbc8d391f50ce60a4480a81751a7e34f46a08d430e521ccc3978739203a0fdc8fb8237047208ec31191e925ae1834315807f02560214879832908864b6e30192bf81be06ec1f490a5a5260052301ce43002e4afa03fc3151a7a350478e88f901fe03f4040807f02a61a844379017214a241434285110bc648441d381ef0fbe1bdc30152d7a5b646622efc5d70bbe1aea961c51312090fde036806b04c2098c0138025072e0bcc1fb83cea57f40647db821d1c8601d491cc01f10a607c41dd9239006d26ce3398291202a406495c89b30c12092c9594a318f161f8206dc0db123d26ce12b88090b0a47d40ba8d3d1a8218d431b86c70e661cbc80e83eb0d1647dc8cc840107fe26cc51886a1072e44ac1e851f789f213ec48290168ce70a4480a90192036182c3398141258647dc7db821d047e0184031806d000a203c8c3886d0a3e18da8fbd2c30282182c69f8d4323ee044c08e8f1d02c2057c0ae8085202e13ec95f91e11c8601c406f891f00a600c495852bf822634fc6a182172562091c1078445002a00749718068a3ef4b0c30592c7257e23ac8fb863525a7171c966c1ff25554afe0a09221257e3c72961c1410c16200495f8f1d023a488295fc16125b94886857850125ae03ea8fbc0710c1634fc6a1821703fe073c2e386330e6640741f592d325860a22339d0192036182c14890151a7a35043398fb7043a08fc8fb806100c60004002811300d623c4407901709f621b28fbc23f043a182c404880123ee16148d38899216618dc13082631252199c035806d0e661cbc0ed839705e61e0c012883d125919ce80c901b0c160a4480a8d3f1a86488433992cd25c204744788f1d202e13ec96f91e1257e390a96fd0f3088e085c96f8e43041e007c11b806b25c7203c96d886ca5c334fc6a192c7257f01c495f52df80e234fc6a192bf83fe037c0db83db257d4b3630588091002161496686370e6640742d792dda02e13ec43492db87fa4022966c8091132182c96d82370cd216b480b877925994b6e10b8801041e0834223831521e63c7408e92d9a15e) (q (ReplayFast.packedGroup 6 0x4a6a963c46310d1483e9ac8064a16327042ff8a46a037126c30c50198a0e405e2d28544a02b106c02c81c9014940262c790b09ffb04cc7b8c085021d3ade3fd9269258901fe03f8eb69e3b201487790e09c8709d4959487b90f61a826a0c147114f141407d453b81d2483a27ec5df0839031e45e88a6810311dc25c848d228e230203fc081018e01fc00d92f31ff901fe29d9015010201fc7b88123260d031e804853b202a390c03f8f7102464b1c40090b3217a20143fe880721b2005c69e8d41003e00ec01c801f08c201a40a480c709f9350e11881ce89fb479423090b7084201a40ec814b02fe21bc46384b9120213f42954d3f86520b9a040c08120112c1e24e85de909314040a192e101f5020680c884900fe14ec69f8d430102005c00d8e431ffa039c95f84a708364e4c21d800f013e028409f82b503964a4c194821281034064424802908c201fc7b8853b202a048c9c3805f1e3a20244008585216642f485b806923ca050480b8513160e02140888081274513ce1949292884b187c864408181ce08dc69f8d43257e129c21a843b083602842e384f3096610942f185e920360204342863b0f164b5a279c6e30afe13cc2c385ab0e0a0c141d993a5a5260162583c07f1ee214ec80a80290246017c40090b323ca1184034814b029242dc40287fd217a21241fe8d3d1a82390c03993a51ffa2c1c9d3c48522cd4e9602f88050ffa200485e807f1ee234f46a084a7160d4be607480d905cd2c1e210842300724be4583484980fe3dc429d9015024621249d1d3891ff94be648081dd018e21bc46348498052118403f8f711a7a35042138e4325f24b1c00b8801100a42cc85e87fd00d2108c01c925f0292052c0ee85e9018e21229d0c84b04894e7e0a08068a73b47940c5939b9072204a29dc53b20114e6607391bca72f04cc8de539380aa01640ff8076a537035c17351e588ca0534034453b8a7647947fe939325354e5604292c98946039c04f529b88c200a4964807f1ee2006c9c38f1d0a1a113c69f8d43081e10342e384850a9615143b0874f272a204444e8421084612cc2f1808509064a6a9cac07f1ee201a40a685a5202d4b2644690b325914e4e00d81132723017c9add35b10014e3625f8482a3cb14ec8f2932a8a77479480c853b22d63ff4014938ca70f00a42308143022a4d8603490b500bd14ee29d9018a67f113c3b084af0a954bae30b90c8a3cb4bac9b091e4a53718642e286baa3cb3ff400d90092536406403f8f7108524cfc400888d00be103408a848501ce479299fc02908c201fc7b890b3270e01a4009814102864cfa9b0d2eb20124a6c80c802908c2113c69f8d43095a200c96485d30bb22044938889d0a9610843a784b326be1aea975d0090052118494d901900fe3dc408992eb1ffa006c02f8801216642f40349361084205040a684b3202e4e1c2d2843d0afd4bae94d90192012100c9c3880102264bac0315387889e4e1a94dd29b20114e3e00e8014a71b006c2e68907081e0204446901b2166119c964538b803e00e29c4c01b0b9a4b569ac805ea53700a4230929b1ffa006c2e68907081e0204446901b217a4b5294dc53b00521184201844b270e20049648811113a108c2f4901b0102478494d52c980fe3dc49b080690282050c964453b8052118403f8f712712200485990bd26c242dc0348421084608dc0a0814d0966178c2f49017203611a404086230cfe15fc34289070a7619b42018ffca713044c014846100fe3dc403180810266406c78e85e90286108c8b18068a70f00a4230807f1ee242cc85e80690846050c0a685e91e3a405c80d93858c4643229a1c20f04264ce60ef9305875e0952976c61b216d01fe9a180ed00fd14ce123820e80ff3adc99c8ffd25da01fc97e8533260a40529c1c46502a601b2299ceb726723ff42999008a7030274372809ea6ff1c74197537d8b6a15229b6c45f0bd2107a982d36d101e4c129b6c01b24d2223c02f840d023a12148f25359a2ca103a30dc80f24d2018230cc61b0c321aea9a3c44f26d914ce2d9802908c201fc227801b25da34fc6a192fd26b24d1485b901b268e203c4088617087e110c934889d00c2108410b85330966196c278875b014a0c14888537b844e47221f3c3db07ce4a4c9475379884608dc2f1867ea6ef1774118928ca6eb47d48cc53738c36186498453718b8e103a469c86d11a54dbe201844d08914db632b865b0eb61a529b5d11f0cfd4da628b832d021d4d9623292b6a6873adc9a19364a6cf089c32b5365a012390c230801f00fe4cac7fe9333002e203c408888f0ffa227498fd31f081d4cae226932aa6c7138c0e053618a0e143480b8f1d267b119499e535f810e120a9aed2fd00d54d6e8599332a6b311842f492fd26af108c8b190b6a6ab08ac0e753538a1614349085351846e4d3e30e8227041d4d3610b8060a69707ac0e75345889e176c2ea9344a69311342e985d9082a49c42a5863f089114ce10b865b0a66435a932c7610e9e49c493286baa68f113c2a485450ec21d3c2428493081a1aec4468619217a17142f18422a68b49c42a485450e9e45529a0d34124bd4c2e30b823126154d0e99c8428a68349ac8f0533f8ee63c7299ec15300d14cee30e8656a67301fc99bc44d0bba4c3299ac22b0cad4bd62ee8802a5db402475b92f51ffa) (ReplayFast.packedGroup 6 0x11dc246551181ce01ca9a6d2692699543e138820eaa1b16ec85f4ab3822a51d2557c30907e12a7e5598aaf0bfe2a7a913d227021d44c689882acaa1709ec1f955098dbe1b6c0e8550788aa4a1aa82c4612399540e22d846eaa03054c96054ff8ece1d942f054fd827a0292a7dc6c30df953e629b86dd0ed153de2b883b90f3153d637382fd015220f2315c4430c552ede5768aff06662bda5d9c23127fd2ec600f9413007505be14f82a302dd2ebe724811b1c2d2eb609d838a97572eac5db8baf06662eca5d5cbab17620cf45d64bab86720d1c5d554f38aae0202a78c0ed00e902d647c8680816302d40588014a9df103c8cb846ea9db006401c54eb80360182a74c45b00d5539e128825305cd539609d94e38ebe151aa70c22b0bc1531ea63845708e1426e85790b308ca426aa6fd269116211c2a6ec5cd081d536e34393fea9b31bd437784f0a5ab006c96a54d7888e10fc37986f10d09019e00f8066a9ab0ed41d891e8a9a7128493854d18fea1a82a67c555120153368be88d8a997116c03654c991622422a63cec9298b116c23854c3a32e11c2a60c7f512492e1e2fe8b86a97f006c8b9840ca97b116c75254bb888e10fca5cc6f30de219eaa5bc01f007552d600f943ca967020c04e54b1888652be16c8033235d4fee8d393faa95b128c2a3517ba15a45eaa55cc93216e36829efc0a5013e0a7c9ef40c197422fcc2ff8bfa8177030405d8014a953182c22c8868a94f007c971d2e31001529610e8636a94705042bf54a1926603eaa4fc11d0a0203eaa4ed26928ed14ae86d852aa93713ec22b886ca5030fac9405499900a49a487788b1081a11bc24285890a8d525e22d92c08a9b00a421145478a8e10e42a65495822a0874031549386520cb43ca547fa4d242cca3f805ea923006ca0b548f80aa015c0ef929aa91b1de42b351b1a3620192a45c61d042552262db83e50381224e20688930a55521e072948585660272998c0712661520e404881529030184a3fc00100d151f61918212a8f7008c2105479a32e1032a3bc11d28eb006c02f5473810a51c6191810ea8df0ab489080ce8cbb44940e646558caa10ec32e45f78ce217daa36c0d10b42238e41088e2a8d702ac17780cd1032206c882911b09721a6c1555469815205fc06847198e321c6c224546787461e023f6c3fb0fd9519631192b28f771c5c3dd8768a8c71c4c8c05461874e4842a2fc6c90a4e1d02a2ec1ad06ea0fc2a2dc7090f01516636482f528af0d1c15554558f720edc33a9102a26f1b0c06691370df9514e38e9211075e2032a28c7a3289f0e641e7544d8cde1e62a25c397079d51263368794a88f02a4066432f82060cba2b1c45708da45842b15445872e510e3d682f70dfa510689e83cea87f22cc238543d88b611c4a05806aa7ff185c32c52158e2e1e5a8c6c4fb242930ee2838469089123de47b8e2f1c8210a403f918d0446391461c8c3b287a39242ee93ff101a09bc0e7543d88aa242445790bd07fa100c8e48e4b262e182c00e8869002a14040428e0aa86711a48fe518d844601fc2148e41231a4bd4724518d8c52242445888af24d242f42559431239250cc7258113262e000402f48f7885201fc47b8fb5231a402c11180172392404422c8471283a22c47b7926900be044c08e91bf1e354636111918ca87310bc31a518d802e4634214528388b211c28c6c07f095650c440191c90bba4044a19845902264a0a47bc429287223da67cc909281642da47bc07f08aa4fd44858217022623dc7dc918d283a3c248df8f5a91ef33e467b84ab25ea200c47b9432a87310a403f94390446472422a943b1216044c811941d023a3de48df8f24a87350e4214543b804650d6a1a9316a87301fc11184ab2862200c2ee94330226242aa1bc423286b22744845433893e152c87c85b10ed6189c95154318446111c286850b041e084c1249210a85f048c93f9404a85b165c23654018b625002a15c02900d150a628d8632a84f21a44758636a76f4edc8795425825e14342a25423888e1512a10c5a725d1507e24984a10c315076a0c941ba31e5012a0cc017282f048c02f5415a80611ba974c46925d1504e97187f8a1eb04ac87a54118fd62012a07c3eb052550362c28634a80f16640a1845b280e11baa05c817116d502643488aea80f22bc85992c0a80b166423754038ffe22da9f6d3ed084550063ad8542a7ff1774118841d26e6195a44ec89d11654ff631a88ed12114fee45a8470a7f3005c31a93f7a15601829fac01727e724249f8d18f00c14fbe280886ca7db17ec86253eba16621429f4c88d27cf42cc9e553e58a2605c29f1c1cb014945b68b6840ea7c3139c87c53df81060b9a9eec7290cb54f6e38e9210a7b307ac14653d78ffe00ea9ead2ff081d4f4e00780a0a75b14449d6486b8b0a21aa9e8c86f122d4f3e04e82b521494f2e01493caa79b119c03453cb88c201a2903c019240e10328aac4af22a94f2689284f0a78f129c27e53c5847e01b2865c46721954f0e11f90b72783204444e9316a77f22a446453bd890a10329ddc72307661e529dcc14125814ede1d8810ea76b145c28a85d98ba6176435d53b38ff24ec685e9316a75f40248f28817119d4eb63138448a757050c96053a98b4a150a9d1c44f0cad4d660a090f2a60f021409992c8a5af182c31a529b81de)))) (q (q (ReplayFast.packedGroup 6 0xc2c3e0918aa8270ed4a4753c18f1a05942c14d8180524f0246bc6d50e09159646b856497b30de41f941f383e63e148218bd92ade36042d48507282611a4ad28ecaa3a30d8c47c4d81a086360445794c69b03410c7658bd92b32504c8598d8124d222c48e84d8180c2018c9458001046e01a40a08623041e08a46c041f3a0863b2cacc8bd903e641442c9814d290107cea0981f320863b2c5ec956f08d2141c2d395a5ab4a40e2a40c473116222bc93490b32901569648491cd115d568e03195a1a4d25322ab7d0432096504c81c8ecb08e233e4458823724d2188cab7559f8246018aacccecb042e504cacc823723e556760a1811500da203c934882500be000c07c559b856208040e65599a08633e481c559784c20bcc13155958432400aac9c219024e018aac8c45b003e07c4abe54718a1a51c2ac7c7650d75563610b9588a353143409a91a8ab170c8c0845473826251caac4c1eb2ae536066c09002aa031194a8053eba7d60982ac3c6bb0c3e101c61d41f383e61a5aac1c4450d0955fe0ef8204aa37008cabf8908a82707cc348523988e622c4934882500be000c6a046698cd201aa91bc0712471474648490389aff0ca41064d7b80524c5a5ecc45b1d952f068e8852c83e707cc8218d7f1af63b2c22d8471116222bc459926921661ff45e08bd91caa005cac091d9a56e076400f8069002e00e405483a12a353606089811b024e3cc48f7904a97b32f047c2904308b6560c6be8d8117af01c406f8053003a01ac034823702824a4414481b7042e044c0314bc1a086116cac18d7d1b0248dc72a8bd9178201ac03491e52b0e08dc0a0814320a2412c5eb8f310246003c289811100c6085c14481cd074e0bfc9494bc18002018402f821717812f6691b8e552086116c13a8043009a2f5c000805f0226048408a90031e620adc042809c97af01a40a18f31010a4acc5cfc445002907cea09828704fe09d45ec81f32b062e7c01a807297830484ab99002973f410c7c282571afe35ec72a8ecb08b611c445888af24d242ccac291d9209616645cf8bc117ae0764179839510ce20fc0fa51d99f0a410c765845b1afa3604ac3801d00024e4c8ec805f01ae044c090811520063cc415b80850a1a043c879956907620b9aac3d1e500d241440a081430a0e3cc409990f2ab0b00940a48068a8272f647c281f32086560c584859d20b21a2c82b845908e222c493492371caa039c02d51fba82600e25ecc1f32086560c5ec8ecb08b611c445888af116649a485987fd23f648e472a51fb88b6007c00b92c500d200e408991fa97b3410c14380711d96395422d8843803e005c23888b1115e22cc93490b30ffa4b1403480390226050406281ba83e73b2c821858908ea22bc85e88b124d207cc72a884304ea01c413f82871f0a2f6402f800128ca561482b4bd98226048409181152006412c79882b7010a0e3c5b2c5370145210e0f98e552b06210c00e80569087410c22d9583159607cc72a805b0b12410c23a88af217a13a458885fd084640e20f9c589208611d4458926903e6044c96241f39d96007c821845b0b1211d445790b300d2505405480c5028201ac1d0958304ae35fc6bd8b651f0a210c56581b703da07cc1f588670d1e212c32f824490873b2c00f904308b6162423a88af216601a445987fd282a02a403583a1116249a412b8d7f1af60a1c00b80612356017c0f681f30fd22194421888317b20d241e54bd9846e095c110946506a61a3c3e68bd896cb05f40bb8b65050e2aa291bc01700be50640898121022a412c8018f3109460adc91b4669902a226433452118bde17d43588f73246a0b6c28992108b8317042f75583ab06410a46bc8d7102e01a2ac2d3172071560eac181ff1ca9560e76581eb003e116cabe558188b6007c238957fa80600eaabec471280646aaabdc909280649da9d9c501028603f2862c023276643128e2c3e1238955e60af81b6aaef001c07d5575811205740855573856e0732ab7d56f2ae3085c107556f80c6049c801956d8452083a8e3c469238d55ae09b83e5071d55a60fc81ccaacf020c06b80a0aacb047407d5563a1b6018aab0c1ff00e20a4aaafc2352abb1874a3e555b8bb6175435d5559846a196c1b681d48c031bdc89286070c0207ac2e381d4aaaf162c22b8472a1ef11c487b8474aaab0f941f08694aaa70bc415655518e76182c8d84785874a1e12aa7c14d1761052e0a592c0a63f006445888af1166223c85e87fd263d553622c8472aa970c8c10852278a2e0c9c91351cd88c24732aa3d547075e55261158212aa8f247c12a5545925a1e0aaa1d4c329b94de601490b3217a4de403555418a02046407d553f82420192a9ec0190819528e00d840ca39b42f48598029239a01a425994a28c7b113c223863d0a9554ee0118422aa731ca43195537843a018295ac113256954d600b812324cd54ce85d9458aa63048c980c52d2602233aa97d16900bd14ae2958062aa5b141ca95c44f280154a617780cc892302b448040d38a421b2424840cb81a60b0406555278e121dfaa92c2f10df9505600b9414aa470b841025521a1362002a8fc5072551484e1409212a9db007c22d8801100a42cc3fe806b00d200eca7680a9074254760ec951b85f24452a8cc11b2135505600f845b282a00e2a8bc0e709ed545648984ecaa27) (q (ReplayFast.packedGroup 6 0x200c25684ab0b8e17742eb8de923df49c42a587290c7537be45889091b49358622d8d61232247bc6f4902f27ba095c61282950432356caaf861d101a552466283af064a09540ef8def1bba113c3b395590cb2556c284849328021a526f7d477266e360a6b0d1ef1bd2116c81785891ac2379c9e78ddd0b2e16646f78cef248a4f7410c8d5b07ca0adc3ae8137071d4f7603091e1003631549798d82a79f113c2838471116249a444792b525ea360a95ad4a3256a51d29e1c3fb22cd35862c491ef1bd2162c2c88ddd1bde3584412888f2786121424f94a31b054f0e3ad844f053a0a64a00854709f2143408980ff19894ea609c8546a3df47bc922d2691ac147be8f7821d23c254dc62a801b257e360a8f7c43b298a087422d902f116222bc93490b324f64a2a8dec8af280943464248cc4a06304cc8f7502fa05e088c68f502fa062315400f8017045637a481790cd87fa3692818d0310452356a818cdc308b6085c81888092906018c0a08121024e046c6778ddd248a3312818c21710fe0d5467780df1b4a40c400d8d83045637a48668ddd100612b409c93e2a19b0a6414b81270e760d72818c02907fa0a7414d95ac86ab0a6414b812106a940be14e829b282254da1aac3c106a910ae14e829b21661f9c2158068a04b141c9d4501d8a1a04d42a55013825a434206dd01300aa036c02b5013806200bc075891f00b5401e1b38371036d3dee0b08f7a9f83089418e824904193dee289812d02153c9e30e831d042105560aa901c9d8300a49e14e4d843a3596a02918f2b3d055676081551ac322c4a6241559d8240c47e0901302aa08748178bd7901a14c611b8cf882ab2f5c81285311ef649a44478ec120623f046b090070896055472680630226037c256809f010a3c9cafa95d72b6535860aa8e4d1aca358400d9475081e54dc03081130b8e40bc10b844f101a187410981cf0cb6514c1d7820103f21434aba82e6a063223c9349031200e006c2078061042e171c0aa928d1c9940c60aa8e4d17ae22448124bd7abc249a445790b317ae3f048de9031219a3b029a5c5e9164d433622c90cca37b49a40aa8e4d0a623dec06f91bd200e22bc5eb90b30806404c7e081551c9a037c6b28d611d8242dc11b880d23d240bc10e806302260474793808506524f3a5ebd0b302aa39342988f7b1aca35848ea8ec103fe2f5a8ded269111e51d4a3b94a302263c9c24291bc8a634d2c81281230b324f7445888af24d214c485e959f00be40bc10e80011f825194818931720254f769a591a5204914c60918d651ac249a4465959f2922085c803844d1abe177424284b1093a14c430c93dca6973b040aa8e4d2696504c81795e380364a8695094c4a827578cafb9007003605547268d651ac249a4447805f00c2528c2078113022a085c24285c71e4e20342868085039e43cc04f804500a2012ca0955f782aa224472655f588b6404caf9c02900d257c685995df915e11c29a5c891200d433686690128d271a4c58e52a19162223ca6e415582aa4072815d0b52a013dc600f92a082ab577c80380192bc222c4447840f02aa57c238dc44f0a890556aef900700325784458888f24d2017ca9e88af21664d2c7bd80e30e363dc42d6902b02aa3b027b8c4850226151c8129477237a3c9a38dd5df200e5784458888f2a7a121400c926900be044c9a58f7b01c6029436f871b0b6657ca38dd0250eda51dc38d871d1ee23c9aaf9d5df200e5784458888f2a7a121400c926900be044c2278545088e1434a299548a92f023c00a53a38c3a4e8a9a5d5df200e006403f934b081e4b5444681130246045485990251e4e14348798141292e3b029a5d5f52bbe401caf985c7003222c445992690ffa018401d8217269557d6af0807eabe7007c76055db88ae576aaf8c5cd205d57be00f91e4abdb13ec29655eb8266481a90dc405243557a610e8906aa7717eca9d53d783e24f5c87055e7a6f21fe2af2c5c725ad577eaef9012abc722c4af0d4c51d81577eaf08fc12bbe01faaf0d3372bba40baaefd465287640c29ecc23727b14b7622d92dcabbb005c92f926b2a6d54761fe84fb08ba21a2990c5710f2d43d628990f4a5cf143409792a89ac713ec2974d5f889a4c82083c10725cd0556232801f00d2055403583a10032357c6b188b30ffa00eca8e8038abb7164c2374565829a11942c784fb0ac9576622d9404abaf141c08981151ef616a42a290fb090a52fc80355d588ca01a29ebd3d7112d4b1e27d92c6a73b05349ce468383322aba33ec683088219f2ae9c085021115fe260857ea8cb092ca3248898e122224a2855d18e1e1d0292ac6cf05553c7e92a8f1eab9f155c24855cd8a46544aae5c34b0c621cfaae4c2fd29f5571e05f8172a22702a417a9113289557164389106ab87220c438888710ba0aac34c8316ab831b2c15555bf85ee1afc19c870f079e2226444873eab7b1b1415555258d8a5492addc70f230156e61db8798ab6f1e8cadac7090f0556ce7608153205556c622d94a7a94e4b12334c4670cd156be3a7955aa8871afca2155ada8220182ab2c5012aca45a403155ab8b8e56a62428410ab4f1d7c2a455a58e261e0a75bc017003e3adc01d4bb38d122ecaaccc5c725a955be01280271079531e1d583f0a6f311849bc487d90fa201aa47c7670cb152064a88014a317) (ReplayFast.packedGroup 6 0x171ca08431f9bce317c00d831f1902144c6469445881e50ae8cb9556a8270b14643541183fe40be15b81d4863f379c14a8c2118be04c4042810f290e4b5418f8123252640bc6324f7b885e3dea06dc07101b522263d18888a8030cecae153e3843e5542424c2ef28dd046608c8848a7831b44ae653b38d8e572a945c45b2515444e0be9112a71b0474ab253838f5a56fa999c4652a9d4b0e22a9404a26f0bf489b527b85de511a921c6bf2889481608c93b2a2d316bc9e050f1802e54fa868c21f240942b616b94b09e4f0bfca2e41c38536070a6cac22d1e4d1a0e1d586829b1b0bc4ade4d45873256da2a6c4610a9933861cf95a48d8b1b14aa94cd3845251f2659c5b529c9325e1b6945298970e7ca314c458a1e4e3261fc1612585308e878840e91471874aa448278c4a1712409c42b192d114e2208658807f044c01f42c59026113c30e82c5045a1d9c32d85c70036209c14a8c232a92176c2ea83250d7649c420290d708a6228a616c6bb0572074a080d0ad02012cce5988b050f5a2cca451cd8d10ab33bc23848139146006c4098d948fd7113ca4742c5858a209c3f5801b07f60a7414d8c3f19fe007c0f887e70ff200ea162c22b101a209c30e8c2d0fd62154162801b07f60a7414a829b1966308c67f850d04320184404880110fe1f9c1aa801d19b6338409781d3039e55d418081f929ce551a616c7eb10aa228c00d83fb053a0a6c685821900c220043f380291b291fae4069465046e10ac6a287eb08ce0b1400d83fb19a6007c6168c45250622c44579269216651d4036811324851fae451801b07f60a7414d8c4b003e1fac40890d09a8b089c6a24d9ba52207026a2c2c50036209c0ff83fb101a519411b81cf0856119c669801d19c133be8cb840e99c31874aa482951966308c196955b080a023400a4cd3853a0a6c3f5881100d5215669a88278036204e1fd829d053600a43f58811266510ce0598170858b006c1fd829d0532334c08d82c51a9611940a985050202209c4038813086618240309383042e49ea162c8a319a6046c6a2844f022621541624cd3853a0a64a3a8801215e03fc27c80f90282426c404887f07f633bc00f8029058a228c14b8d351b2a30fc6cd844f0b52037c09c81bb0a920eec3948358858b0a7414c8cd3058a050ca3a916901f10b161628ce099a7045408d8cd2858b0b1414e829928ea200485780f90286336a9eec2170b8e196a9e7c7290a954cc61d482548d3b1d9c80e42c58536006c1fd829d0052003444d87eb10221f9c457888d08c2228c162869d28561034a8194f308414c762079207a32e4a0a8b0c44f0ece453e30e8658a1a34c74a32842aa19b22a42b34f7b89f6162c330955722c2159a626d47306460894223821281d303a4a42435584320d520afc12b02be574c1d381ba95af1b8c2f048a39bce228c6268cb31146313456b8f7b28ea49a445895d919b53dee0918cda989b116c00d83fb053a0a6c01487e719de22344578c4d08192b5e56b88a308b6006c6f7cd611a7b1214619d4c308192b5e4518d3d1bce30cc56b8c2c9a7b116c00d83fb053a0a6c00f87e719de22344578dee9867228c22d801b07f60a7414d8d3d0fce33bc44688af024630cc6f7d53d189b148c2374ad791460fec87a8ad7024e33bca3a801f24d231346f4c8b12aad2b5e451801b1a7a43d41fd829d05361f9c56b88af2aae352a69ec029003e30fa56bc12b010a116c1fd829d05361fac40880690282562a451cde700360fec14e829b196e02146f48113024e048c69e8ce11ef636cc23284fb1bde311400f87e70fd6200440888a300c201ac304821715ad37a61fd8cef005236326f3c11d28ee45a468f40dba2b2037c09580db252255e26eec24b2a95369615b80a49ac3037c46d4d1f853a0a6495e4cef853a0a6c00d941128e933168a7867a885710ac6e14ad7846e552a4c2c0ed238910ae22d95df130a377422d90b308563314099850d21e60504a158da4885726146ee8d1f1b0612b422590b308b62b5c62a801f002e4eac2158cef02a604e46f38d5b8a0e30962d4854495af2b5c14e829b184a369402e83fd00521f9a68fd0af130a37746b08d1f053a0a6414d83fb00361f9c00f8c551bd2044c8668cc5022a046c6778d5b00e2037c1f091c5036e16a40a08de70a0a0402866c113272940be042810f21e60ec406f9575266137a600d829d05360fec3f3801f18aa26146ee8c25260e3312612d0af130a37746b08d1f053a0a6484d80f91bce05040a18cef00e204e406f85a9037126164c28d8300360fec14e829b184a00343f387fb10022234a3a9477022633149e78085240e3152612c0291b492616866880f15ae358468f845b205e4f7462a92b7046e26146ad821f101a37a24c2c45b219a203c8178d611a3e2b5c9ee8c55003e01a40a08017053a26140898137026243446774985856e0a7414d8297184a017c4c29410984b0adc6128295023a048c6628cef010a43ccae99013013a1c9428a80e10bbe07dc8e550cd95ae358468f902f053a0a6c9ee8c55003e005c866800ca7bb07fc9ee95731ab54f7610f8de90bba073a9e7c11d024e048c6628d5b19de02146f7c2b721a92b5e6b08d1f205e0a5c6f79269230e01848f08063003631540898d83279e3774acf812719de356c03882b715ad4f3e61282950896))) (q (ReplayFast.packedGroup 6 0x8547b99170ad2f11648cd5695810a3ff4a47967d064e4552af6c58f2bd95a4e21d8cd2a343077c8d05691827a151ab47c11b022a3ddaa71c13d29c55a3600d94dcad1716dc3f0568987ca04b40dd50bf872642fa86fc60b21bd52b62d994acad0f08a409d820f08761522b42c0830985595607184a32ca95a0e22e8c78ad0307c4862567f8792063ab3ec407002917d60f285f4acf714340885679822a3502a66c783299a167a872d0e52a6d59de073962eaceb04749c456738276151ab38c627041d59be17f82e6acdb006caa156238036588a9a6c01b19de24242e388b1269a073ab35c59d08e959a615091e8accf118c63c566599a601fab31c88d21c104366698323025a111c086566189520af4050565f856a0292b2ecfd30bd23faa189c2b50625596e37a86f10b01596610d873b0c75595e2f48a848c0b17a430256558272027ab29c0e31b4b04dc6d253ed80464fb2b28cc812aad4fb600c93ecac9f23e48f451038f7a440ab26c5b70d2d23b6476863aac970ea41f7564986ca0de410956478dde13d2b22c0830029590e305920cac83182c963563f87863e7ab1ec141206158ee2e381d2ac73182c22f8868ac6f182c22f886ca183122424390c0a84f086c39d9426ac6b07acaef563395fe2cb4b18c3ad0f31311624b8c44ac5f128cadf562d91624692ac3c74b0eae561a974c8270d7531160438c44897f12fc97440c788ee031ca89562b84361cecb14c60b0c6d4b7e11b92df2bbd589e2e395c2ac4b171c205562388aa550ab10c0192a85587e22c9542ac3b11dc85f531fa63e2422b0dc88f2a794abe669844728e5039607292aeac3307ac302561786fe0742b0ac5012951584e2c2863aac230eac1bc83ecac1f022400a560d853e0742b05c45508ae3f52b04c2a3053e0282b03c5991fcd58160019540ac07173431d560196522c9e2fe8b26abff0a7c35586b90bc20742afec0d70106027aafdc20103f20b9aafcc131021d0d5e1e1873506ad57de05982e6a36f086c8db52f7915e000497b55f58bd22fdaaf0c0d70106030aaefc2292ae5575e10781cd039e189456b55cd8c16308aae5c5790fbd49261009248ab8708a41ac55bf856e53f2a13c60b284d56f61e48595031956de0428131013d56ce1918229041956b643987e8ab4b0214098809ca88f144ca23558b8bc21b8c0e654d5a9aa05b2abcc3c904cd1d96a6985450eca49c2a69c54929a6151aab2c12103193ff62868ffcaabb0f140c65559853e074aaa9c121024e3e5aaa8d447027d553e00d811d2a92436e86d8064aa93140408e852caa8f39942c88e5eaa7f0adc09b952eaa7710a44a5552f87c20e3aa72c439088e1962a61c44f0caa18f432d53f19ef2049c7d2516580ca45942064c6f98de07029cac2330ece19529b3c01b23374fc423851438c3a4d9a849c45908aa3e4a7d6c5710af213c26f3c58b0b2e3eb2664c2330fd532360919008990f113c32984470a85114e21a845299031154011931e98f314144344c6f818a07ac01e4c69900a1ff440090bd08ba54ec93b4c6588b211548354c5f8a0213ec7a14c27853e0a841c6452b85460a840874355817202cc04e42c58b26167484940f98b6e06ea01fc22b007e0b14634835518de086407c801b19021874030880910fe14ac643844f184e332432d85c719de31e2613c52b190e31a410c801b1902018493488b1100a43bc097850d21ea317c6468075184e115c4a0953d08de1124242858911f5317e09793948a5731a46408219024e379c62f812b21ea2a84646807509f6162c6b084850a550d561628c81058a03e41aa8c870ece113c09d919b191a115c00d861d0cb621f62e3885486ab0b146f3955f18bd03e601f82c518d2319443e8c6f06aa321c07c8c8086ab0b1401f8c6918ca01dc1aa487d803621f207cc44f058a0a7414c801b0ece52c462f811501f2017c0a38801100a49a464690af21de22c428380ff085a187432d85c708e610442c49142a9631434a394355852e379c091949118be202443f835518de04c415b8aa2a6b304c49ac548f810a04c415b80a29993086414c82970e521d6c1ae835702360f0c66452fb84264bec107548783a6325c32d548588860052a37c4592809518e2069167a32e11d264ec439088e196a43ec21906aa21f40304359856e074a01fc2c5007e309c1ac868910263204a1d8c7886b30b1464082c5007e309c14e829b00360fec1ac85c7081e22343f3802318f10d6616283592746321a1acc2c5007e309ca318c6f0caa5194409845906b231941fd8de7024e317c8b380850256180a1acc729058a0a6414b801b283a0484643805f0eb6202464e887f06b1518ea31880d04de55caa31c2c50c3a1fac6438de72aba317aa2ed19100bd03e614e829900360454a9780f8a8a70ac40ea5447810a0442a09c4350882196aa08c4930a954cee37a80bf05cd0d661e28358a2c30bfca634c21889e1d9c09d919a863f046c07c403f858a006c01f86891026320498e82958b8e4a3201fc2c519020b1418f803f18de113c00d829510264c742e3933a852b0b1461082952616093c2e38c6502424b5201fc31f089e0b1400d876722c21a244098c8125064c7445885c724d2223c32d805f081a111c01f4cef803633bc4845161a2c20c7ea09831f058a31bc093959925190c7e1629413063e) (q (ReplayFast.packedGroup 6 0x325c109548d88ce14140a9948cadcb1d9ca6145c3844607fcb7192cd039a492437185e10d5e101c35885c325f6083c0428249214950a685996e0a32f4ec44464895920e5b9410f807f2dca225400d81ff2dda465ca1456ed843e4a0ca3294c51d7d5bae1d68680add34a9420756e7826243cab72d6df11295b8e14f81ccadc340c40a093caa1c7188c87156df83fe577ab6ed5d92db7463ca4856d7881e3e962e38fa4a8e304d4a3856cf8242048c72256b3844a552ab37c1eb255557ae04295eaacd70a7cb37561f849647a2a6ed6cf101d225628d889529ba389400d85cd081e225c8fa93892922048408a96d6a9bb438444b87ff112a146c00d84092712241c10b821f00fe537408a80732a7655cc0f5803b003a007c2948e88a9bb087c03f90e1111a146c1fd94651f3a182c74b90b3003e119c43492b700d208dc07b95b31df93e961178358912b2254a3285cd00364c74a6e90ef116653147014895912a241a746c06124d222c440090b308b64a84960817f2a052256a328217043e587c44a801b0b9a4e2498e96d9022a3afcaa58e8c912b146c00d94652566182421d84470b9a43849c4931d112a43bc0898585116618cc23a87290a4a16242a48fa4ac3f146c00d8237296a5b6c11b94b500365194b35961f1d7d59aea328237296a006cae182b72bbe171c135840f25aa43bc089812311660e3cb5992832cd61d7c77956dba8ca587c74f56d9ad9a5312b6bc07f1c2252c473356d5a17a2002aa5d473088e552ab69c22f2ae55b468be8782ad9f223c9b856cd88b622c445788b324d242cc3fe92c5258205dc9c556cb818a5692b64c77524a21e9c3d48b1ead8f0a241f5868ead8b0a8410a56c3824e046c7a052b182564ac2b60c7352c515afe45a9282ad7b1644236515da236457294fd29f0c75580e94f9602ad77119443456b9a24a0742b5ac2252391584eb098808a81b2024305940ca5330db4109451b8a36241a64dc0712531146e10f851b1936006c2e6840f21de22cca97d4c500fd326e28d94650b9a085c15b81372a5e1ca400d840f112a1614b5a83e1070e578c64d56af83fe073264dc2a1056e04dc6e496af2bbd146e10f851b0036173420788950b0a326c0aa94651d7e5ad439487331d725ade09c94ac9937006c10f85cd081e22542c2821707c204dc15b952f070e1ca4b5a946519355ad6305863299370a8415b81372d42326cb57c1fd03ee0c7407094b305cd47ee00f91faad5b16ccb3956a78e6a2caa958c08525615a961118212ad4704e494a569f8982058c2c05687a42a1a02ae6c0852ca954fe2e391caa853103c9fbc5c725554bfe97f854ca5434784935938aa05f08bc817520d890a236a637c3e12d4d308e09b81c0930b1bbc37887e28a3731bc345851b00e20fac314840903fe26146118217043e0a24906807f2542092412391cb039a0a7c37180eb0d5e1782950c07103fe0fac144928f039e0734acd829f0dc616dc2f08fb70d5e0ed4949520d842e006c8f6d4c51162223c14a840e984701c400d91c50b9a103c611888d112e10bc304860b216647d40328223041e092408982372d5e4a3c8f6801d028201ba8e2c45b2335261628d81ff18de01c41f591c5042e087c144898519063214906807e930b146c03881ff07d60a242e6868b00360feca6e8895111a43bc2c2889911664fdc4c292a12852326464d920c930b01c42da8984a7ef08dc75f860b08b2199c2f48eb4a54307fc0388c8919163ae4906c249048e566cb5451c598de1a2c00d91c52c863b8a8e2c68b0a3601c41f5801b29ba1734906889721de5734217860923ea22cc64c8c9b00ca11b4111820f0492044c2c4824701d60702637c51b07d65a9228dd53f18de146c345801b07f617342078895111a16149508c4718925ad4b568e6d184618cc233821f0e5221a403f84f9238a399c96385011cd25aac70851c59f825a1c13a824701c24712950c01b0b9a103c44b87ff23ea007c8f0803b043e07acb51529f80364fda28fd2a10381146e637953f07d64a7c4838217043e01fc2db85cd0036103c44a8585111a0fecb4f94651cda182c23388690c66140428d851f1c2204b45be529f920e085c10f807f0b6e173400d840f112a22641f5969f1cce1d7ca3287e1175a39b43ba931908ce4a7c28382372d0d5a7e2e6801b081e225c3ff888d2166007c01c93890076031408981eb03765a7c14556b58c165194736553f98de006c4838217043e173420788950b0a5194771807f0c1618cc394953ea54302cc0de51a38c16468a903c22f2a7d31be00d92a10036481c2da8c6f28ca241c10f94dd21de22ccaa1928308ae3afcb508eed0ebe09b4283968698df481c1f5801b28ca241c10f94dd112e43bc8fa87ff116631bc9418e0298df16d49629283022631bcb505207a8ca5a3444b90ef23ea22ccb59920728ee555c74690f51dd950a6305954d285252a2b59d2831dd15ac66ff81271bed5abe6e28dc9048e03aab56c5af0b6a39b473496411ccd5aae0b0810cad5303ac91156a7845e0a4a9f1c12727c55a961119560ad47577c03f56a1abbe3afa307c60f256d5a7e0a0823700cd5a760a081baa56b49a444792b4a433048c90c55bd822a051cade52198e664862b4dc01b0a861524242811322c9199637486eb0cc95a6628681350a91569615b95a4a2e3) (ReplayFast.packedGroup 6 0xa8414f812115462a945788ae715fa252419d833d0b3a16642c980631606349c6868d1510121d6c2a085350b0a3464b1494331a412a966668077154a1664686818105aa0b6415081332e5605a455e572b999a01dc552818105aa0b6414f833302d22aea552c2a1053e2bd41998aea95470a8414f8aa515460ccc55357298a1a14aab93c4a7291d57e608a95f8ae470024a5456678b8e121420d55f9a15e599c0058d40864f021419395f8ae43087c31c5713a102163c84357098ffa49dab82c0172d2d5bfe8fa8062ac8758d430253b1911e4e9a86fd64321be00049d888eaa9df171ca774c03980617040e756f7a7c24e5ab79c71d0ed95ba608a8f2cadb7021c05156d9889a100c09e876722d612b440193492daf10fc2a55277ab1249dab65c2b7027a45ac2568803089602942eb84e70ec95afea4d8de8ad5f4b5c2c296bead3b1a34b4e4c878d1a16c43ad844f190e507c3295479889e51e2a9cc5c72a715a763ad8654ad33008c98b54dd8e6a5372b47c403235d59be08a805f24d222c4aed56198b8e5862b1dc59d08e557ae8cd958f800250d2abac1232e093ede07685b71f6d550609e92c8a987006c934888f00be103c2068113298540662279018a5875b6c96154ad894654aaa3cc7672d314f563a9958e858b166416252d38b3641ea923c225041d443e356910ea45304dc15b83869d335c4c74c81211d71381e24d8087013d2fee7038123022a384a5d0cbfb17ee17f45d05143889e48a27d2c61d22864aca6ecc1370ece52b242dcd5310b6006c9694dd79bae046c0938f4c9baf3c8c08e90209aaf5a3c79181211e05354e42d93d528f222546a9801b00c22014877840f0b8e49a44589541003601846ab8121024e491c7388dd91bae53b26abd1c500fd354e00d889500c22014877840f0b8e49a44588d531aae3e94aa0c89528ca4aac0f58eb71cd64a0c73c4fa5a38a3e926abc01b112a018440290ef081e171c404887f297e121409c8d57023652b40718729014a0a941ae835f062a0eec9558223041a09b487f4d578036018440290ef0ffa47147358f45003e57aa6a9cd531aae3924b84807ea9bb0f141ad52d380c2201487792d3081d51e644a885b00363b84b908060a7ab08bc42d801b279b018440290ef274f103c953c5c706b1438e9f2810e9d174f546bd4d9b8bc6438a6bfd197081d07f60fe81f705cd216e42d821708125c942e1485b9d16225442d969d27992ebe1248d7e9267050c499954090b7085c745885b175e22549538d9b26e34dc409081271f454dc67bb812320414a9e71581211c91366e44a885b2d1e3a2c10b8d9b1f4b01fc0908f9a9b37007c00d845b2c763c0c8188141176201a40f596ff101d2ebe5d78fa5056e225400d8d9b2de61fec44793709b3738ac0918e70975f225400d96d72ae6225c0f591f50ffe52dc02f8e2b022a52c470b485b842e102442d81ff251a5abcb7185c7057a4b542f081130d5e366a42dc2171d164e9c44a8baf10b64a9c9e6ce6b25aa171cb378eb6a54f2254923d24700fd216e7458baf042e4e9c44a8e6b003e4a9c44a801b10b653749e652a7a5aa4a9c75b53cd80fe046c7a29465206242240a093cc90b7085caac813900fe370408d8f4528624aac0428ffd2aea07dc42d4baf842e4e9c44a801b2d3a044c5d796cb023a049c79180e3010a43d404f9027090a51e4aab56cb912a006c7389465212a4c742e3966f2b015a7622d9286975f085c9d388950036038c2519397175e128c09c80e3014a52b436f85b308b61024b6581cf2dd21784b4e86b107d61daab65c1eb176205040dd828103714e9eb9293a7112a006cb6b88970ffe5bcc73553a7826e5c9415b83e1112a006c1fd96cb2db239c407195a5014a4e9c70b56d9ad3a4dc69b881d2ad97038cb1754e38946538ab1dc01b2db13a2e44a96f71dce085c7458e01251a5abc2e382b725aa049c75e4e8b912a5bdc773821700363a2c75e812700be49a4a3288b11dde4a0c7704e8b912a0adcab981eb2c76006c20792d5112e04743ff8e8b2d9600f2b8fc31525795bde44a971f1d3a5bdc75e81212e463b82b8fc8952e3e3b82b92c1ff2ae55bde44a96f71f4b3e9496a56f7adee3a72b91c89500365c8ab8fc89500365c7cb91c05f2e4349a4a3288b125063bbab8fc8952e3e3af408d95cd1d155c7e44a8fa519de3b5aa61c5c7090a530ab8ec45508dd5c6e00a81e305cd5c1e227865529ca5c1c2a4569d803e223444b90ef21661ffc459969cae33047484d52a3a5464bea88ac2f9003e4adc03481d922295c5e14581b505195c561138658984b141c09c8c24ae27048c0938e90a1b7006c09390db231b1cdc8c653ed88aa4fb2b88c1471d115c3e63d8c7f0d755c36223854aae1709e4137820e87cf037c1f356a380e25a8ab84d1e100363a34a76511581520e8488a56f782425bdc75e5143889e073c1379142ae0f044cacc5705822a3d32b81c0852e0304ac04e56ff911e5ba2b7ecfa3023a3c0a6cdc0df00e2014c6cd80df252a136402d56fb8a2651ca06bc0d72445459e8b3840eadf305ec0c291faadef04540918e8b29623b9a9d3c11d274d5bd62279142ade7006cab981eb296d5a769c5845b2a0601a406285892d395bc63b3844f0cb54f66a5b93d9256d5bbe08e8f449c0f381c71356ed988a1aea64bc61d014a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c0a90cc21d2b3e2024403858521b24ab42189218a15742acacf53fb823a4b1231cc143279508ee0318809100e161486c823b0c714f9e25696a2a71f0aac094882b10c14c7e3ea915aa51705f4a2542ad85de0ab290ec79f1605482eb648b22a3cf008c22a931ea37b100c2258c3a8e271c4c18b51b7839e0c04afd92932c1d454e227875b29b5447608e805ea013046c10c80649d1b1154a0e4deb8b3659fa678c01f2ba9326623a8d6c98730a841f0822f24512bd657591cf15ea326461a8c2918725c1257ad4c5115e42cc22d847515d6146c67882231bbe2bd411b92b7187933c667882371bbf0a8468cc223041933c620194c5115e42cc22d82a3271e01aa66ec13901c6480207dc82501f5331e14f82a301be5c02660c29f0546454a656c45b256d18de28982a1054618da64fc4692439324e3b39672991f185c2278c3a9913037cb044aeb9a8e2bac6be885b1926116c68c8c6718e22ae42384c71842e2cfa633c237047e31c2575c47501c62baa630c0630226435231bc161022114d611b966888eb351c29a847518ce324c10e8637116249a4031949502264024630463788ea242463d447588ea08dc6a38535054208fc638821d23d25b1467886090876111c31b8061292a00046608cc68c6f116c40492690b0a22c431b940508e61ca46ef85890a92150c089849f250e3612638c2a123d237aa23acd470a6a095c59f821708ea33ac7468c9288eb11d46338cf919b92ae645888af24d242cc9454aa3a87a00048e244758a6a095c59f82171d1a11d4551845518f511d623a853504ae2cfc10b88b1116a49a48d38063236e0984b1a8cac954714d412b8b3f042e3a3403b859d0b32164c64f8c89191e2a8c9fd82629547095c16b82d505b20f040c08c71154605a455c888b04a93a3622d8e8d251601b44049269234e22c4131818108e53a364078815216649a48d388af00c6098c0c384729bc7011400a4da18be61a126cec01b25aa018408994989a8f0a844514cad8542048c08a8d471ffa32b2666c22d18a30a84a454c27878227625b3c3c113152cfe16b82d505420834109862304a92cde0f8951a95e32bc40bf817716cd2bc659f817b166d2b9e5738af1067a2c0a4d1c4310a5d14d629a8c27223a30d44d18c93199a11646284ccd985230e463ac017233531468e78c989873225463a8403053e085c8e781cd193246bc0f58459003a55f24d1cc390286268c10b82d505b203c40b48af505ae0b64039803318a132fe458947f115d268e61c811500c6116c0a18801216601a400e82d505b203c40b482a31346314413f89b50029314649e91ae9347268c8d74c39987200a46288cbf1d1a33046174cbf98a230e4014845b199a20048598cbf00d133366f180630226402265fcc3910b631440148cf71982378c9348891116232fa660c45b2012044c031880124d242cc458806923ca05046d094051999314610b8cb519822bd46284cc1842e2bd416b82d9054600cc44a8c3d0806005265ac45b002e5b34922846f2df24b1261cccb51b3a402408991bd100242cc6608c3918823a3600b8e8c9983314400f95b123ca05046604c39842e116c10f8131054230e495b8237041946f608992c500c63144098821f187136766ce88011bc640240898063042e2bd26f1caf5045e085c8f38cac9b430a84151967a9b3b42cc22d82a10546368403491e502823672660c2a1054633049058de29b4300746d0968f112a35a26ceccb52416367265fd5d9197d24ce499845b23794f96457954ca39f0a84b0f511d995214d256ec13d15b924ce85990af1265402616a82d905420a8c08493e50a55374e1188af49a2b4f9c4004d0d8bba074a67bc2a1054605040a1814d195e482c6bb4ccd85420a8c65f920b1ba5309e29a8c35184d32a61508227291530d61118af4984f30d46338017184e07acac04c27adc6085c8e24af583fe5b8a575c4a72c112b763b38c26954b1e2c2d587e08a6b340429a8d15199a0a7c1518aa5186e2af468695570c7e039c4588485013a232c0899008957b128c31f4aa5999a0a845528d0d1ffa32a408a890a954b3334635882988b6507229acd0108aa14d46868ccd18d6501445b82a10546205c4148933279632a40a0920a8a6b169429a4aa3826a5ca231fc0e72c1114d666682d5059a01dc29a83ed07ea18fc2cc8593154a3432491c6cb2ba118fe16a82cd07ea1e741f68331199a0a8414f8af515d618fc590870f0d962af41bc8aa30c521cfc491891d10ba21c415582bf062d2af65568123022a3434b948ca895470a8458e82130c461a4231fc75f06fa34340918aac8a6b333403b82a1053e14d467b8aa3157a34342cc812315ea2bac556839305d64474590838515ba473c31f940111e918fe35a86ab05421e743b4863f0425473e6668abd1a1a166403b8123155a14d467b8aa3223a2c841c29558a23b0a7c57582eb05422bd435582cd223a473c47a511d8d964472582c85d05552af666680770a6a2a8c67b82a1053e146455e8af515d62c1438786cb286648fc47a54338d560b348e7c79d0f5a456c58f4b0596421d7c3b3869716392af667b859d0b26349c552cd150ebe141c8e74aa399ee0a8414f8af115ce2bf42ce85990b26349c686875f16061c3c365874112462474488917d2a4a33845808b050f7e2bfa29acccd00ee) (q (ReplayFast.packedGroup 6 0x3dac08e90f51e2d38f675b8801100a42cc3fe91150071349e7fc8fed1a4e38f47b54ff7802e4bc42a64e3d88123f9471e844d1fee34947f990f51e2e10ec08e90f7116249a4412805f21a2000c0aa971f2de138f67f28d251fe643d478b811d257e38f44858fda9a57185c234936e9a4f3fe46938ff7089a4afc7fc8d2b1fd9349e7f68d271a5738f4a0c9269116246947f24d27884e18a46928ff31a4e34ac62292bf094e457c34b85df086a10ec2eb90290f1e1a0433d81e50be53fe66928ff3095a141c2258ff9027a405a7fcd2f51fee34947f990151ed6200c2e3815502425b1403188090b0a4b5c7fc93838c4646f2692cd251fb54df61b6865aa6af006caa18ff6a51704e403a928aa14b04548525349803659ba98fd4a927c9429684d8801156540b689284f69a4b34947f24d2990e21c4a692c54f205a038c8528fcf1a4a38f46948fed241b337425181390b6657f470384c3279134a600d9557116249a44479477081a483478b4d25a14a3f3c00d8eb1205a05d46948d25006a53b4962807502264a2cb288feca517038c66e96b70b6643fc0dc837705fe0eac1f750a59d6240b4071845d094e236c78b81532be540b67588029203e3daa814cff91fb61704afa4d819b0218e2813c44726f1408630e92faa01f447408e95208e8f077cae847438e861a643a343d5875606840b843d187aa0afc1e84bc58f7e59ca1a7c34f067e2f125e3c33506960d0c5e34c1ba01e306caea8be8a03f4794a0595daa02b112ca02500f8eea587a5f0c7a717c14036227937c92470cf4491500385ea4a2a800c3fd2d053ef60c996109bcf16646f34fbb87264e0a494c46712513dde185931e9eeb02149db42ad8da20ab2389c39f0e253af601795e09bbb188c6ee4ce388ea338a6decaeb1b7919ce23486729c93100c9a4432b865601fa723c80128e9356689694749aaf4fec6a9d2691bd10cae8078d571c92391c6a990031eee109c44884a701ce0cac09f8d55813e003c80a432b9aa6400c2538085257e10e48af8891204211542018d591aaa14ec00a92931d7a576465f8141029a0444006832b188a177a724cd57201e242c7248d5320063af421395a100c6129c9448d611f7a352c760902c9c8f242c7244d579aa6400c6ac8d551c8e39246ab88911e46375a6abc11308063eec6ab93710ee71dcc7fe80e507624292723d00f1c8e3ddc00b80351aa6400c7918dd7089645ac59b88f69e47038c25388da9c8f044c6a9900302ea3eec6ab9371238245ac28693e09aa73c8c7248d531c8d3c8e7918f751eed3c8e75e900f1e465b748104f23a60e3c8c00d93869f7702146ab4f759f763dd48104fbb81be3af422d8d591aaa04e4703885b201e3ef423880f719de22bc10b85c72166074c85b909d057a08dc816861f041d3dd67dd8f2328ee49a44588f749f77358487a8485001a50aca514f75a98a3af2790c55700193aee014878b08d21a0433d82370bc64d5a723cfbd00fe3af400c8d51a98a007c45888af116649a485987fd29d200ec12c8060801311948598869001247926a7c3fd2c71353608e84670286488440094170002000c08c416782ce0ca4a234d4b8806085c3119465041e2cfc92492fb04a60944356910f25265912418d0f51e3116fe1f5968a801b16fc813883120024bcc00645bf80fe16fc93488b1121240322dfcd4b203e20c4800800d094e16fcacf80631eea04746b08f208b7f16fc814821d2e59352e006883111224002418cebb00fe0034a6288b124d251d40898d4b203e5b744184d4b801a01fca6288b1111e006c20785c70b7e40a422d9543204e185c8e282171aa23534a61874f0ec2486c40692fb03a6094c8db4831a8ee3dd48df8f208b7f403403f8ebb038700a4a1a40f780364fca006c00d1d7503ce934962c801b4f64039817500fe391c00b8fbb204e007c22d8d4b1a9e54bc45888af116649a485987fd258a4adc03491ab00720e840ec80a905f220f4433883102b203cc88e80f7203e00341fd92f5200100360ec800d10d216fc0e1572f8d1a5cae3ad94e526f9500e11f943ca71711c4a01938a9f7701fc723972b043a3eeca32902928764032b95ce4700fe005c8e28ebaac43116cb105705a4d222c494153d99c8e4f6403f8ebb2d8f116c9aec01f2be24d729ecc07f2e563eec723972f2052116494188af116642cc3fe80172e0a085c75d9581296a5b349ec81eb046e5b1c7ba572fae565cb6a328fbaae5701fc72395911d7521ae305886b25ad462696b918921395ca61e48154a94b182ca5253c588ce4f128dfc45b08e2358424290f51162223c8df94a3200137761128ddcae03109c02a56f18452084ab62c21f04323fda8b1d1632a094b466bd92d12cff17a4305845f0ccd59ee7858fc902a63a8ab0bd617039d59ce33a83b70f29587e60d95d52c3d59a61da8254abab1e9caea561f8f3e2f9aaeac7ad183d57461da933a97c31e7c3d28be0aab309ac183964aa607006c9818410a7d74fac035551b807644549c553af8b8e5bc2646c50d0266151228bcc8d02464ebc467800123ea505a193c517064d4df63ad937ca933130c278547f8a0e127c80b543388d21a1433f878b0d2d4826aa89208a803006c1fd8501280150162568c24a80321a4400911ca55b005c934911c946316bc5184499893246f2581c76f07e6) (ReplayFast.packedGroup 6 0x47a3e8c8ff17e5047e08f83dd03660fcc3e88b93020e02640898f1f1922085292ec4352dad047e0898c8b07562e4c083809901c6574c78f8eb10429045e08b832b024a047c781411786563e8c08b8f4c9637384c08d8e44959310d421c8582958b2b1458d8ac90aaa2b0a91bd25d00192c6e2ab85591635322e1ee8c8a97270f7418183a918e52e0e0cc83ab02d92e063d28b9296ff2dfc5c0879f170547661238b9f0429475e090811b1df1475669981271ae946fe21b84430a89438e3ea9124992310ecb864b17a4de01fa248c56109212b165918b170ac22b125c4c6ef0de21f6a593cb2724c20caa593c7370e6a412a1eec10701322c9c89284eb09d202541ee83eb0faa1f2c2a3808f16de324478f4b73880617825b0cb7316c20cfc5a94b27820e2c9c138827b04192e1e5c48b8716a135261d58de4964f041c5938d4904fa08325a4c581169200325b6cb4f0bfa2db2241c4830e4e1aea7dcc4031f6b19042f04d4b8de20eb4b354d49964e352c1468d4903962c927adc08f16b359f42f94b2796b2352c1398f5b164e2b327adc3a90de60794b354b5996b209cc5944de5992205a25acc10716b20832209c643082611425accd4b1a92072c13e8a7f01822e945ac9497008f011c0194d4b83920a041418b251a93041c9fb826b04ee083247fc8ff17ed2ea65d48a8c99cf2d3c2ff8b709923438c0844c15888a08525d4c5ff13992e965d28ba91829322e1818c7381c60fb25acc1e7292d2d2e00b92a0955f17ec5fb410786060e9c07183ed0446041c88782472ce1041e1d380e3012a2d2c0b883a701c62abc5ac85ab020d2d6618183a701c60fb415e809516960a7cb3582471a964acc31296ec820f0e9c07180951696041c171817123b610f4a4b80e700652d2e5ac8303074e038c1f68223048e59c45a5946096b30c0c1d380e307da2abc04c80c52cd6443ca308095206243cc1118443088e144c107949704e609ac00e92ab0b8e2dec64885890fa253946a48b5919ce4e746454b5998e64e746768b5919a931ce64a8c7316b3087c39d8b589a932dec0068dd51bca08ee10f873b047532465bd86f10dde1a8c37a87db16921dc46af8b7696f72dec6a4812119cd2dee091812719a92dde6748dd5192236e4b6e8d7896970b8c15e829f21e6110c39285151696525c35d81cb03ce209a5a5c443088e525c0f1820e96932d245a58b770ac22e0a5a5c5590aae2dea5a4cb4b169215545a64f098c1646e2717c21d2b29355e10c821f1fdd352e1d3819902e134ae0ef9668908f21cc4234c8199023ecc9e48c811f663ed40068d4b1c5e34ac7ad80e3094e236c03f8d571e1132066a58c809d4300642328eb71d42017a7dacd4b1f723ecc640cc811f693ee603f8d4b1c5e34ac7ad90f51e1240547dc811d27b13a8640287fd100242cc8ec4d4b9a563d6c6a58ea1237e01fc2138fb50b5a03b444e84b323ad2276484889d2a0946fe8df807ea30b46142be51bf9f6634ac7ad8d4b1d423ed423090f523aa4dbc7844d4b80fe00347508fb51a563d6c6a591bf1f66109c448932b1f72162c584964d161d46fe6958f5b01da3fcc22b801b2a86528c1958485246e3ee4aab88b111b649a4a3b8f089a573a848df8fb300363ed46408d2b1f724e1c9d451bf9a563ee4225889111ee34ac8b58fb89f7f005cb664d2b80fe3a84aec88b124d2505c0008fb5237e3ecc22d95d91266407c4578f09001a42cc85e851300d6153498b82370bc63efc6958623286546fe9618fb49a973ed4750807f08c2537c6a58fb327ae3ee403b801b00ea51dca3a8f09022646fc6b08ff32779352e03f93d71f7201d421393e5116249a445780772656129c1958d611e12047488e8063000a352cb0a8fbea7cb01fc4848fb4a7b3242c7da53d780ea01fc9ec93d6a7934f247dc53e18eb65ada9ecc45b1d414f5e03b93c91f663a84b36832b089e48dc814800c992f358464b51d59f66006c87a85a923aa550c19553c9912245ac22588f6a76f045494353a9a60e3c2291bcfb50052407c7ad85b3260e475603f8f0923aa12149e1811d246d475606f8f0923aa4dbe7dc9357823a541a8ead1d5089e04e49d48c250eb600340aa8591232a085c64b4f1d80363c7488e461b8036186c8f252f181e65242634cc6925a948de2518fb8a34b051c55f4c8180fe24247178c8100fd43de30e822b1146195c32c85db0baa4a8c38e921b0d7614542244ff9829a4f127f9c45b111a43bc85990bd11664f2ca82855708dd3fb685987fd222a46aa7f2c07f1fca22547598029298a22bc85e931728ca40127f2c8951ff53f6e0f380148e3f1c7c3c94fcf889e141c3ad952d0a92121408993c29ed7129ca8b4f178036049c907491f83be0952101d2b3044659c421d86250bbe13f435d86e503a507eea06806280ab03b491b820303f601540b281632676591c48f405581da01c4b2d81bf25220152758c43b2845304e88c83b902d605c492d80b9021d084630e8210974f1c9497d4ba598262e942fc8ba6982717fc2fe8c129a4f007c00c93d69267116c4994d259fb634947f68ff91fca349ca838fce9a4b3f946938fcf1a4a113c758845b26ad34967ed8fe51a4a3fcc2518c251ed6349c7e7801b1d624e1c78b9031191a05042c493cb28165c72814c4a31849405e0b181652bf53fe66928ff30246))) (q (ReplayFast.packedGroup 6 0x3bd465182191dee085c6868ef900361874a6288b124d2223ca3a840f275e0f8a186c8a3064a2034ae19573056e171caad81df25aa021c18681130139343630e844d11461774a434ca399463bf2652c2cf04a911b691e846c994735fc77a8ca51946343478195e91df23bec48488b124d2461c0318113261e112c255919f895a200c2e385d723dd343677d8d7f1dea242407b88b11df249a46af8063095a3432782d5e7296d3c062e3932e9dff007ca5b919f219535fe73f8efd298a22bc85e8d7f1cfe35ec77d4d7fa8ca3c12552c5c7003635fa1f1cf1f0036343477a8895169208cc9e68eff1a1a3bd49d490ef1166555c780889516923c7c9418f050d1247c478383e30eba2a929d4c21700364e9c78f539d842e4e9a686cd0d11624e72686d30f16923c7c44782b7046a4ea46868ef8a753006c9d3530f9e3e08749ce9627116222d48c391a70c6a1824aef822903d64c3a9cec9091df54e2e2ee95c2a6df0a5c1cb90bb24c1047e290817f0f42047a989c52506a235da93dc2f702f2512a431c6c30922218c37e512185ee1b0c0be927b22420aaa93ec7b124f94b96185915aa5430eb492d523f830e149491f9450a4fb0bdc0c3944129f50ed61da92e4a4df0ed4afb52618d96515a901c477091d473e15691212a5145ce288857c8d3f1a6434f848ca2c302ac068513386ea4582497c561074a1244ada88c5125d44a6081816aa1c702a40bf9528819f02ac06750d586e24f6a6bbc6c9055621843fa88bd124a123434f87409a031c7c8a586589873027c05082b7027d1ad65f98d470c6e335c1508123022a35cc7fe8cae8c6f0a7c66e804918722fcc6a38d731ada43546be8d4b187a012429a86b50d5634bc3b8873b002e087c0938d0100c635dc40488070c6e161486c8caf2c5255246c285971b120fac5184d978b8e10426a3cd971a8e012286acca900913d2e30584672331365e44a80489a972fcc0248dd31e952fce0248c3517e5351e6548dbc9a4312148af4d07829a2a72680c4fb0b164c0267dc78b240531ee0d48be698d704540a18a9c97e70b5c20194ae90af137c26c87e48093341c16682d700920814b71821722e501266838aeb0a6a31ec67d968f10ae171c024960c90af3404635829f10ae2fcc10b81cc98d7341c57582a10c1631ac8f48d2097e7341c9fe8aea90af341c5758c7b19f6100c42b8bf2809301040248b0e97e714d45f94c7b8c5214d435c86ab081217342f095ff14fa2fce5f98049235d31ae6838c6b046e2cfc10b8c7195722422630c11324f914d66308c710a69318629a82170542351a494caeb1b1d14d663d85349237246c8f0453598c2311c29a82a1053e088c6ef8ca92d4a09bc6de8609125207526a3d6e304de083269bc5c72d5d31ee61a853498c32bd429a49298b8e4fe2455c0172d01215e0e38b3e8ccb08fc23393ea8abf116430588eb115619944798857216608fc49490cb00da098cacb83992e46157cab787112a8930a614f82a321a914d629a8d470d2114d66148535190631ec23a829f05462424458926918c114d689982571a6e14d459f8d8f053e00a423090b727d6203c40a81eb21c649a48c391a71b7a098c11481d100c601fc2e3834d0c7534de8998c291a96116c5758257054259b448491e9167e08dc6b488912d1e08a46cb801d1a6e53a409393289a970a849278ab8985344cc6148d4b0a6a439a614d133185214d48738c46985344cc16682d704ae08148948c290a6a33e46205129a576005c404919b22521614a1c517398d630dc22d8c74a267473c1508d0718d634049278cf8a253171cb0650e3853e07ac89981cc9e971ae435585e103fe58326a5caeb188d2be611b90b329d12bbe577833315f1322e2bc83b9017e1e5c35984c298e70e8405488649647165c2cd8f7e963f2c7c590879f16452dae7b28b6b1ec5104600d917308212e7e371829f002a2e7ca428b938e4e486a569c79f15a52e4664887ea970b0ea413883f496c70ea413983f487370e6c18b4b61875a1e5a5adc3ad0f820fd25a9c72121a52d4689280c0969f10e421a83ab075a161a5a4d5752df92abe22d938a91ff050c65f47d183f2073a241c273269d104eb748f80808b0adc02243dd9f4204547a54319886e111432d411f8e1215641d294cc820f0e7418c40478ab20e94ada404586060f7402282db18e501161ee81070606352c5c98c8b0756047c04a8045224a135c87187d70f9613ac0738b49008e072c5b18b56808f08149508b85155e2d42022c095011e047c1ee8045090610dc00a811f011e02541ee80450826011c47f44138132041c08f808f012a1f441ee804509062e4c0e58b4f09ce151c209926e969f2d3c5b08b5b16a609646404045861a01140288a9f931a0052241c095023e0f7424188ff153e2db60268b9089071f440478c8b05be352c0838b6d008e1b8c04c829f002a59f4221844509aa120a7adc43d2b052e460d7807a96db1b8c0e583dd0fa2025408f8099082e2db4894931329b62e423e8c11f012a0f74930926f26de0c3402280511eb61f429b7cb93023e02549308107170e4a867b985f2a4df072488f8b86a4c30f743e78b9099cf113420e4b6397160cfc5b14b9181c60fca5b8c7ab0f422e425b6cb6d16e12dae2c7858b1ec1249e4938ce091ff339c5b5411f99160eac08381132ba6) (q (ReplayFast.packedGroup 6 0x1d122decb410d9212145258bed09de1bb423b80ab120212eca8985890b7a117427d88d30acd438e36c8bcb05de0a5c353919321c62fe45f884cf17da1bb463981d70be5400e8928bcb05de0a5caa2839702fa55245f586d709b613243828bf117da2e8c376855728d630041a387af2006444c44381ed107951aea358331068a0ccc5ba8bd30a7e5bcaaa4d125239e2f2aaa2c0a9015a2d0426b8becaa5f44945e586ef07520c2c97286ab0d4e1b5c36a8beb2a5e2e8c13581df07ea0b9c0708175014e473c5a0552f97ea17ec5ff85f717f10c4618884e922222fc43d78c00a27f14f489f552d832a01da89fc7cd227d54aea92890f22361b12a90c0ab239d435608183b121a9545e8848bd2a9d30c1c13b83eea9a7069490b54cd860e09dc1f6548785fe0dcc1f6527b815a155c3d8927b05ee221c48888c3290d53265d18281162952be46b86549eef1b547bb54a9a9be018aa43c4b90d361bf2a42d5bb025220ac43c4ca3850e1f148b38ca29be337c4a204efd81ea3bf2a20c2ef2b81386e07a8e1aa4df0a1c03b51938dd6077463950c3835e430a8b3c2350d2d386e0548efc99470a1c1d687c522ea542c0ce8ca30d2a19d48f44e13850e1f1434b4df1ab8a2162651c723223223e43ca91e30a26004c336864b0d2d321e17f837307dd079637981e505cd1a0633d81e50d0130c622685dd0cad105e2268416970702cc5c14c2f84320caa5fdc75b089e1a341188c870cb253942ed8619092654aa5c8c1c7041d2afe37a96468497092c923405d80ba384238cc1df24dd151e3b385468963200c24d85de861b142c38c854a80bb044c02e83e317f6048470584b1157e0c347064abf9c2e578c6f844b180e61d9c25884a3089e37c41f1854b0a0e05ac70a814d157d151e3f58ca3172112c63b384a30a8e139cadf4321a9865322186cc31185e200c256844b0936177c2eb93d50a16152a02ec05d1c26049c7058321045a0c8402e8e13024e382c6188c2f271638342589207061912c69c58e0d00364b5c2e3875d1c36165c8b3449d8eba23f21acc45b23250c86089805d1c26049c7058e17290a51041ac8e1b0b2e0c8434b8229056e2ef45dd8adf036206d405292290e3a53e2190ce17186230bc1f0851b045e481c706922906421c74258876886b308a415b83e5186230bc914956b0e3a0d6470495e91c1a570c2ef849d2db50d6615b956b07ca48a438e8c31185e146c7068321093a177c1ac5485986230bc10b821d1c12146cae183251c1a177c24e8320a883017470981271c161ccc70d872911fb0adc114956a80bb044ca208e09290a385c28d8e0d100640542e38e1508ae521c70d96bd1162461c02e863b0e521cd49038e0a80bb385c089805d043e23f47055487a882382428d8e0d1006112c2568c31185e16d42a285090a16177aa42c0e30b663374b5b84a30eb637c489284f109662274707544181c616ccb5b84a311f646fca428e170eb6386ca20801b25ea3832a42cc31185e57a470688030896381c38c85dea8af0c94aad5441889e37648148e0b1c2a086422b8591232550e66038c090f5a2f72a15c49f2d5923f670888fd1c2d508e2da95a691fb30c461794231c12146c706844b2552127c47e5423abd23834954849f0a0e32cc70a8e1b08ae16448c8d1912a6d365e2428d968ecb534c3b2849327a9503611b9405845247ca9fec61d045a1faa608d537216a432a607c8b1042e530a5f1cc0f18221eb45f153f98d124ffa9fbc2d3059e05c29c7c523271d4fb63d5852112454f963b38b90a7b70e9c1d491e8a7b30bfc18381d0a7af11149e6c3a7075208529e4d16d0cb14ef6a328e9ea75f006442a53a98852291299fc36b04254cbe8b6823506314c3e1158318a5af08d41ac523d80ee25228f7c7490eaa486a8c0c5e9145d45b63a887632435409e16d82cf04093f3e107826d2bbd3c0e05b84c29dfb0e748c08159106621e277dc395288516f6363870b0b7a1a8277cc8b329893bde27d96ba80ab109c2d6805499ab11a4446902719a93bd610e92d711d623cc85991f521960004a9b4e9d80024472748c1330a1a40c47ba81709cff42f49f64de3a54619626bfd3cb28162422676c7c10f290f5e387810686430adc05183592ae6021c04185df03fa0f5c19083868203054ca808505020132960ef8ca5040930b62ef8c2c81f703ec4074cd5911a43bc8e688b30b125c72628cc51043a08641958cd52b8533ae05d8ebc99ab0874628821906563e6c6758cd51f0a314467586b70d5210242f04ceb843a31447cd85c704320cac1928ceb19da085c2ef8f8500363a746bf8623263a3eba6bfc01b041e08dc7c8916d216d189eaef80832bf50c9631383252de13356201849b010e3e4448488b30ffa497c71595df093a523c6f18c3898a3086410b8c510bba33546bf861d041e08dc03f8e971cfe3e2a24dc087093539fe85b8ef7101d35fe00d85c719de103c87788b3298a3a5266ac61d1efe083c11b8e9319f23df224dc13d056e126c0514c51842e0864ae18c510c3a095c66a820f11460ebc6bf8319039e074c18081df05ce0ed405d8ebd2afd35fe0e9861d11461c74951820f075e335462886df243601fc8db8e1f2b223a42651c447267e406a2d3c5a71f9d0f8e6518d7f1dea0f8c10e8f0287c739fc1f18efc9def006c9d843e39afe) (ReplayFast.packedGroup 6 0x3d667d88217244e53ac40290ef100242cc00d905b270e4f2c0a09123045a5a347ac51238886448a7d8c36f042e489ca75880521de48f4b468fb0a47b08b482d5227a0b612bc10b8063203b100c81e9269116224248234d898bfa256a3fcc7f9135a06244d344af8806362c1b78f891b1210dc0918115244e413c79a921b278212bc80e522788060dbc7c48445086e10f40898115244e3cd28e8c4032815186e014861aa273453433f5099a29a26fa82dd05b042e42647fb82231a4942661b784031f2a03dc7c4505b8806411c1b78f9f1fee3494118885a9fef05541b7825707820fcc91e4f0586e2084a77fd33f03993bce00c9077088a10f47828eff213132862fd8a4293cf328419a833913cd32864ec833f146d27564ea89d9067627ea4eac335066627523fcc17f02fa28aa307c44504250dbe89c844519420dbc03887f908b63bcc73295f10c1d3bce3fc840322720dbc0388ca120b610a442d8029286a3fdc7798e7d0d122912779d3f5042e3bca7fbc40322720dbc038842913820a1452247f9880644e41b780711942416c214885b0036111421e90651cde08c477994b7218a27043fc908d050a4de2779c01b03d607340e791250b8e291c20785fd25fd381675b8ff70bf64b521b7cca120b6006c89c8445088634947028461005251ac779811303560644a3a9361100242cc85b909d046e42348f4820f06de26cc221843d1e9223e40a98583210d3bcea358ef31942381401484611a4a416c00d8445088610f400994c928ea4d8440081412166042c85b909d1e9208dc846815323d2083c84385ad0b0647440dd54c9a8d6532403f8dcd1ba23bcc00996552702420490d811d064e3d22a64d46b0026049cb2a9080a8d73bcc7028ca120b6004c9be946b08c2006c619537d88c24a1a779d4f122713816650906508b636a46d38d2520b6006c8cd885529e6517a650cee52272328403894651c0a3b6ca1d8ef29943416c65094eb24d222c44848eda9943349410e8ef11a4a08745758bd3064a111410b8213080a4df4650955aa6fb111421b937d03a5416e201905b1d9d4af600b8b36a0b7416ca64913900ea100c6c58d89208e004c06f9381013a486c15b936902aa2f4c79a811b248a018a82dd4c90806349481e904702265524001812b026e04e479a8bd3209e018c40090b3215e42dc84e92bd046e47ac82d5549880640f4ad0805ea993100c823913900e2396481e943b28ca416a9e4c445086e08cc9e45139a27234940088c9b2a8945666e88445086e101421e821725665a9487b832d04de556c0e7513980225324aa291590022246401a817500a2139426684d9126a256c4a7894d2b920bf40559138a993110c2018011087a004ca649047207a2424a4088af21663b3c44e91cd2796155c82a54c9aa8a53244ac5545880654eaa64c2570d2e14d40088919299254bc1158940aa5f374412b840517a6545ea2b932ea993006c12b894b00a253246d48edb08b6471442a94f397a6171c99754c98036004c22a8c33250e51ae2428113013d517eaf49076a817416c2f48954a7a742d48f053c1880e100c2028d891b164f529cdcc5d265e39ea971c6db0bc14b2e00d821925c6018292ac98b14220d0451b40c9815205f4064514581560bf48a286fca2f30b4c8bc522ba1664b2a8c9c59f11c7238c06551238026042c1b78110a1cb1174014814d00d24e6c91550e38a86026c2a45003846a55ca6bbc8d70cb9335e00c944498034274a05928297ff57ec9d24bf98946113c62295af20492fd69e9910a811b0a8c046955a97e3115cb5e4bed8d02447c33d4bdb8de62f6a288c5112ab52fae72c890b20792f6e3778ba097a7055410c8d24979707c499946998d321e0a332c21d0cca08fc00090e497871c5c36987b70ed52e8e2aa917d220a56d416394ce97330eac0c983ec96eb0c1c141918296831e7c384945e94970ddc3e782ff04e6592a492c6371a8e2fcc66b455f8abe58a2491c2292b35234e38e877091771b542f0474598a23d9a3a1c9f50f5a27ca38cc6bf28861bf416391388607080402d8303039900be017960e8d3f02cc1dc857102da44647fe85b88d0702a41cb8864891f11dc06788bb091d16f635f87ab0df907960f292e50faa2ffa26bc2ef0d960d4489143b181b20112188c7cb25c9079636c8bcb0dae2fac3698c010d4a1bfc38081e516820c445ed869f06620cf41a88bd316ea0e9c19783f1173205d4aa291ce86231b645e581e516820bbc36b8beb0dfe0a5c36a8bf50da63004801834728b2216443087f5220a22f42de84cf17e214843d78d7683cb1b5c5f581e517321b4c60084e917e2148426b8bed0d7a5514a7941e58dfe1c0436c8bcb0dae2fac35e81e506222f6c1d581990d060fd419882ab05da5322188c6d717d607943698c010db22f2c36a8bf505d60d1c92a41e58166135c5f684770da630042748bf10a421c0436a8bf50db22f2c35e86ab0dde216443087f510e222f449293c109162dd418887431786079438c8bf90bf62e8a188c6ff0db22f2c3698c0107560ec45ed8bd30622248a3a1c6ff0daa2fd436c8bcb0da630043a28bdb068e0c442e687428e8b1a0c19883652a2d1a7ea978bc30db22f2c14b86d517ea30043648b4105de0aac42c88610fea44143f988bd124a438c2de84cf17e21484069869f0b9a)))) (q (q (ReplayFast.packedGroup 6 0x37842dd939b0632074c2f1848306ee502c34a45bba73637842f1848306de192411a85bb0bf22a043d68695281628b22ddd39b1bc216ec2e8d0552456256a2ddd3f90c9237841b785bb15021ebc8e845bba7361c1435e93f9038a1924314836f0022004c2dd85d111ca1fd4a2b922b09ca25743d79480a8af29244fe926185d649829fcc5e3273608d42418695281607146f08a35145a16ec9fc540baab243a47ad53f9890618a4222843d0e0a1af436b85d111ca1fd49fc918b2ab21a129fcc9fb144a289c15684eb12d14f062fc895aa76f2dd41838b630d09415682a8a40a7373784201939b0c924edc2fd85fd150229fc520912509be281452982ed0d9610a426984eb006a29842478972a76f27242fc96b9139d4e6e0e78de18906378434a52ff809a02828c0c5fd148d378640691810c8a073432e864109060dbc33a8de105fe592c1b088a29bc336a42fe8a951bc22a5a8c0d18111ae19041b792dd25fe257c4ae879f12b54bfe1b7922b244d4b7633a880ca457100c0278428a44f291c524879f1499460624186949b0b100c6b585e91b0d35263a189e898bb100c7e685e91f85120e6c29227245636148c086410c8a101c6a485ef18ba0dbc32e84831b523d6494685fd25b936a66d489d0a5bb2a541a58a349b13362449f528d88063fec2f49004a45736148c086410c8a101c6a485ef24564d3a91ec42909ce014a915c36f04de09cc32e8d8aa30336142038d490bde31741b78445230248ac18c92a3041e084ca498273151628bc3d487a714de2a1c2728a42a45709f43248a2f1b162a243d78a4309ca29ba913c26f269d460622284372302089c32d51819b0a0dbc2228649041e09d4137827328aa46044e48a2d150617f43d48a7f23a329042728a6ca303100c00885f90bf627044e791598852416e2758052a0ab17e45234d8584ae31746a49055080e17bc1b78403059a0b5431b89251a5e35a46c283f1078a460282ac4371a92413c62e843d21ed413e20385ef080635acb2b8d86a03b2a345428ff78bfa27326a4cd490d1244946cd830f046207326cdc445086e44448ad86d50ca51aae16686ab22b5352621e86891b3631742018257166e10f42228689297210dc2038a85229a17cc5d4868114fa2ecc2228437080e10f49328717227531761b78445080610f462e8d491b0e1a24a5c4d49880635ac37886ef05ca1bcc221843d002617a45438a8b0f3e1e9c3bc8a89145e35e41f0836706fa35248ef4d8b9b162a227acc9e513c217f44de4f07948e3bce2fe8a4298bb08cc222843718ba14d48b6865b080a515a6f0c7a3146936a64df87ad139d362e54387ad145d33d62148c99944a291c3d68a4898bb095c2018b372791316e5498a8d0f4e28ca591cb23207e16747c04c2795222a343d68a3297d72fac5394bf992ba06ac53b4beb95221eac5464b378c6e3262453c445044e084a257ca930f462a421b7c403166e229c1b78f89095e05540908bea895f100c59b88a7095e2fae5f59046966f006c6c58d2518b62fe459b869697f30dbc67a8bd317f24fcc7cf4b37914e14d400d8c2719ea3d642028c5d06324e6c8b68b371ba1317600d85c7081e225c3ff924118ba515a62dc8a71b16349400d8cf51eb2111421b8da90cae19642e3840f112e47d43ff94eb24822f4c62e8c5b22d936a64538d8b1a4a309c73d81f11de63bc26c5cd8b1b5229126c5cda9114e309c67a84071b161a242f78a430bd242348f38e7c9b17422c8f38e7a984f362c44a8f59184e36a44ed4c2799ea362c7ac8445080e087c0aa957304963f3c6134da98806229c2144da7829a4d826c5cd25114e100c6c58e59203a4aea6c5d5e91a4933d6201903d19ea41dca2f88951a4933d61b78f951b52369c7ac8445086e101467a8bf922da515c32d48a786de229c7ca8d8b17f236a46d384051bc2545c83b4de186de362c7ac8d25043a48aa6c5c8a7080640f476d8d8b20ee578c8324d8b914e33d6201903d06de3e5421e84371b4e101c2228da919ea49948368edb2dba419267ac403207a006c7ac8445086e196c9fc85c720f24c748324c27a29a4742453c4031e0e3784767802920b611547ac8445114e413c2cc846f115e42cc96e4bf997a6309a453c403260e3c1c79a80e71b16378467a81550242416c1b784751eb2101c0098ecf1fee4e1c31c81431a4a000c40788252cc24a3445385e117f24152783cde119ea0554090950720b5378667a815506de378408d8f07024e4c1c7d34de186de416c20195071f1133d61b780131bc233d4aa08fa699eb416c1b78de108063e2467a845508ea489c1f1811d250d3786009954120b64564961845506de11d46f09227276e3d428acd05b08aa0dbc23a84030026362c25780e7244e3cd4aa0904f0b32140461c848508d9416e7ac836f22b2349482d922b80ee2502613cd251eb20dbc6138154a2b3100c8238f59088a3b948ac94eb245620028acc403208e0dbc7cf801b1dca4e1c7a48dcd1ba24564913c01301ce04c41939381243545666e6815522b2087c845505b9b9a0874a97908a984f0fcc6134fb18022004ca404f59a44e416c10b8443086e101c2028f591b4e36a476d906508b63ec483693d5232a1624b4d4fb19eb23b6c8328fb1042e489ca759269116257627accf59042e489ca75880521de416c116968d1de1) (q (ReplayFast.packedGroup 6 0x2c9e3dd8373088a263c8908a3706de11140e688d7146a309c3cf8a3917f22e424c7c445131d261e3dd8987088a0dcc5938bc3146d2c9e593836f06321ca41b98c27146a1e7c51c8f5b145e17f46d48cf50d2d2c9e2018319080e22ec1b7831908063c1459391252c2e074c8dac2790d2d44861bf933e9e0b0dcc5194eff9aee074a4c3c7bb08060dbc18c8987164e08a4201836f06322c9c2228eff08060dbc18c8b27088a3c1446b933f03a53c161b787ad0e520dcc2228c272242524a4c3c445130e1eec5e1c3190ede263e1c28f04930f261c3dd837306320dbc2018c2703e65764af38bc3131e085c201939b2c2e171c8da863aabcf2a5420381c7229a578654085f91b1557661b78a950f4e2a641b98c27088a448267ac40303fe33d2ac1c31929e3101c201958b039d44861078bf9888a59cc3918212978753c45fc498f84fe25724c3c987131e2dce18c8407080622ec89281d1152209e4ac1498f9aee44940e949878f760c64222876f0da61da438e8385042525fe2038b728f770dcc18c836f13162f0c3dd899b12fe1ebc3d4899d133e1b4c38b876892ff1eec4cd899309d2004c26d809e8f772f0c1b9898b06320dbc3d687b10f4e26744c9899f0ede1eec85183310dba1b7c4bf898f130e44844b084e713192f0e1b9898b06de110c2038403080a004caec8bc313361ec43d38993133e266429b86f121461c5c29a898f021625fc9ea921b11f21b7c4c4898706663c6475991210286258449c81b11ed92f0e1b9898b2bb20c641b78407080a1bbcaf089930f5226644cf853527aa2f0aaf0c37313165764009853709d2027aaecc36f088610dc2a4899d0a961eb426d899aabab2a34549879f152157463d28a8cab8b0dbc009809d014606cc2718beaa1bb0ddc86e55bb888a10f4ad7c3a92dd53ece13e8fb2ab4f111410755758152473aa87c57122312e16009809d09ba028a1b9c373170a484e13e84451f6709cc1074f5b880e3d6a5c2c3190d2e0dca241cd8912a90dce4ac840706e62e1413d8de10be60c647d98a85088a543caac84832425543ea2b8ff714fa444636a92e49f6709ec34b4b8586322e141438696970b1114a8783730632100c4f18e2f1f96087c7d94373888a592418c801306e62e14143828105722ea489292e50dae028a5d4cba914f90ae620384030bc20ae40e64b8586e655d422291112b0656545c2820eab2b101c16883070be64072ac1c3190d2d4446892830b22220e361c683a707e955fe1b78445041e084c5c2867506ce0c2cab54373863209ec009837b06e655fc8978a91013a0dbc27490c3151a0eb43cf8a92aaff004c1bd827b06e60dbc04e80a309c6430c1d6956aaaeb004c0d481af2aea0dcc04e5575888a004caa4809caadf09c4959553b923254eaab5d56b2ade29e43cf8a76aadf1e943d58a98aad72a5454b87a114e955261b082129c3726b44c98a171c3625c2aa0c013014154be20385f6aa2f03d478c54f3a9e62a643d48a76a9e71ebc3d18a78a9e31ebc3d88a94a09f413c54a87b114ed4a661c09298a99344341095493952e1e8c54a546b86de413c3d687a329ee2a5aa2fc36f146e28d43cf87ab147253dc515539ba7363ecc1e48f6ca7370f0c1e28f5ca65f0fbc932c36706f6084a875c1ab12b542663d58a2aa09f1eb43d78a748feb25e43d689688ce31c7486745d18e4e556c9974483874e085218cc3190ba21fd433886490c82120c37c4a4b948645344e046f9880e2a1c8a681ce8907174433886410c9214d418c8483088a10dc203843d0df217fc52586f10e2e49948b690cf03a53d6e33785ee94971904324853506de366c3d386fb209e292c7ad86949497292c0e9504f880e1bcc2f9916d1bc30b448754d9b880e2a2c8a689d28df7101c84c8a2e8df3190429a836f080e29ec37985ef0be619bc8b682d105b62a0c1f787a7145919c63fa85d10632120c1b784070806366c0f586f90bde17cc3378671244e10a437d85ff15021e7c54146fb85b60b441b78011152a2a5c3d187a1146a29d41fa81b5123119c62228407063217443fa86f90bde19c4322820e8df30dbc2018a8715121bec37c87ab148629bc273842909b213344ba803514aa123c5314d9b8fea174418c848306de366c5438d8b1512272c3cf87ab060e2a2c5379183036a25526cdc4070bde101c8a6866f139e27443cf89d28feb101c3fa914d224e5ae23fac5d10fea19243209151039d1fd6892831906de004c5448d9b15161e843fa4d9b86322a242e88445086e366c5178f770cb6328c4aa4d9ba24a0dbc00987af0feb29bc27484db014117461b7904f0632120c2038a85229a17cc16b82d105b6366c5d485d114660fd41f7916d17d606d44ac431986321fd49cd8de10632413c3fa939b1fee18a42018a7d28d616eca2f546b888a10dc0e38658a09f111421e94b9209d517e21b843d22da43da7fbcff715194e6e6cd830b14651fd618c836f273644943fa81cd28ae29f43278a91148a1ebc2728a72a8af17ec4e6539b863217446f0c5f9151917462e88a8c8feb0c3c6cd45d1877618a41b78403080a1bdc3d38c2714fa2a4c37887172ab616ee5758d6c86330dbc29a8de1273616ec18c81d322a21b7c3fa91d10ba217e43d38a8327f31bc438b921a8ba337849cd85bb063245442e851d1946a23962fc8a2c8feb) (ReplayFast.packedGroup 6 0xedc137825489bb0dbc61384070dd61bb46c58a670cde17c42b682db0f310ece1b787ad032a26dc19c839710ea441a0cac36f0362413c1dd8c27077251ac2b8944d0cea362c6a483b90ae20dbc3d6950f143e51ac33a8bbf191651344058a67032a1a7c1b787ad03ba0ce414c897905ea02ac29c43198226004c1d984dd224a0c6226ec3b3069a0dbc3d683bb080e1014613904f03623d6c6c586eb09521374262910d12f2299c50f82f5030602ac14c8393019a2064438886507ae07744db8d490cea51aa29cc83d10ea442223cc3b926410ece089836f0776004c051809f224a413c2738c9886e753cc51c8a370f4228aa0faccf51465066e0cd9125033607d4089801301460c66271809c84f31aac9fc424b95221ebc539419b83ea0dcc18c836f080611e40cd824b184e2a540f98279117629fc31889e5225e256a13cc743209d092e23c81f50496066c50f83b30026044c221810f06de100c13c90a3136e03d465793f90dbe1d0a0cdc19b08f20dbc3d683b303ea044c1b98319184e413c7ad8d8b0bf22a0445d8b8488f30ecc00981f50226110c125810f06e60c641b78407080628d423c8c27146e49540f98f5b0e561ccc3d58d8b145614e44d383b90ae21e5c35285e123a111e61b98a35033707d408980130336261a1d9c37306de0ecc51a8a390f3e28dc23c873106e60ecc23c8a3506de28e43cf8a370f2a07d4089801316c911e61b78373076628d451c879f033628da1d9c36f06e61e5400981f50226110c125810f080606c41d987a714462a4c29a8479119a20fc4dd85a50b6605aa466c407080610149ea94ff0de62a0c2fc8a8a88f3066c39843b386de06c41b9879503ea092c1d984790e87044c5c243b383ea044c18c80130ede1d0c5b2424b83ea044c1b9831906de004c1258795119a0ecc0d848cd86de0dcc125879503ea044c18c8013146a28e43cf8a3707671c743dd83b28f2b3c14466424b86e60dbc2038405221a092c3ca904f146a426451b479583ea044c18c80130f761b74051424b8e4607d4089831900260dfc47c824b06da0ecea7c80a2849707d4089837f11f2111439183b30f2a092c1b9831906de1a5c61345399422044c2218437080603d40838f2d10f2152c415812902ee14de26e896886ff110c009810f2a1e042a0d8d4930f5a1e9c54c419b86321eec0fa837306de066c23c876e83370a7c36f93f90026044c221810f088a14e451c8a110f4a28ac29b809f06fe28ac201819b23ae06c44a4419b88063c6407a8115134e066c7b64539853e1b7c9fc80130226110c08784030f4e3c145118537066e027c23c8f19107e14e44dd49878146128c398485f8de21c5c29a921a8e6307d4089801301461b741b9831906de1da45c287171e0a1cc4515483f866e545a3a1c36f03ea0dcc51a82790a6e0c643dd811300261d0c04f47bb8dbe1c741b6876a8e8709e408984430806004c0878a1f066e11e478c80f5136e14e60cd81151ed911e6222837f8702084a13cc11300263c1453a86f10e2e4cfc29a921b0dba1b7c05141f586fe14e423c837306320dbc2228407080609e42f086a50db6309c3dd8a0b152a524c17592611eb659cc42f8d8b0e8620fc0fa8b911b5107d60ee840304ba07d48c0803508511eee18c840306de14e41b98279080e178436d8c2708f21eb4aec912f12b909e61bf853908f2261c3dd837306de101c0e8914d04f21eb4af087b1080e453429e922f164d09e61bf81d303a214e423c89870f760dbc222843708062b5c29e853f070a3c1453a8717267e59cc13c939b284a427a56bc37f03a214e40e9837306320dbc8da8c2686ff14e423c89870f760dcc18c836f226a309c5b98da906fe1eb4a498f5b1b1622ec2fd8a7e9177101c2018ad686ff0dbc29c837306321eec4c38479226a2dcc8278c270806560c1bf88bb12b92dce18c840306de14e41b987bb130e11e489a8c2703e607240e295d90f5a29fc31889e4917706ac13f939a8a730c6429c96b90d9f101c20188ba8a7311e41b78445080e10140f586cf1b1a12bc29c81c50db2532229cc36f0d9e11e40f58d8d11ae261c28c87bb1dfe2dcc3d785388d9f1b3c23c898706de110c21b8403115a44943828eff0dae09e42a185b327351b3e36787bb0632101c20188bb2c2d1b3e8908eff045e0c6434b88d708f20dbc3dd8bf922423bfc5b987af130e146429cca0914e629f436792610a72133c4308a5714ca22f423b848aa2431eec2229120a26b0dbc29e83830dbe44d478255e794e64cfe3d88a8ca5c717fc4e3522f8bf229ba782cf0514f21e9c53a4f058f621ea454b4d8da2a2273267aca930f5229ca5fcc6ef130e101c20286ab27a92f0e19982aa964f29b43d88a7e8e631e9451c447986e611e4516831908062c9c51b8f0503e618c44ec8bc3146a1cc40e285ff137d1cc6516840703a245343984bc3964e261c2218437245e261c3dd80130a72449427480a0964f11e44c387bb06e614f45158a3306e628b45938a3522a25ae2593c37306de1e9451c8f5b0e6317e45174479930e0c642038403164e4b8c1b9831906de101c20184791176309a23cc37306320dbc51b840303e61cc439a8519088610dc20385e111ce1b8c36a8a270a8627ec51a85890f3e363443088bd0b4a122c006807f08f211dc2b14b2786322c9c11786971e09))) (q (q (ReplayFast.packedGroup 6 0x44009899303525202156c2ad11f1076e1d382ff06c20fba0ccc1b10292111451a8a97075a066417f81db190e55241f741db829228d41b783cb05da2faa0ccc149146a066418483cb0292571451a41999416052451a819906a20c5a0ccc149146a282c17681db033251044bc431793360c260d4895a83330dbc5f58a75029228d40d88a97075a05d41848199034a0fbc4db899b0a4a0ab450f839d01ea5212156c4450559076e1b78149146a06c454b82ed17d60eb4222885910e2076c4bc8309033206941f789b713360f5c50f82ad8e460d8cb39820e83b706c454b81db015202ac4db8c8b14cd076e0a48a35141605d44ad81a909ae266a0d8c14906de1dd40d8956b2baa0ab43cf8a35062e076c176c1b512b5076e1b7879f0796076c1d3801307e60fd41b2927283b70dbc3cf8a0b0e121ba422284430026287c1cf83cb07e6183c1bc899b021e076c4e7830716c608520edd179067a1b2c17681db13e6076425783f5075626dc0838b0510e912be14b82cf061225e4ae0885918e612bc43241db85da0cf414b83a92a5e2d8c543830903b625e4ae0885910e2219408384af815626dc533856f02d90c5e0d8814906de0ab43cf8a350eea5754ab5844505fe0c5c5b1837304290f2e143895a86e70bfc1d3836107e10c5e17f836f0f3e11140ba81a1036606b44db8979133602a418b8a1f074e0d847d983ee862f1c241a0810701ea3bf443c85611056299c0948527098a2962156c36f03621dd4ab58149002628dc18b83cb09ce0ab40d6809e855b0dbc0d887752baa55ac0a48a37055a12bc1ba837322ed12be257836f03621dd40a48a37055a0bfcab583cb062e110c21b843d0026152c2dc84cd0b0e0eaca6383611bc912be1b781b10eea57540a48a3706e645e21e5c36f03621dd491343b786c22e7a1cdc013013d0c5e0d88149146e0dbc3ba95d5062e0dce143895c862f1dd41b781b12baa14d40a48a37055a1b9418c956b05fe0c5c1fa4319888a110c16f83a717250c5e0da895c855b0ab452d81b106de1dd4ab584d9244d0ab65068317055a2a240d88a950bfa274218bc149146e0dbc0d887752baa14d4ab58445088610141838283062e1a5c1fa83f305be0e9c2e8431782ea06840d989b92aea25ea156c1b1029228dc1b787752baa55ac20385f312ba0b6c1688287036a0fd20d8c36f03620e6c54887a114e506c600981b109d6137c89280a0836329241e5853503621dd41b787a1055a29b426d831909d2136caa042ad8e120dbc3d086e903361b1c18b84eb09ca137c4b884d3224a294452f82ad14050c5e1b787a1062e28fc26d8a3a862f1c241b787a10dd20c5c51f43198dde1114221801309d21b6490d8727074e3c9c04f431783361b1c2749125099e25ac4fe8a3d055b11dc125c2970b92534415641b18eea05241b7837309ca28920a4c36f077605243ba87a306e60c640d8414984960dbc1dd8c990292092c54a836f0776309c54c8f5b1b1617f46d4922b12b9092e0a4824b07962a42125c14906de0c5c18c824a862f052418b8a7706331394524431782922a647ad8a890dd64494506829705d6292418b870509a613ac3528a6912f62f14055818913ea54a41ca81dd21710c5e54085fb13a105261b787af0632052418b84af29e6092cb3986a50e0a0eda257c3170632052426d84af07361394a978a4d099e59cc35287070e4613a438289c1147629044b58a3d1426290c17981db0d9202ac376847705320e4ca8644af86de101c20288d70daa449c27483cb095e295c4e68977150a133c88686c905e61bac0ed8a65143a02ac14c83930672219442c82ab0767449450443178632052418b83b309ba17c42728a4c8be3111421e94f709ca17c489383cb0cfd17c652289c1148219bc65044dd89ca293423c86a50e090ece1b787af080e53cc4f78c8b072a297c37683b3224a1c148a68a030dae29bc14b82eb14a2077451f84eb12e202aca9943b386de092c1db94f2862f0c640a4836f0f5e0c5ca79824b13de26b41d983b7876e29b41e5c3971aed0ede4e38f5b0bf629ba1d9c39506de1ebc20391250e0a453450186d714de0a5c1758a510dd6077451f84eb076625c218bc3190292101c2728317224a453427489eb1352290c4fe896b0dd6077417580a926dd0ecea2c80a921750c5e18c83b3062e085c0a48d7709ca13a489284db076e29344e08f5b19410ede52989af12e628140be9574876705241cdc4e514890c5e18c814909ca263418c814909ca0c5c4ed863112950e5e32286ce862f0c640a484e50356252a121c4071495069e419884c82930dbc3d683bb1336309c82781b10292287c3919673032a2794875863112b506562229570829306541b783bb0f5a1c3c19c83b30fea05241758095141505261b7869f209e0a641dd81b109ba26dc1cb81492b7215b453380ad062e21d41db883c82931a7c82781a7053226dc1cb83bb184e101c6a4895b0c62279412d839b10ea21dc439884b110a0f2c0a481d703ba17c46c54149907a0524121469fa09e069c4db839703620eec613865f0cde19d46c58d4903ba256c31889e504b60e6c42382448c6309fc03b43b385320eec1b787ad209e06c426e8195136e0e5c61382f501520ecc41e8539876e19bc33a8d8b03ba35221dbc1d706de309c20385f11b1607740ed8d491b52) (ReplayFast.packedGroup 6 0x252c2b8c4030ae114e600880130a7115c602884288adf257c05684030f7e1f0c4a5842900a200d4008801312b62524a40893505ee16f448a856d8fe6032a29cc9492902062449a45378f8a257a293c149080a02fc26185ab2b9505260a480ad146d06c605681b11531135eaa281ff09ad1376222970a89af135c4ad848daa8a004424644d792ba02b44ac84af8dee101c34585ef0905123682d805688f3155c53543f187260ce41e6424f9852093a18cc3ad06310f9e3d08ba287b704eca1143d9832244a21ebc28716d90f2e3788b528767109c7b5434f86960d3a1bfc01b081d011e3d0804686e70e1489f4351832644ca1a0c22b1a190cfe1858b5a862f09b469543119a8e2cda184c6d306210bb61d691028597352c61b40ad8e5202b2156c29f236d0aae00c94ec84ef118475d42698a125042127c07107cd092e227972e8367113cb9541ad88b258ea0ccc22b1f4905de1fe963681b7331c06d41299ba6093a083c407229903d64ae80ad815a0dbc09480f517d6041c1438198820f05dc1b7812901ea2facab580ad020e11141f981ad2afe4eec10941ad86de04a407a81998022004c4ad87ab290105de056836f025203d4ab583ad17d6041c009827d17b2321c939918281eb06b42738177015a041c0d88013033209a41f980f506e60d9404e40f58362041c056824b033225f40bb82690c1e0fcc0a08bd906c6448c4cf80f5144506661258141035a05dc056810703320fcc0d98bd924de0d8c8918935128e03d449c41b3820e02b40bb81ad033206ccad3419996ea100c0088198849706b40bb80ad020e100c008824b04ee2dd40cc837f07e606cc1b28c1484ef05dc05681b104d206c4083807712bd092e0bb80ad020e06c412589bb075609a48bc816884d30a1c4af424b835a05dc0568107080600445ba8199055a06cc60a4199850e06620bbc1ad015a041c0d88a93075a092c50483731e4e28744cc837f09ce25dc07a89b50ae2304a07ac17701ea0f8a125c1ad0496139c4bb424b84d206b41b781b11526133453282770de2066c12b8d47015a041c1d682ab07e24f2419886bf0dce101c20180ab288221644309105117a136452b8477120212342a7872d16c2092c35285e114f90aae0949595015909de05681b102522a4c1d681072b2a0fd2134c0ad036204a454983ad020e09a41fa82d1060e101c7fb85f3150d09a6094895b04d202b40f2c44503c909a609480ad04d209c44ad4269825202b40d88a93075a041c1fa84070cf22a1c1838ff683cb09ec10741ad948a04a4056810706de06b45ba9226835b04a40d689c11eb63c1a0d9d18305a219d499841ad8252489c1b741298252291427584df02520ecc1529540825302b408381b1002604a415281ad03ca068627581a0835b0c2c8c18b75050e252c1438403002245620ccc053085104a6056830b025206c48928a0e825302b40838b63088a0eb48c1924707e102b60a480ad033204a40098a250343137c05040ad829228d41b78107036228e409489fb0d960bc43d58a2b015a4464508833d034232620d2c15307c5068626685b91452146426c8a2705560586a8988bd10c102b60a4836f146a1eac515812913f60bc43658297036228e42a7856d0ae228a44d380ad02c2284419e8c99034a24040d041a5829228d417887f11181068626c8a2682c302b40a48a350dce0dbc61381b11472101c2028723221a4eecb39866f1a92362c1d081dd059623142fc8901145a1b845134129a24a05241b781b11472309c51a8f5b1b1647440e485fd1b51041e08391250292041c094819902ea05820ccc4eb144905864fd896902c2289c51284d32a4228a20b0c4df144904a60838129035a136c00981b3013d04a608381b10886101421e812905ba0b541d683ab074e0c641ec8a79144626ec2c186d90986283c535833d1e4104a6094810706160fbc0b081990252459a0ccc1070252111410981db1dfd0586094810706160fbc222816104260d9422295492b890586094810706160fbc1bc8c872b8904a609481b124262a4c1ed810706160044009816119da1e640cc91d9221d0666221843d02c615fa0b0c445239209a410a81298362484c54983e10886100c008801311f244649dd81612392042c13d8277034a014c9d4410786de04a408382ed03321eac0d881a11f610bb614381b517d5067e0cf89830682275a0cfc353067e2622083c12906de06643d581b10292101c2018c27147228ac083945f08f219bc34486a51b1617844724107829206641b787ab1456041c0d88149033e28e2094c36f03321eac0d8814905da28e45158129033f16b488c412986de06643d5814905da28ac094819f129104a60a482ed06de06643d58a2b020f05d408381ab1291041e0a489a714221c3c1b787ab1456262c92a810701ea21d443c882b0252149c5138537073a0a640d8814914720dbc613853929e90bb61b781990f5605d40d884430022004c1768113034255ac5f59481075a328c0ce90c313ba26b4085897106a60ab450b82990e1e0e741eb8e1b10ea153ca7a9631289a19d453781dd13dd06861b787ab05da044c0ba8443002606840da81b30216256449e895f126a0c241568946861302a41d6895905321c3c1a0839d020e3bf443a854f29ea58c4a26867512aa07744a142ed85da06b40da893885db)) (q (ReplayFast.packedGroup 6 0x257c37a86ef129e218c4ad44dd81ba07043a587570ebe13721c2c1c101ba110c21b89390a8a1b741c2836f0ebe1d2c2578945068a137640f853512b10d0e1a189d6895f03740e0874b0eae101c202829f0d7612bc25194d8895f110c21b8095117d0e9e52c8a550bf2294a0e0c0dd03820e9c369838506de1f1c4ac43a780260044a4082831292095c06e895b0f620dbc1d38945053e1b7c9fc87e309ba12ba1d3c2831292256c17b87b101ba549448b912b183223d449e894721aa24e40c3834507a10c6e46982128383256429b836f0636070406e84070f8e1ee442c866f229a1d641d346c3812e549437e86c313fd0e9e14180dd0886101421e83a721aa06fc2c180971e06256c4af893d129a1b144a743a78022004ca40895b12be251c1d38945124e54923acc1c912b6254c2fc89548d8b0bdc431466f8636100c008953a8a6f0a0c29b89491016254229cd5e7146514de06e86d307090c6e29b831b070b20fc4a8431b86de0c6c06e89590f8e256a18dc53703820a0c06e84450dee19bc1b7853919c64fe43f1898f027e1d641c280f113ba28ac53c86490732234c3b88a170e0e085418d952f10ea29bc42e86c50bf2280c0e58a6c870b14dc337836f0a72338c06e87591282070409f80f10a6e19bc1b7853919c60a0c37b80dd27f21f8c1c284430c92234c3b895510e0e2134439894707260c6a426c2f71256243ca7d884d14460e643c1854f0aaa1aac50a484d910a24ac1c983cf066621341d38ce0909b283c04d8a5c870b03749fc836f0506110c51c8385027e03c43ac89d90c92234c3b8955114221c1c1cf831b10e624ac670854f0d561dd23accc5119a232048f7821f1ecd0e1614180dd080e10141c2874d13b23144668466f8dee0a0c06e8795109a4fe43d887588a7307041418539012e02544a889490f3a037417b8181129a2514a7d893d0d86243c86a911b1786251a29bc0dd0da614dc4ad895106de0a0c3d889488a6f14dc06e86df128914de06e86d312b61e7435e82f08383004c337938110be0a0c33785390382338c06e8443087a4fe44a8893912be14dc1d391db19d114de20384050e9a14dc35d485f92a219bc009809f06de037436e883e90b30a0c4a4484d850603743ca93f90a6a29ca3acc535146519be33782830022004c4a489392902061c3ac8cc119c51d66009801129021d6441f836f0506252449c818701ba110c2038405087a1d349fc91db12be0e9c0718ce8907f0a0c4a480dd0f52256442f895e8eb30a0c4a480dd0eb21b4c1b7880b8f62256a337c28301ba110c00880130cde03c42959369129224e4a408187101625141758345103e1af436e938f1299207e0098011290203742218407080a10f49fc86bb12be476c1d3800c9017004c008948101ba110c2038405087a026436f894d27f21aec291895f23b60e9c6ea466f81c619ba3baca290aaa28e207ac0f513a519be78f89388ae3004c93a45378886004c38e874b021e3c7a26bd5d114e5123636993f88907101c202901d17521bcc17686db103d0bb620387430bdd0a0e14180dd09060bb4246895889ab1b4c4ad448d81ba1c5c37881eb080e101429a866f0d7625543698d888907257c241848d12a20a0c0f58403002248f44a5448d86de03743d2830912b5120e06e87cf12b10e9e4058774850724fc1d3895901ba0a0c3e78694874f24fc06e8445080e0e9c8a687cf24ca502a1d3c93f0e8656ec1d3830701ba11143de932e874f1114203843d050609ac89c40f5907e15644d040ef85c60b5c8f740dd8a6e24fc4ac85372a8a0044029805709ce13ac07a80dd0fbe3d6c24140dd8a6e0044aa2805300ae135406e80ef01da13ac273895d01ea1e744ac84d70f8a01142b8884d091a110c21e857d05f61bf4486890f10e2235442c83a714020f9c5074859888610f42be8a5f14f224bc4d683ab17060fb4078833118962d0450b810313250e9e98993ed10b228544c883a706ca534a42cd1052b9e0f9c4dd8a23133e040c5c1484d8a6e0044aa2805300ae13844a6484b94fe17f453d4847938e17ec536483f8a9e155435589c4906727d4a978a889057273c2fc89c89017153c2aa86ab129d1fd622284370ca6072c32c47f18036483a15cc37905711236246895a8573111421b865905711dd62ac893c8e871114008843d00261a045ac867a891b14dc24647318dde1bc43ee472d951a29948a289768e572a3454285f914f91a6e20385f28a6f256429b895c897302ac40c8821220a245c25c869b0cf11b5e169952285e30bc489895248d57101405f84c28d3f101c20186bd0d7e1b1c2f08a7e8cf30bf437e45f185fa0bd451a45718d961afc5054537815a1e7400880130a6e1dd42f8894b0ae205d42db87df09be134ca40894d129e155429083e711b2167a2b8c94b0ae217c429b8775015a110c21b8011087a004c33c87df290214e426f84d30a8625344a7857d0a4215547d04679929615c449a8403085200d4056879d0fa613344ad894f0cc71afc8a2460f875e228a2f8c94b015a1f643ea83070a6e1c243ce8407229a14d426b84030022004c2148571006a25544ad9481126a0bf42de890d122a45f43f980470ba224f44a183ab0e8e253c2aa916119c205d40c2894707da0d9449c45d18cc6519a2b7c1df266114de0568537015a15bc4af87c30a72) (ReplayFast.packedGroup 6 0xc621a2c8bb03990c5e4e18a2704ba27b2160c01100260edc0e641c1859a0b540e042a98db612ba14cc23f0507006c976424389ae2a4a0cbc6c12289061e29c87e306dd040e0d483ec816702cc53c8479137502ce05989ad0aaa26aa059c5590ac2297a053c407080a0a0a04bc25b22ba0aa204ac6db27f1016602c8a3f014e28945228097032e291c3d882f706de025418b87b9149202cc0818887122216f2081c01100260fc41e88c1914260cc41a689a90e460cbc54f40b39492289452382f70f6200440098175030e060454f89a9077202cc2de891722560fc4509810302d102565128a3f032e291c3d8836f05ee004400987df0486061c0c08189153e26a44b5809521aa27f43618a13227a23d2121ca4d073228fc52387b106de0bdc29a80dd080e100c20283d3110e2444a7d8a3b0dba090c16086f523de1d3464082850bc20a62160c88322fa221c4888a47147a155434c86fc848713141214197944a026452687a907320e7c1b787c714920e141a583471262276c4fe912b038a0b044e082f307a5026629a8098812f291429a80a700b20d1404b80998f7e12340a4409780b2029c5228345144a28fc52387b105ee0dbc3dc8a49062e0d242de891722560f3404b89a928960d1c04c89fc812f016451f80a7144a29141a28a470f620dbc3dc8a49062e0d2417b85bd079a245446f890f11aa1afc06e8443086e0fe40088013032e025c2a48a9f0a4a0d343a085a30b3e3e34385870d08ae502448443cd8022004c0c38097153d0d265238a49144a0bdc51f87b114761484a7d891511be0d240c089a90a4e13b21a4ca3f080a167c2a79514862f13dc5128a3f148e1ec41b787b91492101c2028317068e0ce44fe8a130dca443218bca3f148e28943d8836f0f72292435f896b0cf2245c895818905ee0374203840524863bec1e789a913d60e4c8d68a13062e44343708298868b14d45128a3f080e100c52687a907320dbc1e68a470fbe0bdc1a2834912d613dc0c486dd079e221c55f891123de19e436085e114810d2651f8a4d0f520dbc06e8443080e1014008843d00260d2451d809709962a7c2be8a3d030e155493d800d13521d340cb8ce886930bdc1cc87a90022004ca7d927d121a245c54f912b289e06044d490d51a52284a1a2ca3f149a0f3452382f70f5214d42218405087a090c2628a3b29f624348828345012a27f41998a1321aa160c4d48913092228f21a2c331088610dc0088013153e15141a28349066e27f44ed8a130dbe192446944c58022004c04b8099153e0d144fe4243880e1014008801309ee1b7455f86bb0e3a284c199833704850f363d4836f0f8e29241cf834b068e0ce44ed89fd142607144e0825d040e27aa1cfc7a906de1f1c5248385126244ac49588d50e1242a451d83cd28a206241cf43cd85ea0e7e271896a870b3514023854f0aaa26a43558a3c85830044009818703122a7c04a896a848727f404d8a9e814f016406e80a7016e090c1d687bd2186291429a93f90dba1b4c27b4243814e016451f8a4d148a1f3c1b787a50612291a0f2c0dd07ca01da05bc0dd04e202da053ca49015a029c3e28a44816f079406e40a7949202b402c80a71382090c05b8a428487090c52480ad0582293451f8a3d0aaa292438480ad0f3a291c3ed82fb2a5e16f44f5890d07465b42121ca49149a1c24056879d147e090c52182c1148e1f6c17d952f0b7a27ac48683a322fa1e0c023854f0d5626a2160c7d505d9090e52480ad016f46043ea8a44814f29245268709015a1e7402c8a3f03d60c1c52285350faa090c52386bf014e02dc486917d0ba2011c4f58747135102dea92867913fa25ac05b8044814f291c35f80ad0f3a28f42aa80a7125a244446185bd2a4a19e416089fd12d6533c04c8a3a814f1c24056879d01ba1744053952713d626a432f8316866b09b4959405980b229120e0cd4704ae0fd2053c3a50ac256d202cc0a71382016452382fb03821e743ec87cd0f8628945248a4d07321afc37e8917225642c452083cd070907060538059148e02b452481c10533291c4e085ff148101664e080dd0a6a101c20280110dde1f4c27484cf015a25ac02c8a3d14920be405586ed0da64fe435d8a4d0e0e1c745098299073e1314512833504ea09fc4f589db03b256b48534335815a29243778535080e101436986bb0e3a284c34b864922da276c12f83351901131606e8287036a01ea053c0a7148e1f4c45680ad1491029e0f582430dee029c0568a4903824152053c1eb04860374202879d0fb21f343e185ab144a292452682f70d7e1c241cc86fd121a45f46a287810ba2197c4f583171352158451e84d1098a130c4b58a3b014e05f489b43cd8382292405687d9144a09744f5952f1de50e161e6834b068e276c0e589fc8383037429a87cd0db60dbc9fc8a4d0f4e289414381b500ed03764a581c109ca139c06e8537070a1b6c4a9438590b225641c2836f01ba101c20184d50f4e3ed453f44d592b214d406e93f909aa2a0a29bc407080600442148053229a4f044aa44dd946a474451685ff0df513564ac80dd095f101c7dc4385838203743e6895885070a7c36f86ba83830a0c4a48011002652040e080dd107e1ec426a41c1838203741c2853f129a101c202836f0eae1d2c257894505d6137419989470542435488686bb127a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x152413d957307d90bf602c8351008a0bf404d81d085fb06bc0d880ad01ea1f543e2804500b2037427084030852131c2218095086e1524937827b888610f42be80350f3a03740098175033a0f94059810b246e26444cd896105fa12e48b040f580b20c6407a8045035e016406e8337035202540d880ad06321f6c1d6833f04f60de4a6683ed05a2447c80e433f888a10dc20384030cb2239a19bc045035e01642708095036202b418c87db088a101c2028013066e1b84886809d0396084a19bc05901ea0c6626f80448363011404a81b1152a079626f8058836302540d7804500b206c41a889d103ca0c6418dc5ff15010c6606e8351050e110c2038403087a239c32286e108520d2426392492ae6073404d83ef07da26743e2819d136615f4059923683cb011422181af012a10dc2a4809b00b206c41a889d1080e100c25085ff1502178432281cc8363025454841af808a136402c410f89e23eb43554045821e03740d88e1301ba1114ab78045035e043c1d680110026462c1f682d1060e0f42022c4450026079406c80452c92028a16ec1df0cfd06c604a82d5036206be06e81a9002606bc04f42d581ba111421b828704f619620d8c05906a2043c19f809503621f147ad80ad13a22a542fe8a888363043c19f83ad012a111421b86530cb2521c2038013203a17cc16883ed0572028a087c09501ba06c408787d70fb2016491582ed2039090e00980a103ca48b2087c05901ba100c08781f5809a10a2087c0dd0026043c04a81f501ba06c43ed82870886101421e80130142027c0f282ff17320fb42c182dd293107d604a8013030f02840d887d50dde0374222844300260a7c36c921b0e4e0d8404f81a9030d079600991d2830f0c2c06e80132c12028436c87f512fe0c641f6828104f6073a087c1a9013d03d6203872b229a2ea205bc04f0502081204ac0dd0806004c02c8095063602dc07a836f0f2a137c214912525fd03d605b831b012a016407a8187130a123408791ef09be18fa087c31b012a02dc07a818700b20374246804f0da6043c221843d12fe073c269857d10b601dc0c880b303c90706150871d07f103d602c848d0636043c04a80dd088a110c21e80f50b06064486a8631042503d602c831b07e20aa43e38351012a1014008801303ea070426182e116b2090c07a8279909617fc2fd8a86848729b49718a748383016406e804d06a2043c18d81c109e107d602c83f1055201641a8810f039e0796089821703ca241c84141e58036541c8e28ed48383101c201809b11ce074205bc10f01ba06a405b8076832f0fb417f81cc822f385c7388e2b12663802087c31b012a0374222810f03ea061cab7831b012a043c0fa8187088a4f3418d8095021e07d40c3811703ca09e42b883ec822f043c18d809500b2004c1b7824309be13ac04f410f8382025406e843d0a6a043c36987c707f2456c347869705a209d4310410f84f20c6c04a80dd021e0dbc9378794821f14d40e082790636025402c80dd0886101c202843d00261e743e782d50e9a123401a804d08f21b7c05384af0e3a1d2c087809f098e15f40cb816b022e02cc2e684dd001a0cdc50c42d580b21a8c257837305aa1d7c221831b087a476c16f82e50dea09e404a840300260db4087816d01662dda1b9c6a306361ab40e08771094646fa16ac35103a1070602c83f1038107d602c80dd0806004c21484df009a027a0e0c2790636025416a837306de07041db81f486e71bbc13c84430eb61d743e591ef1a8e14ac6718475073e2d9c03f42d584f20c6c04a818704860dbc3ad875d05aa0dcc8f78b7b13310dce1668d4704ae0fb2169c48d00b109e618d809500b203741b9836f04f206bc275879484f3016420184290636016404a837309060b4c0dd836f01ba013c1848243095e09e40e742d386de0374221843d002606740fa87950a6a456c1fc84d305a60b3c38e857d021e05ca241c31b012a0dcc1b780dd088610f43698795033a160c06e831b012a0dbc36982430f2a0a1c36e840509e2130c16982dd07de1d8c34b437380b20d44a84805901ba1234026801300b20dcc263809e86e70c6c1b987c709e20dcc02c84af090a0d440e78217297d065e4b0899b1322065c4ca43f186a2192432081ce86e701641b980dd080601c4214437380b2037403a804f009a025417680590026407426f809e8637016424884e506360dcc3e68383838a072c5d4437380b2139418d84d909ce025406e801306de027c0d5837307e2316a1a8d22b01b90c6e009831b00b2139c26c809e86370d443e487cd09221b7c29e8383088a0c6c14f8445086e195c0e4848286a3124429e80dd03560e0c02c8095088610f41b785b90ede1394266858706a2316c320922b039d13162ff8a8284bf28d412f89ce89230164273801309b20282246c403085111e602c80dd0026013404e43f98dde1b4c90d43f186f6542a1a1c9d514220d0c4fc409581ba111404a87b928aa083c13cc649225d025602c80dd245609e41e9809517510f4e008801305ae14d41e8cb59203909e636987b704f10f3e221843d0f1215f21e6c6cb24c2530439f41c18c520dbc2218d4703822bac671852b19720f2408a898a876f1bbc3698407080a1aec38e916d114e0fca1cfd26d00fd0e1606e827f050a1a341a242d585be0b548f7434985aa) (q (ReplayFast.packedGroup 6 0x1afc06e825f13c209fc02c835113960bec3ce8407080606a41eb86fd121a45f402389b107563ef412188e727b1097605b827901ba043c12f89e104fe01641a889cb145e09744f882a90cea1a42154c0b7145e2a245438059008a066c54587df0732139c4ba82a903060d34a2142a980b2139c4ba80dd13c209fc0228403132e06aca9689b102fa3dfcad18f7c84f3043c05b805906a2272c154827884bf01641a8821729e1043e12f810f068a2ea2166c3e50fc9097e1c1804503361e74546952b1411040e48492f727e502de05b804508060b340f9810304be3fdc0e389e2816f097c08185e300b202dc1a886451eb102de12f80b7038e3fda17ec0590026028c270809c85a7111421b86dd0dc2194a166c05901ba101c20180130c52097c21488bb11ce4bfa160c9d104ba28da13dc9d304ba28e2081c10304bf178c02c827906a220aa081c217008a066c2228437020607ac13d82cd05a61964a6d838518ba097c2228437042e1964022819b0f8a536c1c28c5d1b0a0b0410c928c85a7040c0f582a91fed0b362fe8102850b01140cd875d080634bc69991ee8207085c02c804503361e7406e840304f602dc29a835105520e14343842913a2273c6c2804d0d7e259433c890f11aa18a410b804503361e7406e8405039a556c383873f06620d2c1a989bf13024f5c17f8102816f01140cd8445086e101c2018405087a3fdc32c86db0eba072405b94b90e8647bc3de910d068634ba05bc04503361d74077805901ba361494691ef05420b3405b834284f7085c0f2c05901ba48ac1a241d78456196a0d8c285039d06be090821f00c505264e789f304ba28d207ac1231b4d026e00983ed290e0de404e4099808a066c3c38742808b037402282d3009e016204ac26d2341011604d809900b201142728ba8808b0254022814901321cc404d84070fca1f8437f80cf0be617bc16b87872435033e53e94571509026606781e501ea02640099224823f0d3491f4099812a11142218045019e026429a86ef0292016437f921b0e4e1f4c21e84d30afa1e740d8811f05fa29e453b8a5f125e26b208fc095008a052420380cf01321f4c07a844300b210f4269857d088a14d437786ff24361c9c0d8827b023e17bc34585f303ae17dc05981af021e1e7452e89c3144e293c18b89ed0dd20bcc0558d1321f90bf604a80450292101c06780990fa603d422184370a86100c02c8429087a134c2be84450a6a1bbc37f921b0e4e06c413d811f0bde1a2c32f85f7016606bc3838035021e1e7417e877f14722a644e989f70a4209747f342fd925a2074065411f93622a245458a55023e29ba13dc09500b2100c06784d3008a05243e98099088610dc214843d0afa111429a86ef0dfe486c39381b10166004c00880f5018a030c0d78707006a1c0c087809b0f3a178c13d865b040e07a41738391019620648be91050f0629745358a792b9e26ea13dc0dd0806025402c8429035e004c00880cf09a603d4062804502921f4c2218099087a15f422285350dde1bfc90d87270362030c05982fd00e2178c381827b0d210bf62f18095008a052406787d30886026421e805909a615f438186ef0a6a11147c785e91f5609eea73868483630f6406e41af812a11142218045019e026429a86ef0292016437f921b0e4e1f4c21e84d30afa03d40ba91290ff1043e1a8805881eb02540228149019e1f4c04c809b0f3a016427584d309be25ec4b8897d12e625bc4b686c90a420f9c384891d0b9a1cf2067c09b01ba100c02c8351085201340d880450136137402c8351019e011404a81490fbe3d6c04d80f50312211c53740f5821e016404d80f5098e0e9a07ac0450be201642018429006a037402681af012a05243ef82fd01ea09ec48a8a5f0fe6458217ec09b05f909ee04a804502921e7407a8719122a0cc419c834d0fe64584a348a15132226ac391832e835f026c04a81ae821f016406e840308520134022809502921f7c242810f006a026c3ce827b0ff215b448a95c905fb09e44e7427b80b203742018429009a026c0d840cf80b203742018429009a0d4404d80cf036325e44b985ff12c9033e02c809506a2026c06781af93a20c6c54a40cf80b213641a8809b019e294c52c85ff1385033e02285f101ba01641a88403085200d4026809502921f0c26c84cd035e026c3ce81b1146a29fc54b8a670736033c38480dd103623549d989e504fe54b20d8c05906a2133404d81b1138a17fc53041b180b2100c21486c9012a01140a480350f3a45120d7c09b035e06c402285f1012a05243ce80a904f605f40688821122e0bf452c8a95152e24bc53342fd812a01140a4879d2b9203d452d427b812a01140a4879d144e28a451b892f147106c64d789b70bfe26820d7c095008a05243ce896d12f225a44be896f0d8a258a0cfc019155d02b622c845b1d7d026e2e380ad00b203742018429009a026c1cd40ad82264b5204dc403080e239c37084850b8e0254022814901ba101402c922b09b2137c3ef87e507a61bc488686870c8a486c0e6878911c2026c05640f5812a01140a4879d0d7e19e437e82f712d102b604a80450716102c87788b308e201fc0cf89e71441011604a80dd088610dc2038403008a06bc0d880ad01ea0a1c3ea87c500b20d4427082fd0dc2239c2148349098e19140e682ff0136) (ReplayFast.packedGroup 6 0x5e459c41198f461e9c597410f870253f2083c02908c20464001938681df49fc0d640dd8a1a1c6a069c0112776323c88c40d1ac960852067c0111fb502de19a92aa81671154a1b40a78daa129420d409b8182447c5d04099822a4ca431c409580b204547884059a33a0f8a026c03103d1011e1918214808b08541b4820e80270d1c1e64011808a066c02c801100260d4427287c70f7e137c04a839701660732009c0130d7a0134314897f008e29f204ac013012a2a043668a5a812b004c36486c714a5013600986bd00221bbc02c80450336100c2dd921b008e29f44bf874909be2a443648a56808f004c00880590d9a137c52b4013802201140cd804700261f2c3e38a328027004402c80450336004c02680950f82137c0c34095808e28dc04a80110dde0164022819b088610dc2038403080a137c27286ff09a6150c5138a2b0fc228a423b8521221a1bb424590351ae635c450888b924361c3c3fb80990bce17bc517409580220164022819b088610dc201843d09ca1f543df8a2b146e137c2698543144e1dd42be85212091013600884eb00b1011e02c804705e60bd41a8801100b213ac4b24047808e00440e0805901ba111404a804f00990256008804503361edc3e382ed0776033c00886d303821bbc022819b12fe1d24142864f014e0d0a023c0110dde0164022819b088a110c21b8403008e0a7c36c921b012a13943df872709be150c04d81f3261e0e5c059c443087a004402c84d30afa137c2758445053e1bbc36c921b0e4e011406e84030026027c107823707b202cc81b904119f23b2204dc011008a066c3df844300b2139421e84d30afa13ac26f80dd06a20a7c37786d92436111420180130c521b3c04d868b039e085c1b48207013e1a1408985e3065a097461c8823032202cca549040813703742228e430d210256023829f00221bbc36c921b0e0e0eec02c80450336101c20284e509a61f841e78099221a016400884df09ca134c04a86ed080e17bc22184370a860114201809b209a40ec6c19053096a12dc05b858b208902de5378a170bda179c85f409b80b2004426f84e509a6025437684070bde110c21b854309d601142018a850bd217942f58d67206e40d404d8a1712e229441c980ab2c39026e02284030b1640ca04ac4070bde110c21b8543008a100c5348a4f14be298c29090350bd24132026c0950429011e02c801100260682008c059016e026c00880450336034c3ee84cd0806013421b8445008e194c06886f30b821e1c90d86bd09ce10a401a879d0e59034e0268047008a066c20386870bdd02de026809b002201140cd87e51eb61f7a026c09b002202dc02c804503361e7406e8403150e2a2451786bf05ee034c53784290dfa00d4026891512ea1fcc0c4946922c226c42938a6281a702dc5438011145e0bdc022819b0f3a026c54486bf00b2133453186fd121e451c90184d914a903460238629008a100c2dd409b8022011c05b8285013628bc068829f0542281c1998a1a81a302dc04d80d114de011c022819b0eaa110c201843d23de4fe437a91db1516298c2aa8d7881a302dc04d804503361f34542409b808e01140cd80ef0d3500460238045033600443e780ef0136041c88f8ba8813701140cd80110f9e02dc5424011808e01140cd8445086e026c3e286590ca600440e3901c8023026c21b8445008e01140cd87c50ca61fd41d686f105aa101c0088013020e17bc5ac878705ae486c16982fd01ba06a415c94d30485026e02c80dd080607d402380b7008a066c3ce840701a21fd434387d90bde026c5438a8912ea295453786bf0cf2452406940d1aa82026e02380b700b201140cd879d080e100c214803509b2131c3ed86870bde2a1c54489750cc6298a023c05901ba101c2018013085201340ca80470396239c050404780b20d440e8810f008e1bcc04d952f088a487c053409b816e043c02c8351008a011c0cd84070bde1a2c12e809b01a20b0441940d181a202dc087805906a20114023819b080e17bc345825d0cbe3d6ca97879d0d3e052449689110dfa0bdc26e4149808a066c3ce814913ee27a41cc945a829301140cd879d04f61c24a3340d1816e043c02c8351008a011c0cd84070bde1a2c12e952f0291026e0ca805901ba100c08780470852013401a801300222d6416d82d1008a066c20385ef0d16197c7ad952f06a21e743ec80d1139e2a544bc8a75152e27cc17c870928ce24b440e9469136e067404d40d180b20d440688a810bfe2742068c05901ba100c214804d008a066c1a8879d0d7e034437e867905f62592068c10f008a066c3ec8195008e54bc009801100b22d6405b80dd080610a420385ef0d16013401a82d105c2197c7ad80d1098a366a068c9150fe624348be804503361e74202870928b6549ca3382bf058e0e942a789ef12ce03444d284c30aaa06147de8b5c832b043c023952f00b202dc1a8819503ca1be44de85ff13bd0976022840304b9011e0228403021e037405b825f13c209fc023825d9f863f1422a8471115e42f42a68ea2808f02dc543827915121afc087825f00b20d444e582fb0dce0114201819b0f3a110c21b825d07761f643e28a6f1516011c4cb85490a4a40d481f8d7108aa11c445a88af234e42f413184230dfa07641d1802b27a1011e022819b0f8a2a2c3ec8a6f1512))) (q (ReplayFast.packedGroup 6 0x47428093ef223a000400180b3293e03fc2f38715073a0bb2268c5b725010116a738044899741347a7937d0242557c81144c790b63b2a262cf0b1c624c1c7e344b98f121d242df40fb81f64f2a25bc5c722bd12d6a8e88012b3d12be09d8764894b144cb7344a1817a05c224ac34715d105de08e8fc6823f182c10e84550052427411f9189101e20543348ab924d2461c0bb91a708e6018cb14871104c6565c3d086c7023d124639d89a32371123622a848b802e1112241c26701da04bc9674291900211a401490b3217a01ac9e58237028219fc148929688f305044d94477824e463223ac4a71ac10afe01490b3217a01ac15f93ca889309448d94445843a466a082c80d11460414194801500620952221c4fb0b162f04aab443da86a38ea21bd4031cf1109630e87eb0535108e02c8cfa880f0c5410844058b3200ba201c42915950bf601482fc87f3381cb4243f18c761ca4b5b43e7a876519477443d9a86a519473943d7acbe4f7a13fc46904fd0f4e7e58c011d950f4674295a51d650f3e12894e7071e0f3605d8ebc809b49240268d5d1a7e3c921dac44b07690ede30b932c876b141c1c043a78f9e1f642a441c1838234941e28c8085cb0b441c6416985ca0b7c0b4965a874b507c2a143a38b8e34821cfc0e7010a04c48e0436989823af20d0c46906d206821cdc6eb0dda107a1ccc76f0e6e2c821c9c4692976476a14ed08f06f23d320e0c3c12e51068623494b921a6090a017c39328ca00bc0e08e231d2a116c1cc8f912cda3df414e802f1f260704711839303fe0e647c8860b237206821ccc02f1f2600bc1c982310382388c1cc92f31ef90e660e0802f1c460e4c0ff801b254a4c721c9c02f0382388c7af8c511d2a116c9b38f7d072301dc19bc427072501662348368805f01640178337072233e411b92bf08764aca1c8c42703fe2424457910b217a007498b93bc866f0cdc01742858b2e5172017c059038201dc0178e1d1d1e00a4a1e8237084e4afc25380e70876457c5c8805a805f01dc017805903820e441424397a86655b4006439198a20e421c9c4a701ce457c02d92db039202821c8c427094e039c8af805b038e2b6a142cc5108aa37cc4848cf9295222bc11b90b32796188cab681411c3e049c08d82851c4d0afe0a082370ce5074607395a4805f074415f4011802200ba186c011061902f600880bc871f00441da438d80225c6a05dc011017502c600880b0870b0044a4b438380224baa156c01105590e0600891fc86f300449c24373802246ba1b7c01118750db6008944886d300449d6436180221092197c01121910c6e00890d684ef004433642438022112200ac0110029074613b81c100b207443148891084e1a441218c5108aa52a45dc822927e1090ea1a8001048509de02c81c103a21154213932b1ece3144af58fae83a3115470e81d11c59097e457955680b3016413b889504be225418d42778382016413b96231eba314422a919b000250d47c395df2b86188c0f58b911d2608dc9f5427784ee004422a84752c4633647b6821f2952044c8eb8127010a1dcc7c042f3843e320213bc4551c42387c00d821f2335016602c827710b63e1213bc2f300b20cbc749831b1f0e1a2430b8cc90c2e00a422a827708de22bc8599379279610fc23481412dce3e0c99e83e284ef3e04591858b04ed0d4e3b383208693379c7d342f380b20cbc17d82f2866b144c9ac42fb84665c92179c01b0466070417d86891be60bcc9d3405980b23e143a280f680b30704197833508aa0164227876706423d741a48f5d18a252a40898235056e536c1a8d249071a0e3a190c321042e03da02cc45500b23d747c08c510692185ca54811d19a60f8a1a4c4551f0e0746ac781d080b3006c22a82431866541c24281132732016219ace1d066a38821a2c2372ad90cbe0e0832f1c423e147b683450636097a1a2cf5d1d260d1408991d7024e02149648f80868b31441a1d35b00c50cbe1978337067f07fc9a64337a8ca0bee0e082fb1c590cbe00d832f04863d9a19ac01b04850cbe00d8243101a08dc67c8e8e8637070c74943198022323a13bcf8304ee3e2218bd5fb24450bf68bd933c85f7070c6f942f399aa3fcc71442eda49a185213bc61704ed0b5639b85971782540a169c73b0b9a23b423842778d0e09da163c61705821ab497d42c180222034924825129ce0ed467542bf9ed2070c74742b98a02509a109cba704250aa6970860c853b22447c6429b8c3a378a142d03107c509e623485070b4a473212ec49526bd070612e81c104f25194011943527ea55ec10f81eb2bbe3de213cc25d28ca09e40e08023286a4cdc7d7427f8f162fb213cc25d0382008c8f3943504bf51947c3425d84ba097c7b38279038109ee283942084f3005c48493f31166085c10f87fd24ee320212fd337038209748f38f5c84bb4af40e0424398a24fca103c12724f10746628919a83830744a3281c083eb4b5c0c39572838307047be801919be336c8498f9325063a544578aaf03d356040f2d0b3222907060e081d19ebe564474a41c1802e3a5422d801f28ca3e4c99b8f912afa5a5c0f5821f0343577c7b7419b802214a20cac12b2ba5062614d829d0fcd061e0f0911e830b1d6c2279707042e5a6c6ce84471e0105f60a98465023a4d820bccc5129d50526578818102fa) (q (ReplayFast.packedGroup 6 0x47406f851901ee0f4408f83d323aa3c646bf80850282005408480e509e50f4ead28cb101623cca1e8c0df0102087407b83d08207115408143978c460e5a1d1c447057d0bee10e8063100e4364404858507461242132c08108aa030a12ed6230101030e10e94a881032bac040826507a607fc26382fb04ba030c271802e898f09941e980810386131a1e9c3d3112213b21e9c2650102161c13280810afa0f4a2c3c1c31d5913b617d82650102197c34884550bd250d400e80012336085c601934b17ee013cab9819b1bad099613284ed2cee07fc1e7802f01020bec09092f503864d3475944ed84ca0204b6f82fb286a070c00e8c9b1d31099617d811304ca113c040865f250622d43f7880d114608ac30e83af268e171cb219353286a181400e81eb002a073404280932546152a132d2f304c90bde0938c8084cb0bec13282f71f8e048c08e8127005e161c78542f781024a0c45790b3213a22d43f784550bd250d4000919b04323accaef961925ad0996040865f00364c742e3823d901a228c1159339039d055e235831a805b171c9d1402b824e047422a9283115e42f41cd936d116a1fbc44c91a71162223ca1a8001233600ac01681c30bd20ff401f8c3306fe102c28e84870b9221b430990c111d21fdc4178841044208f40ab87e91ef607bc13282f70c0d0bee04082eda86a4a0c000927e84bb07fc9f3802f2da6048419540c382ea048c9b88b491bb6030a040caeb01020bec12b84ed05da16fc575808105f613b412b82ed1dde097429bc539005d09760838f570b3200a46f68aeb08aa407c2379097115e144c85990bd216e541411b84b304ba080a276d46501010cfe622836085f74bcc0ff853728ca0cfc1e7802f02424d3417d9004867f14dca328231067e3b348268d87024613b40174537a8ca2f5c29b45cb8bb6406a29bd5071d990f3e25196a28103020497983cf0a6e172c2df453781024bcc1e785bf079e020497985371fea115426b94a919f23d5c10b8219046e552c19543cf810222441e745bd99a60caa1e7c3cf01024bcc2de8dd708ea4dc22decaeb0bc22bac091811d005e037cad28cc301610f3e04092f30b7a347457595a3042e188c92483cf041d174619b80e70a5201da2dec0811122020497985bd15d6020497985d10bc3376c05845d195d6020497985d1005e037cad280b109ae330a2e8c08102ea0e4229bc08125e63ab404092f30a6e3bba2e5c123023a049c0178f5709960caa2dfc891212916f622a84d5065514de040889101024bcc29b832b0b460cac0938ee68b470864ad1455d894e039c052453795d602049798c950161107e1939309291d0d46091812120450a761f98afe813f049c08e88310019020604f8081053a07cc82b8909115e42cc85e8ecb19f24f2c2a682370282178c311956d23d219f481888f8853b020404f8aeb053a16f2197c455121252a4457811b21665b84785429d921222bc85e8bd708aa0a740178dd901be1154197919b000214dc210432f84323aca14ec29d1d660c8610c812129510a760ba8ecd046a1d9c22794db056e04f41a84081813e02045eb937d0afa59dc195811b260e3c4a040c09f010215f475640c78c2e113c19784a081030c843ad872906a600fc00d851908aa24249b3950719de30cc45a88af042e2f4c2e485cf11a242f4040802f090a044c06f8c96810311541cd81c10b3a1ed43d985f90166107c01580c70eee020204fc09f053a00bc2d1855d1f96412c0f990571212135c45786231e6211e68599379279610fc23c45bd9f9a33f416045a3853a00bc04f845517ae16f42d19367212a33e410b821926ae08dc195954b1ead16f69be8fe926ae049c2c38f128b4711549b3858319f1161e64084cb81be569214ec09f053a132c5eb90568997006c96193870996425214ec09f08aa0a742ae904b19f235942c1c237042e47ca2aecbd7013d0a76014801b2586407c9c38bd708a20a7204fc09f005e1574766801b08aa3abc48493671162085c10c888f274e3afa2aecaeb0aba3ab4765857d88aa4d9c6778571843215b62e395c3065515762ae801b08aa242407b8c331162121444782171ac20b1c293c0df0a4d027e04f8ee725863b2a04fc09f1d9a4b0c77445639e165694640409f95d6027c2aecc770581027e48488b124d2223c0ba94a306fe51d424285c70226039c96b809f010a3c7a2acc44f0d3912c618684b08aa719dc40644a18a1a04cc8188f750941030e817948f064e2c1a058c2b70c4608a4b7889232ada55a418e94e7071e4a4c31380b10176030a2a8c7390b9618ca2a2c6e90dda158a205c5cf0912102a156c2ad03a5137626e9503115e42cc85e93cb0aba541226ec5530aa21372094c2310d12185c094807103fe1a8c35694b9281e31bc3b684528a7f2bdc0d58bd48a73109c94443b7889e1a1c1db4537896614c62d996b719ba128c3ad8761056a456c278452b8c564ac2294c4a71b490e8e1d196588a4f0adc09b80a5090a589496b42c184560b02292c5b3124113b603881ff12324a44298828889d7247c0e744e98456203445187d12609139e38e88a289c703b4038928f003a50d2270c0cf16b108f611e877d0cd513768b193ca89af115408e80ff09ab0864a54439d823600320d3c245034e0562176cff510b6415a07fc90911622094934845507fa) (ReplayFast.packedGroup 6 0x11540618909023622bca148e0c82ef05dc08192fd18e1066602680dd1c6205dc081802908aa08a4311820f046e58d49f5417782060374026821d17ae3952081c10301bb037442d804d08aa59b42be8e388217171c0cc40f7838638ea06ecbd7009a115406e80f7112a380207bc01b04ba380206ec02b01ee01341a9810b00361154a838c33022612146fb8121023600bc02e850d01ba16a40ab410b889e4c2c2e38cee81ef00ac0268df506a6013422a9367043237da015c10b01ee00ac8f38177038641320bbd46501ee00ac08591e72b223f1a085c02b01ee042c0bb822f24ee1ff477c417781ee00ac48591e708aa5074017959102ed042e07b802b1216049c8f38455283a00bc014809f1a6234b42c59557282a22bc7f688b2805703dc014804d0056394c1ec801b009a115471b84451ce22034115823725da42dc10c880f27623912015c0f7009a00ac08582658386395a085c04d0056042ca328e3082170134015810b08aa2f5c0618e548217049c08e81231c7e383413e802e8057013422a937d25864d5c089812704ca017410b83e708da225442d802b02160cbc725410ba17a15342f190b32796050485b82370c2e1a249bc867d087e4c4422986f10e2e0234085446da6fa0f9c85993cb028242dc11b804d26ae0174961802f024e006c22a880d021a3204222832a87cf223445794a30a465c7207bc0f71d8e0f9c07b8455283a00bc4858127023a3acc13e8e8487cf03dc081c04d1bf103de07b846d02060f9a236c103009a37fa081d1e72a0e049c026832f1bed03de0268455020603dc2368fc71ffe394c10c8c7488db03dc081846d009a049c71f92bd190111b648580f70206013471885a31c7d03de8f39507020603da12ec4451be903de02696cf005e115412e8e371c8a086407b425d8036049c08e8e0b01c634f446d4103809a097408184d708da048c0178df9091a05de071817688db0974081890b08d9135e7e3848d1ca511b60268455018638c2081c25d009a115400d84451bea3aa4197810284bb013412e846d09ae3f1c95e8e5289af0134091811d005e37e47658455046a127493b87fd116611bc2cb827d1e6911b612e801b065e3b9c11a93a721de22cc484432f8036013422a92c3023a09940178217274e225c3ff927705db017413ec0e32b490996a5f852323290976026950704ba242c729425d856e013422a825d01c604dcad280a5090a242c72a8e0d093a140472c859708d90976026802f00f63a34718804d08522aa4176813109ae3832081d475100220143fe8e7f25a902060458014809b02040898265020607fc48488af217a0cbc6bf854d0282178c026802f00e2037c94a805b037206dc20a84db039e09f45d2404d921222bc85e832f0a9a178c67c8237113a12cc6bf81c304ba0204081812104460132197c25d0102044c132810303fe0cbc017807101be4a5402d841525990cbe0ba88911d310206132832f04ba0202271c2571a96131e5d780b3a526066a040c0290206020422a8d7f0386227467c80b3295212cc11b85e3042e087c29b804d82823af412b8d4b03fe050ca32804d1a310f46a0d81ae865f040c0ff808108aa0bb4a54821f28ca5a82132c081020618a42e1825dadbe040a0bbc127023a158a081c265022605dc12e80df0206020422a966d07a2320410f812707a60cbc7e343d182ee00a404080b30bc633e411b889d0966070c6bf84552cda0994089825d01be040c3148331056e569405283d1095a16fc08e8153072e59721e8c1411e1659ec7e6811d252e3f1a132c10301020f4412e80df026e0adc05295a5066205dc0148103010218a422a890919f2099405994a9115e08dc2f182172166074c2df8415267a0e5c3488b6e82ef131c089825d01be115401a8081020605dc640812702360f4cb3684c4898f0204081817707a3320410f95a282ef097406f81030092020422a82b7026e02941e88177095a570c19284c709c60474688417781be5694b368f0b2cee05da1e8c25d01be14ac132425d820600bc1e8825d190116fe0e18049195602c478a43d187a2020212ec02f0ba20972295c2b702060124ae1832518da138e2eb85df2612021c050425d8206020412e8c8107a356840d7425d89c600a4081825d1afe09941e8901f0282050c089800f1f92478c78544e38206020422a966d1d450f46081808108aa59b467e804904ca048c08a8fc72d2a3c2a132c10301021154b368cfd00920bb40588fcc823f0adc09b809c8207099408985e101be0f4c0818081113a12cc6bf81411d7a2424458926919f208dc08f85e101be099408983d1043a03dc29584a32d6e16cc27184f08a57044c61485bf1ffe41346ba91e921a23cb404289b3065214aa081c2650226178404084551212111445888af0002461c85e8421096617ac06f8e070102087408185e31852480425196b70b660af439494d909e218ec89285c70e964ba22f5c081043a03dc1e882650bc23b1c08980df07a5179622583788bc30f441328081043a03dc0178121022a13ca2dfcd7501624132279c11301ce0f4c2798fff0b0f4c1c78c44f381ce59dcad2841289c70c240dd44c79852037c15b95c32b4a0c9405285d718c64c221e8c455010208746b2802f01be099408983d107a7109c2538d5487a31154040821d1aca00bc0898c29024e)))) (q (q (ReplayFast.packedGroup 6 0x365c3294343863200aa165c023018e342401a82cb0581034e3f5807e818f008c30b80d31c6a0d0c7b083531f8a00ac227836f1fbe031c7878ab3022a31a21a9d2f500550d0e015816d8b66113c66e813901c60d0c251829f29b210a447d8e490839034e015802302da034c1a980230c2e113c1b78e691c4a031c70890a51bf90d4e97a8e5081a7008c015816d25ea10a42d98075161208ac4518adb22a6034c10c8e6f162a01fc3d0876716250d0e2d996b719ba038c251875b205905b60158353068601ec0158023089e185c99b80c71efe10a479581f115960dbc81386d702da469482043538046497c9a087fb042e0864a61876700fd0d0e01580231bb201fc10c9340861b079440042f3ab3e53ac7bf42ad9efe4794820425982ca240a0ecc3c90b360632015c02303b200aca328fdc848b4474a0b83e283b34cdc0ec41dd8052008c8f286391e850766a3281dd0056008c7e282451c6a0064702812700fe08d40ec4245804600ac684831105810776a32802300563a9a0ecd2770ffe225c9d341898b8e4b5a015c02b02ef113430b85dd1abe4e2c451822b0cae196c38e868725dd00ae015802302ee40fc00d822b101a08dc85b92ed101e086444793a700fd05de015802302ee01fc10c8127068505de0158617004633344068cd3046e42dc407881124d2223c3fe925f02ee3844a3b8e5082ef05dca48852702f105de6b782c080574cdc0118c83190a3b141608dfd268200ac2e3821925ae01fa0abc3f301ba2bea08bd119114504362ee83410456228c19482ac81ef4ed412140dd80fe0704b1f8f60809b0b6c88f8cc4805700649259240804703740c480dd27ea03dc015804d22d6112c06e8023091a087c08688f681ef037400b84552336037407b80232af607ac10f95df1d71008e22a80dd022e008a01cc13901c6055a011c1d915d603dc06e8017004600ac22a890b08e2044c459810d0ffa0cac01c8121018a00bc7738157889612b470385b329b223ec18684fc81ef037422a80f7022f56840ab40f781ba242c09380f7021a50ec75f40f781ba03dc485812728ca03742468c81021b037400b845508e2466c45982172e1103de06e8455283a00bc015933701ee049c081c0ff065503de48580dd9212040c015804d100612b406e80f715ea11541fe88b1115e42cc85e90b72796541411b81410966088c959967108821824223886d26be13742ef91df189d040e08180dd01ee095c026845507fa043448488b1115e461c85990bd216e4f2c1cd95050a9a08dc1d092b30c1221b423d81c303ba39cc62a824509fe213c2f385510d41043608180dd0056013499b81c31cf1040ea3280f681ff038c29440f79212040c08680ff01ba00a4015804d08aa22c48c380f7089612ac0619403043a044c62c8c57233d040e08680ff01ba00a4015804d25ea040a086c909021a18a407f80dd0052013445888af24d242cc85e90b72796153411b81410bc605dc81881171c1105de06e88af217a15342f190b32796050485b8237116249a4086862901fe00a40268455018640c402e8117a1a24cf41cb410d92122bac01580ff089612ac06e8029009a22bc85993cb02824bd4401903118a6175c70b9271267a0e042348e7481ff0374014804d01fe045c0868908822f38dca018e72821b037445790b327960504026802901fe0764081843d01ba00a402684550186500c0918127023a00bc725810d00b9040e21b8e3881ff242407f80dd0056013422a88b1115e49a485990bd216e4f2c2a682370282178ca0682592d9e0cbc01789b3032a42b40bb40ff92122bac06e804d005200ac45888af24d242cc85e90b72796153411b81410bc6045c07f8103065e26cc0ca817788721c94a6b851509fa4c242ef882681ff22bc85980dd05e60cc49e58141216e08dc575865f005601340bb930d0bba39c407f8e1685e742dc11b843b2ad905deb738327291e10e423e94d7278d045e0178177203e4cdc08b84a51ce90376015804d01ba095c5f982f306a630ac7019283116a2264b3f9435046e0074101808700290d4ea3280dc85e701340ec8e008333095c5f9822f056e107c2eb81d281bb5684015804d08aa03740cc825902260bcc01796b1095612b440192a902de16cc07185d729b249c2197c05d023a2c6a179c113022a5b3c02e916b0a1a12b4b7b42ed843e0874640425981860bcc0314199809a066415b8259005e33746ff811d05d9099608e805c84b300ac02681152e4e01720ccc0dd009a11540618df481bb00ac026819901ba040c0ec832b024e046c73892e700b9076699b802a8207040c03141998056013406e8177805e040c03181212d9e4bd41954103a66e30bc71c40dd809a00ac9c58e0080570374ad0817708aa099401580dd23c2087c08181991d6500ae06e802b031356840bbc45502af11c48f08017004611541fe88af116642cc85e81890ffa42dc9e5839b235600e412c81d901520e8417c886728764e82015c45529be040c06e92c502ee0cbc765810300560d4c0178eb302363a1428690f528ca055a1a9c1211d6505de08181771d450cbe22a819904cb1ff4a1f419981ba478410b927682ef4af406e4103a3ce03760bb810301ba0134a32826482ef040c06e804d04ca013406e8e31033205dc71f425d8902130a0bbc0dd009a05dc72a81030056) (q (ReplayFast.packedGroup 6 0xa5c22793ff0b361a140159465052e166c3398617089e196c9ff85530b12175433b947908fa11140b591790a861524249836509861c9c5628d9f22a9154e14b844f0056519430b865b0bba19b42cd867327fe3ddc34e85b307e6111422786170aa6090a222c5db0bba1754015850b0a1211122a9c44f0aa64ffa34ec685163d19ce22786170cb64ffc03b81b50d39166e30b802b28ca0a5c227865b0bba19b42ed85d527fe19cc03b859b0b121a7623e8677889e185c451880d04a619dc9a9824288fb176c2ee85d5089e00ac09d8c930a9211f42858445a4e25c3c6b584451b2519ce6bb869d0231166e30b802b28ca0a5c227865b0bba19b42ed85d527fe01dc33985b30b350f9eb878d6b07ce364a2cdc59b0d3b1bc493882768ce7185c2278d770cb5101e7e88ea5080e3d7a14bc22b052d0bde17b8fd285d33f447e1960b23290b1e0939034852f19cca328297022e0b1c2f68536858f00ac163862702310b1e96b82e8852f0a5c339935500824b5c00a8085058d1a6e45181db03991a667e88fd31f864bc47af4673805617742e3867905820a5a336d065207a0f9c76d4631a0ca41b481e92f11f290ba65e982e88c2b120405d45e39e52046c7fd45638c2e10d43218bec852f185c14b85630cd911ee832903d08f641ca2b1c5db0baa0a5c97a8429089e5194015862900ea13fc378927104ee2c3a27fc07509fe44949728012852f0a5c0bb8428852f045c2f1829728ca00ac27fc5a920ca399469295911db50c06180820489bf01fc006847b1ff50ba6832906d20e619cc0aa4297852e10a426f8d5e852f449417494650056178c31891190c2a08d48c58ae90ac60a5c69c8eb500fe402c00684ff1c8118c62f1932b05d2519434c92e50d4e18c411a90ed1bc217cc58584030bf62c32318c617282618c234cc5e3224a18a4009cb1315d22c5457d87090f46004a30ad1250c2a075435290270f2d19ce0938457295118c6892861503aa1c0410242e98056171c2ee869905d210a433986430bc618c42d48685a54209da2d4c5a9162518c62f182e90bba10a4a3286290d36446431881750d091a6e2f1802b0b8e177434c82e902311a66832906d1cca40f466b90728cf335ac6c98d990cde367a339d4650c8b177424ac429067701d458742e9a8ca0cec32285db22b60ba497291250bba10a42e3802b0c5201d424a8b1315f62ba4342833107121b2c0ba911911122c5219dc5db25ca44942ee84290b8e00ac19d8235092b01d45898afb092a19ca19dc5db25ca44942ee85c70056185c2298bed22320cec33c46858b720b145844679871219ca05dc0bb09850cee89292e5067519ce03f900b001a3fec337c01b288919b622781d68cd753ac031811b1e6918c603a8af315f62c4c7dd8b108c4f449429b42c5858a189c31892d31f3119a60ab97111d2d198e3318ec91f06050c797466382ae3a4c0a38e848bef301c2fb8c088a23143c2884397860e0e5a1a4c78f06910d9e1b388a2858b0b14b898f9e8c674944b64920b0f622cc2318c5950b1a3e5a315cb1316121ebc57d46278b3a379c2c88fa08c2b449438281d4840b409c36b82052142077c342460d8c1a16342cb8fde8c1b3f9c2c88fdc8c0f2dac2c996068c0b2ca4596879f165517f686785368bf31acc97d40918122073216ed027060e0b722fbc79f181517c62f88afe85e32ca41788aec8be32ca43d38b2c8a7f4b7408c43338a7e2f741998bcc8bdf006c98045ed83b6228a2f5d4eb208d179e11586548bc7519403a41199666046490e8b008bc32b445698ace8bb3006c8b245bf96fe2dc45c08b8e8b532c443cf8b148b4712a4052459b97c62f8460687a317bd15f610281df101915e699d95c70af21a022b1cae715de0ce41a38ae48aa35b0c03f42dd8dae0b7410245378456074a298c52b02a90b7685082dc8a57049c08d8f508a531e2c2d787e2869f302c60387a717b90cee2948bab069e2f2419d8bd08a530eec5e38baa86933114aad42c5858a0d22293c3b9242914560a68121070513fe22d801f002e03d42c5846f03d350540f488ae89bb463c9fd44d781c652221f5d0f500b903e61f580f8894b1764673448d803e03d223dc45726cd11b641b8835104a42cca504445889e185c3b383e6887f001c9b040d781ae0b9a21ecd5328e910de9fb94c6883f16742c9907287db0b441f644079fa624cc78643f98432436a1f3c01b08b60e6c9ee885487b308dc20343b784324d9a1cdc01b23890c5e88f867c81ab0adc09b80d52965057606f812b0b6e039604280e50372057c0ae831686d3058c1b44081a52602021cbc23528a500ae9bd802a87071654aae431197e60c421a1c2fd2136000c99141a584564a8c32a4157829a0692063c01b073500ae063834302ae00ac0eec0ed027259541fc853081a7085c10c80d282af031c0158157004622440ee42cba60e3caa0eecd6f0c5216ec160415780360b2c011815718a20e6c74b415783ba01dc063802b0596008cb3b807f043204841e094eb0c3620248d392d50b8e0edc1f981571dca55e42ca85ff15fa139458041dd804600ac16581dd02f23e6474b827984f220020eec02b0596008c00d844f072e01fc10c94eb100242cc0ee83831dbe0e6e97e92ec83bb008c015831903ba3b7a1cbd55f00360c6476f93871e850d4e22787670ab2) (ReplayFast.packedGroup 6 0x4284323836d0b8a0f2a08bc6170baa176c32081a081830204234804b0c5200ac49480510c2e1a2411895af018207fc094811681831a240408629005624a4028804b061210a40df80c105022c3a0dfc6170baa176c0d0c64d03410206314802b1252014404081d7005618a44948051009602040c3c3770a6d023e183808f046a5564a7483ad03ba19f2047c6170a6e4c441bb95af07dd0206015862912520144025808f030e171c32081970cf206fc18380810ea20fba0dfc629005624a402885db200606fa0c3c309085201d45888187161617fc201836721d9061e2148641161d023e0258629005624a402886170d1208c404781ff0252046498881d52b5e437208cc1ff04621a240258629005624a40288197022f43740e6408f84621a240258629005624a402886170852023c98881172b5e09acb43408f8d12012c314802b125201440cb9215011e024e0c3826b0cf9023e3448629005624a4028804b085208c4184849301362e840f3824d09c20734b8b808f012613da025c04b06320462100d2d703ad07768a686a70d621db208bcb5103a9025e3b3867680974cdc04b8119089e4c2c314802b125201443b3811703ba085c324847b09be1254025858905d20f0c57f85b300ed012e10b847b038a454402580770c6644645db404ba2a2085c23d81c5009611f41e18aff0082013c00a86150889012e23d9151069e012c88c833283bb00ac04b8119089e18a449480510ece185c33b8656823318a4015892900a2025c08c81d7914619c429b41198c5200ac49480510232025c29b41198c2e4a62025c34f163a149c02581ba822f4d5404bc629005624a402886170baa176c320864d034218a4015892900a219042ee85c728ca07748a8809704ee025c314802b125201443b382c50b721904a3281f4812f07740c38629005624a402880970c8251942ee85c7022e075c3a781190102228c88c83af0cf904666b58d05023234ea08bc629005624a40288641012e07743a885c70bba1d9c33c8081030e193c08b867d075e48a2040c0812ab50776314802b12520144a32864f0cba077410086410bba171c13bc11700ee17c481e815502323492100c6410ece16e416281f580ee2c720eec629005624a40288097200607740ebc5db037f139c3b6411984321fb204bc629005624a4028946500af1774320849480a3185c02b8469012e185c028811903ad06d678d811d2015046616d8051836a06fc21c811900a2015c2f3864b03ea08041f9839707ea0eac5a784cd1205080621c84690b5a477412c81cf202e08020fac05708d201440da85e70c9606fc30b827707e6073c0fa93b684ef06d408c80570bce192c18b81ce840315fcafd41b58232014402b85db0ac6194497286f10f221e3caad808128ca073404082ff07624a4c1fa9223002a06d423f848109e106fe34482310ca9046608c8bb300ae0144234802b0c2e06fc32d8075046a0fcc2d6820104ee4cdc2144277a6562c4c5848b110f5619b2100cde125ca462c18586a72c9636820dfc5dd085209dc19d411980a2015c2348119060e06fc344857c837f185c16e823104d607dc9b5865482331134214805106021a2413b864b0bda0752028c05708d2185c02880978d0e1e2c5f685e680a3185c15881d7012e0c0c08c8051009e00ac158830100ae113422781bf0c62189c29f41bf8b5a477480b81be8233185c15881d70602113c9958097060607e4100802b0d12015c18b80770c620d2408c86f10f224a6c949939286930ac43134317887211a407685ad23ba09648c284c12bf50c0e158935486030ac42f342eba0ca3b6c1cd903c85630ac432182db8bb617742ea805708d200ac30b824300b2143c1f385108563015c234861729720d245f64297805e3e2a04bc0970852096e97a8176812f0a5c158868904ee01d4585809704562b6a04bc05706322c4c57d8689265611a401586170c520b6c00980970cea05d4570825b0d310b6e8928301162219d43d68ae104b6349204bcb1315f60d2c574801305d619d45708395012d09de32185db0baa1a2402b802b0c5209da158d46506750a5e995805708d200ac30b829705621a2403a840315f62c4c16d864b0cda090c31587a30ad62c5216dcb0b03aa44942ff8b1085631954118833a84ef13fc1e58276852f015c2348617052e190c15882df0a22090a158c2970c861a242ed85d500ae00ac31484ff0f1e0f2c1b642978bb6175402b8617052e19440d042978cba0cec145824d0135022e182808a832f0b6c1d683a9062d022e07693a480af08ac14b86870c2e1954a6d84530ac652e402687872ab651942cd80810116015c0cb85630f0e556c1f4854880af0a5c343865529b6185c22994b9009a158c3c3955b0b360204a7282b100ae215c18187e5099a4d7a181c0810aa60732158c2970d0e1954a6d861708a652e402685630f0e556c2cd8081039a154c993408b852e1a1c32a94db0c2e114ca5c804d0ac61e1caad859b0116020610080812bf5015e2cd9465052e1a1c30b845329721954026807700ae0c0c949408b8b360a5c343861708a652e432a94db0ac61e1caad804d039a0ac4949801501160b9c128880c8b37519414b86870c2e30c424a4553860a152604384c3a5260052249c42900e62c3a14bc22b052d11f67e885911fa9111607684f4852f))) (q (ReplayFast.packedGroup 6 0x9020ecc02b27fa01fc0a487790f3a2c5c334816b044e113c6808b4d0a7a453a0a4c3c50b2a0484a3a8807107255940a0814720623d1a08cc2d1005a1e740fc8109005641143bc811900fe0f140a48ec5029a0b020a4c02d05a21e742ca8109005641143bc811900fe0f1410041199ade0462084c14905a200b4084807f078a07e43ce85b90b2a00ac1748595005641fc27d81250e6e17ba0a4c2d1005a042403f903f024a4634467883b0a2a3b12084c02d05a207e43ce85b905ba00ac18081090ef216541678c0a82131654015907f1fc613ec09182db29221ca440388392b7a07646f58f470282031409880852dce0524084836329c90c062ca879d1f8a41141e482e98ef2080216ec1f90f3a16e41688595005a00ac119828b0ef241fc82287790b2a048c5be8ee3214a04c47a3428b8f3a080460583bb229656e4a1c94af05150b6e00d953085a307e401682d127fa113c6728ce3005611ac87b42d18f3a16e4162802b1f3a1de41008c0b0f324c648a595b917aa302419c8d9500fd062638f87930e42090a016c1f9005a095c0c4802b05a20f242c8879d005607d403b8aff22f20fccb1883d50ece18145968ac7099e158458c42d188ae16441688473116249a40bc42d19d263e1c628823f15725532160c2412c6253dc5cb4241973a10dc5f441d587e607045ee411984660462016c189089e115c2c881f90f3a00ac016877903aa00fc00d802f269203bc2398121116249a4a7582171a022cb403b807304ba09049838e828483115c2c88473115e22a485980230ef21e7480f814d2b0a009c5ce94cb0ace15a49fb94c70482140c37684bb17d2231c1e3886e84bb08cc00d847328ba22c4089888f058107560fc8189005a115c2c881f927fa00bc23988af116e42cc454883b03aa3acc0908383028240c433141d5abde523428a85871c7d00b622b85910056097400d802d1d5e348c7b4945d06b2048410b8119190100b600d84570b2200ac016847328ba22c4457811302420454934888f216653ac10b82c11d7e3c94af7930703a90b069ca95ab27c900b600d8e9f06b2085c016885484bb115c7c38ecd1b0e11cc80f814d197e00040908359200a085c08c41d59c06392c28a81211ab106262c881f90f3a00ac2dc81890ef2302cb18914b04ba50e20c4c1f908ae164401582c1003606240ea945c83132fc4458888f03120dfa160c4571f0e3b348269557029a048c65f42b1887243da149c11d28b90a3e22781e68503008c719426d80463f0a0fcc79d050207e46da801283f30a0414781f905260ac43ce82c1047e4ff403f83c3043209b2167c7992b723652158c29303f20a043ce82b100fe004c1fc8dac8583320c00942b1999a004a149c79d0c5216ec00941f98f3a07e2147c2810f3a00ac6e2801285031e743148aeb002509b692b94ea8403302cb188bdc83f318dc00941d38b1a020639b808081230d3c04887b10f523072048c34f17d21e945f24013812200ac00988a30456203438e83af123e095417082e305a2074c9d181dd011a0e320e9c8a30e3a0804aef913a8183005c00d8e508123004c0488767089e00ac30e943108d6090a048c23100260244451871d219e44ec0e940918026228caaf880d0492187402880c101c6401a009c013089e18741158658802707e400980911bc200ac998880c812300ac0099631046219542ee85db0b824b94048802b046219542e085dd0b8e09b4140906526964232140c02320da40f4337907284db00ac11886550b82177413681ff2c021782136c4290b510246140807108522e82009c22b002600ac048880d0427183c48f40918056024498c948a812307e40098213056200ac32a85c118360554451880d075e095417082e305a200c41c6819b012214ac5c340138caa177401586292ac210a41368293051e0724adc801284db19542ee956108520ac401585c1174209b440642b19aee195213bc271101909763cc8793059e1a948ad425b95fe0d1c57641f9805607e4801819710190936041811e83f308d490382130caa00ac80181c903f20e24982880c8427191432a42058b5612fa0d2c61d0349080e34684b883cf08ac14d41dd889e10920ebc21b06ad046656e811883ab0d449f841bf81ce0f4a0d0c4470425032617a80c8814f109c053419784d615ba0c3c4a32d2105de37690c0825317d49084119827a151a08bc02b268d033e19e8df0818308947e7409785ea1a0a049cddf0405015e8338f3921363b4a028c0bd02e5012e09381b48057096c015804b0d0e18a449480510eba519402b849501264d5202bc02b0c5224a4028804b0d0e1d6ca32861704fe015c2e386790581024e30b822b101a4a8c9888253002252e4afd408f89de559c12e80a08103049c980404b8096177440181770097020418c8081009618a40158929012e0142025c081089e012c30b9334809718a4015892900a2020402587670c9e19040cb808f07de0bfc18381cc811f18a4015892900a202043a7804b16c219041848093011e0f3c08c408f8c5224a42148bdb01362e84aad8087019d02060258629005624a4028808108d203040948117034207e404781872ab243a431085fc8343045c9aa41298056030404084690c5224a4028804b0612185c21480751622045c58585ff15960c1c87686d7204e0b7410287630ea2) (q (ReplayFast.packedGroup 6 0xc74afd428f868611d47a241c7824e047419584cb1e8902f627d8e6b002e41841fe845d24be4d043fd821924d221b4195911d0c12334c7a2403da4664d0a010c0bd038e008401e8c47007100f695d88050ffa497c1474021819e02f407f82d100fe0b3c39d81f1043605d4aee80172576439c09393e310122014403823720c621fc3fe90d91ac647a418a803b007a0d7401091ce85a3033c05e81c701fe39bc03f8e671046396c093821b0b6e01d46fe8063163a00a440090b3217a4f2c2ab8420859f577482e40ef843a03ba103c127040d0b361c781b68583369403f4207aac6081a147d0651b1e364c10042698b6a1d7c16641c7894e457c21380bd01da0cdc07f81bf00fe06ac10d808f03962ee205ec0cf072209a424f8391043a01ec56f80cf04d2112c0e38acd017a48c20e3c1c7083902f61c8821d00f6255c0678269089611749a08e6f1c4a16c49868c8d0b8e3844282814710d62b1c05e94d51cd909a6253821d00f60a3c9a08e251cce37f413481230b1e041c87286092cca3842147c21d15be396c14b905d03e2005c091858f09f62b349808b1d038e071439c841b09ca0bc2023c237008d09a625a8e5a84bb119407a40cf819e09740118fd484bb033c134825c8517049cac98809100e161486c96592cce1242134c28b019e09a4828801b1dd6471422d8d570ada2152134c28b04d2033a145c0cf004641bc44884270046419c10e8277001a08a45dc4277824e0bea138c035066208a4acd83e5280a2cf45da8251071e444c5ca4269804657a481b425d8046397cac88ed484831214659832a83ab16c4a7140d38c1608fc2338ef50cca17ec33340cf819e410484185cd1fbe08743f640cf81a6420c8438fdf1b7236d406781d51f3208062da892083ab003410e83c110a6224473440cf819e1d7ca1540cf9fbe087411480cf15bd03be03a80ee831f087407740d3831e034a0d1c8171e95063e841860b20f6063c8dc800c831f3f7c76f81258cca3bd40f5953e821308a408440d3a1063f7c0698729024a41040c1c5cd00360874b099536824b034c842907b1fbe420c092907b21060034093821b1dbe46e4031860910122004403858521b2596424885c7090a107421a937920bd04967ef821d0c4608a4b788cd306e23d0c084c11d16ad034e84280d3210e042483d81250306420c006873b024e2e2c0d58b2a83073f7c841800d0e76060c03a8b2a83071cec0938b8b181205d401a8b2b0352068c0c88be7168a2e6c1df80a928d90496841907b001a1cec7ef8f99024a2e2c1e08be71fbe00347cc83c12106086c6dc8db5027e214c2538085033639a49ed853b2525042647e8108823f037c08f4109a1063f7c10e807701df08a456f40d3a0f63f7c76f80ef01a601fa077d0832082173439d821b2cb22ef460b88eb11de072c85e90ef179e438473480e720be2d14a82840b015702ac42440d39fbe410476f9083210a349c7348db91b6a02c2067c89100f500b6077802d03f21e740848f991fbe0f24067861d27fa034c1f9822b1769033e016810903f23e640778fdf079200ac84290410f3a0b142dc907b03aa08045ee812329221dec5be880706fa0dd41b2883918122f345ea80cf031d042607781f90f3a04240c183f3038201dc57f4183a7fa07e4077879d0b7204242ce81f4821307e4077802d00563eac7b28f8318a211649b340ef8212113c01681f901de3e640c1800d078a090412e85890946323212ec269208109060c1828f0211052623393aa81df00b4120802b021203bc0a4800d04ba16741e2800d04d3006c090805f04d2201a12ec3c50b3a414c0d688b710760b3a0a4c1490046367a120c109005a07e40158fab1f06006c22c887d2de9052612b831104660902077c10904ae0c4401681f9005605242ce8183001a0f1412e82710242006c07742719eaa2acc40388392aca050c776425d878a167482981ad116e20ec331956483074ff408441499f563e0c67483e308b205242c48183001a046c0ecd70528e9060e227876704663324a7283a48293006c12e839d28b904260a481f90f3a16e4162802d021200341e28bdd04ee2c72084c1f90f3a0b142dc8109029208cc0988b7d0f3a16e41628b1d030609c4aa5418397ba060ca888b42829307e40168119805e3e62084c1f90f3a16e4162802d021248dc09f8b7c821300ac0fc802d02121e742dc82c50232410483d8c5f0246006c0a4879d005658c41198b7d06fa195488885f6829300ac119828b02462f743d19300823304640a4801b01de048c1ee4149a0923cbc4998ec88233414c848801b282e49a445891f082131e741628fab1f323e847c183e300361164149402d805a07e41688109023205240ec82c127fa1e740e083f30ef2113c0158be90e3e1e4c8a586530d4a1ac4a7042c183b21de4227879d005634049fe83f303822fa2134c839059d07660158fe303b23d1c1e48dc91b8a1654134821729d6201c41c82c100fe0b3eb1e956485831564a0f835284d30f243ce824100fe0fcc10c8bb48483113c3b38559026a1fac32a82690dc218620ecd5bd225a2aca0a4c11902120b4401681f900563f141e490450f3a118c3bc963300f60b2c2ca95bd0a0a051c8668834823300ac01682d1021204640fc93fd00fe05243bc83c50b2a1e7410081d9044e113c0158d012c7a) (ReplayFast.packedGroup 6 0x3a9c0b98fd104e304ec2da83e522ae05049f4968c82e73f147538fdd1fa2006c014817d09963c3a027c021019e01e4027817305da008c22b8c751c65013e0278891009e320475182d9006a14642624173809e3f140b98f61112238d41768c8121e209a640090b32bde3a9a0b9cc8125ce3c3c16c8ea6809f013c0b941bd80463f4a0b9cfc519023f74093873b05da018c40390d91ac6121440090bd216620242c284fb040e3a9c23280c11c6a33c42ab947b1fa1030694e915e80f717343f8407985da241a027c02319023f4c17b873b088500860678021009e01e403d90592086115c06081731f0a164ca588f31022a48e20b9c269018338bc19580c11e62046c031880121363b2a060d04308ae4c1c717904318ea395203dc021009e01e413880c100f60b2a060c0c104e201e40278021019e01d416b82fb02e6396479a8ecf20564aea0b9c13b0b6a1d7c1f281bd0a3e1f841dc817285f701d422b80bd1cb23b3c95d880121664ee48d442d784e201d403c8021009e033cae682d71e6a3b3c16c81548207226406940c184e201e40278021019e411c728821d23c22004859926901823b1403a810308ca54042da8f2b025e3dc2138c2712cee013a165c4a1059509c6010807904e2013c067930700463b0c7fd82d91e510b2e0b58663158d09c603c80211d8a008403c804f019e09c48198f7f029a4f2c40792691efe52542508f2a84e3033c0108079009e411c10e8d6d1ade40cc760904501da09c403f82cb05b3546440090d083eb0064ac04079819e013c03c95e905b2008c0fa907685b3115c16c847100364d9c458821727622f4a16cc45704834d9c00d8219048230ca0fac5b103ea164c01742d78b6a04e4b5b84a301c643fc3e584f103720f7cae3425b96fa2de42aa8b8c821f5adc251810e811316cc5dd4079809e033c03c80891dc23e6c8528f45026a0b5c03f41358a1a04d412d903085af086430d9060811301e402780cf21163b841fd801b01123d140778219065609a63af88fc81df054c2328061100242cca8c8c7900da0cac304834481131434770846520620504044832b2d260f6a044c301259501e616b80791bfa006410e8061100a43bc17d407984d20b5c06780791f3e39bcaf7880f24d24aea03cc0cf04d20b5c03c82d9009e09a40778217043601fca3883232b661d7c09a91a901120e2c1d4817081df033c13482d7060e053403c80ee84b73dd421995a481df1194a4185850b9a03bc5638adf164a18ec03f91ff0396096a183cd271c490b5e067804f04d20b5a181d0f31eea57f40b842d780ee0b5c09982d982d619a456342d7acee01dc983816b0cd22c5c54e403385b20b5c019837285f743846fe4269809e006ca9b88090b0a08742e683f0809f0084134804f05d3410c16ec0232071013e134804f049b0ba483e404f85f609a402780231dad013e02782fb2dba00ba027c2fb04d2013c06780750b160932027c0cf05f6162c22b8269004641dc2db936705ba2fbc10b8219009e55cc19542fb84d2033c17d801b1f363b8423280f5060300a483042fb819e09a400d8ee108ca13ec1fd82fb1cd6007c0be8f45060242248fb880f24d221b4a758609043216f2180c01b003e05f47a281751b7e36ec3118cd300fe049c75042fb89f60fec0e3947510025c64b5d8f450c12071ca3a88012166418484e847921110bce3b78b2a855b02c483f42698042033c15682f305f6115c01190351c9e162c13442fb855a033c22b821d26cd0bce1568021019e57a4178c457043a008c81a858b09f6555c6b28207116200bc7fd926901be0adcb818063023a3ca20d1c1a321390ab610e890705590b6e40290ef2d190ab616d8021019e40fc10e90331d8a00a417882ad216a0bca178cec5043a13ec81982f1040e01fc023880100c6047406f82fa808f42ccb8c951d216e3cac304804685e303b4178880100c6049c08e807f05f7569479542f1a06642cc85e93cb0aae541216dc02109290b0610e94eb101216142e684112cb2121416040578b6e015a168c465059d040e7288ec52bde3dfa02bc12b0371008616d8891019e008402b8457020600bc168802320d2048ca2e8001203e3b5a081c457004641a42c5810285d3008c83442dd80462c742db907685b7015c01080231cc2564476b42d18b16164c7d1410388e622c4934959302050b3e00b848c849b09342db8b1c849b39ecac88ef082df0014b5f40578042087402b816f019e115c01785932bb635948c888b1000649a4412967900c606bc126428f810a3cf2126c40909e5015e067802102de087422b824d0b1608744488023037e044c095806300ae2002126c473116249a40318113037d05be010816f004601ec0678457049a00bc732841f04d3005c8c8424d843a008c22b802f0b2635948c88b1d002e16c472e416f804205bc067802308ae122c732416f819e00841268039027205ba126c5b701c603fc25388db08ae008c12680230b16555c0258a711162110cb5f92690c5e018a126c48b1cb9080644d9698817b16d409d83e504d24d8c65940218042033c05e8f9b0402093400b81f126663b82100c021017a3e6c83e90612a6a0e4473540bd8042422c05e907d1b8236f4100424d912239aa05ec0212116033c6de8dc1017a418477081c701be0a3c10b8219065655cc1f29229049a))))) (q (q (q (ReplayFast.packedGroup 6 0x469c1fd85010912121c0128868804f119c22f8ed0804b153c3088613004a02bc76840258c26184411f829921964f146c88027004a054447495970fd108260158ee3018e418a07dc4610052037c09b81bb028203ec001936083df43d42a841e1823643d47a441a3a1ea0a420c9d04504b640ca0b1c78b0b5e11840b98063028220041d189048253064c09481631a4a3f847f18fdd1fa23a9c4488fc504e222447e282ed21bd058e09481930346058c0f08ee11d8241820f0c21d024a07820b1d089043a058a0d1c07f0432058c0d18ee120c241f414c88912085068e072807f0432058c2d680ed0a9e05d40d181e19dba3b4444890df1d89068e10c81a30226018c081c1031011068e01a82590236068c84e8f37260e41720d1c23f0432203c40a9187234e52941a6826282c7422483f8891120e4112094c19301ca04a4692908b211a4194772860b07fa46e40d1807f0a02053eb558f488253064c07281290226053c09b8fe31fc20bb47e883fd1d4e43d478785012dfe3d2a0a7c129026e01fc09481130326039410c81e10432153c0ba8dc32112371c8318ee321ea018c1218f47101220040a8814f0a02469c8598207216e168411c88dd107a0efc0f78266825303940b18129087609ec03f80ed0b5a049c10c8441088e476c2a78175006a0c04104820b188a30a48b884a9057a02920b1c19301ca16b4b5583e522ae05040b18fe11fc63f447538f0f0c160ff422f827f2795058e0c9816284ff4fbc407416381ca16b41f2915702ca058c0a089852d5603b42a78175006a0ae413f8305061e3b848308f45023a05ca187c03504b2047474484a7061712dc77a425996fa096459d43059e8e047412142b9842e2cfcafd957284ff0a4408e827e85233d1c79b8e8905323caa13fc17504520c02121d06302e63b8a094c5190252090c13dc0e51d4e064c7f184671fc2182c87a92bf1e1e50047e241298a3204a4121c1bf08a107860318801216620242c2962b1dc24274830412980fe04a40c980e5257e208c87a81e120c240cc79b90630c1650020f0c12704320ff40f08ee11dc60ae474441e18b5a018c0b98801028242f42c084b32a0904a6072878d00fe064c2d6812703c2090c289857511f2455c10a81290f82247c5c341e1824e08642d680ed0aee15ec8ab87c109e213d40318485084e20249e18585208658ac822419384fe0394311829104f60784445836f03261504518429184fe0394692908b21024194772821d1122118414885ea84f7188c234878b187e327c185868104a60c14445827b157a0c3a182cc3f0f1616b483e8fdd1b5a417476e8551060a0874564814102e50c5e23082be861f058c2d6839308d215e48d987030a510c2e31185ad072611a43c58c9f07ca19ec34091570a5217cc0b187030d72539a182c5ad07261e2c21183e92d3e0b9a13fc51903c1029e2d680ed084e4afc25383b3083610ec18280a704fe456a184c1a908450c065aa8b3504b3238c2d041e181ca0da42d6839308d203b43118301084e4afc25383b30872322412c830505ce539c9d281e10cfd0c16182830f17e90c0607285ad07260c04183c137185202c2180c0e508a211a41c0862321ea0da42d683930342085c05a823704a20b5c3c584230cf646cc35c85f285af411c83282831dc902d631180b523d10aee15d85a28563008c83540e580424bcc07241778b8e13a2072c0e502ee00840158023207a11ec83c8bd32506557c9fe88b11e7e527483640e5804205dc072875d0b6e0f9401587e126321d741f2813705ad0396158826d0562008c7fd8219004635ac81b80e51e52178c031880121363b0a158d3e1056106162db8184856300fc00d82b107f616dc076802b02ea00d41808fd51a063f4c7ec82f70b1613ecb5f8b431126032c30886130912121c98a43018c5213b2158c02b11c218a400d84ed05620bec025928685f70edc80542b1805623846f74177804205dc6e6801282ef4f840bb425b9f8a427476241778056238412d82b11fbe4104842907b1e86317c0bb82cb893a01fa0bbc11d00360fec82f8db30432019440090bd10d2184430980afa62e4db42ec80af02ed0ac612d82b1022604dc03f82cb25aa171c0d242b184b616dc01582b107ca1d743f0931905af08b41c542b180fe154415882cb9f8a40cc7958ec504320d0a158c55100fe0ac4753821904562d5a158d475100242cc84d8f0f1e6e42747a3425b8b6e04ac07286f50de236c45c4875d00fe049c12d8db881cb331c09585b701da039466385b701da057c0429703005611ac158819d0f360c1426142b1998e04ac8799689056105ce68a8062809f546472340218042013c067cfe1017b008c7eb404f82e6033c05e804f0042349401182cb03aa3f4a165c02f02df048c2c984571aca5174221862f02dd09a62e6944482e7033c010804f017a03fc01184572cda3f0a05ec04f0042349406780bd02e61d7c1348fc50896342418884ad027a497425842699ec23a9c85281351e1d05ce05e80cf0042349402781731fba3d8471a8269283105ce03b81d51ec23f740b98fc51fba3d847e88ea7020e0e7c787417382463a9c8528f0f02622ac205ec021009e34940678173017904b60718c22817b38d400b80751d4e007c09680bd1fb904b60be8f0f025a135a0b9c021009e349406780ff1f8a) (q (ReplayFast.packedGroup 6 0x86c1e18027008216cc03f80a70f3a04e498396b719ba128c3dd8eb11d12046c5b482ff01a10106053807f00f601042a8407b80f63b12020d0f51dbe3b1486d8edc804f009c82190611b8236f402080ed21ea0da46228097026e0aec919809b05720c74b78409b804e410c83080411b8243d404b8299060e422204bc07f04320a0c14c8237211211a405a408b81362caa013c04101da022cb178041011604dc61480a7043a025c81f8db1004e0ab204bc21d026e43d42d6873303063cac8198501023a2d5c5c5837b01f5022e87a80a70b5a1e7403f83c304361cd404b8abd20525adc66e843523ba1b7c3b5871722e647e40b2914101222ed40e284d30115025e053807f07861e743b78551013604a2020c041014e1e74072907d0082029c3ce80e5207e006c82e8dab1b5e03b40ba803501560874a9b82831536202440082390196469c85988192796025c63982f904cd0396076920c8157010407680a7207e417483d801b2a6e00a4404880110fe42cc99e93cb1e820504b8180e5032a0a9403f831503ad0106020851901da029c3ce80e92086420c830801b09f616340148b1d010205f403f8f45026e0aec6b0808528e602ac26d901324b61812074c0410a3203b4053879d02ea00d439980e9029e044c2a896c305762a6c59580cb0ed2206438b871d10e22cb43898af6829f1ccc28c879d02532ac459581370edd03a639985190f3a35842548b2b01571dbc19387688083010428c80a701ca03b409b82bb0a321e7405583250ed102ae09b833101da05d401a811f056e185405596ef0e662d145e780cb05de206c88d82a681572cec5c58b5f16f21b2c05540e5826e03b415d879d064e0214b818769202603a43cb80e522b6306a072c19d03b60652020c0a700820392087cb8b03563022072c07f07861cdc28c879d0ede5b0c04dcc7b1715010605380ed2e0602143ce9125002a010c0188041013503260118ed2814f04a405380c925e600ac30e8023207a3b6c22d801b05d6215410b85c72686073a064c129014e18a457580e5021e04a401180c9014e00ac0728ea51fb23f0c00d9283263a169c8e288b10b8e085c934865528ea1d7417b40c981ca04a4053862915d60324087c427089a10642e984170b5e03b455f93090f121d243ed87e10e0613241ef92930b020674b8040c981ca43d409485af014e00ac06480d380463b0c76c8e870b4e4a0c769949d11610326011845b298a22c445792692166032411f9403278a2ae40008141042e086402f81130366455c1f281b48193008c81d8f3d030a51dc83540c1890a148406040a78252039406480d3202a06f406980ff019204a405e80c901ca04a40698c810046029c7848fd881a7032409480bd019204a40118ea52bc63f0a064c0c901fe034a084c11d271a000c21f40d3819204a4072802301a6042483b802301be153c0ba80350b5a41b410e810f03c104260698129004641dc09480d301920394011813721ea3cfc10e810881a704a401180c901a6053c0ea9068829f008c0ea95e92069034e07280c90252034c06f85af026e0f940dd8141004643d479d8ed7023a116c65f847081a70394094802321ea034caf48ec281a7116c01180c3023a57a479440c981ca04a40698155019240540a7802320d9053e011827720ed03260698155025205640a7851901921cec1794159804641da0a7c0d30252039487a80df0a9e00d40aa821b0cd649a4458802302ea3cfc411906d023611cc09c91931675032609480e501a6008c28c845120ee43d428c85310ede008c0aa80df0a9e05d401a873b151e2e2c5a2819103522e6c5f380a901920ef440c917d105a44140ad8159097a116c2808c05284e1e1460f85770ae60e0483c40d3825203940698023029e36f40bb414f829e04a401180e501a6405405384a71da60c2c835414f8252034c072814f1b7a008c0bbc5af01be109c95f83690766368c21a84390e0645a45ff414f8252008c07280d304ee405487a81b51046030a069c14f01a603942d7854f01be05d401a8a9b23262c720a7c0e521ea04a40a785190656087401181b5104652a20a7c129029e008c10c903907363b5a0a7c1290436049c8dc842f2951034e09480d30656008caf48ffa81a7064c094802301a641a481c8ed708b60902069c0e5025243d40118193029e037c2a78175006a208c868811b101249a444c88b108e6167c46e881d01962cec09c84511da605dc069906a83c32eec8c98b3c8327146422881290046039487a817703260cac7fd8eb51e3640441fd94770a0247d47a5417786d205da0c9c2191046008c0c993672071064e011873b05a6359c761855f207505de2d790f508d20e4c18480b5084630a4224414f9d0e3ca4af18f3a825304a40a792f31f8a3f4400d815180563f8c75381771d15053e09480e502a2044c0a78c210a0e01fc80681e0829f054409480e503de064c840811d029d064e24e81ee82a304a40728151184201fc10c8193112200ac8468ee5047e0b5a0c9c507027240320a8c129005605441048ee5211a064c9c590468327064ca3a420982a204dc06f80e50b5e153c0ba803504b1064e40090b3213a41920a8c07f043204a497980e5025200ac0d181512652064a0a8c03f0412009c057c0250bb1009e82e82991db90096013801b00ca200485e90b31012) (ReplayFast.packedGroup 6 0x2ea03dd5fb00a5009622a94bc800f0094003804184da3f12012c041004e011c24e80270d22001c0208025008e188c0578cd300f63ab475496751d0101ee01195e31fad00960138047015a00ac03d80251fb902b601380470d22009c01280af1fb902468e2919b00f3116475740418082001c640801b00f200ac30e822b2686073c2e38855263a116c7574079804601e410f8fd680f3006c8e289071d5901060038027004a3f74056802b00f23f82012c04100363f440a893891fc1001e0128027015a009c00380250162011c01180af1ad60242058c025004e011c05680071ade00940138091015f14d4a0289230cea02ba048c13901be381c2da85352d6e3374ae684a30eae1f3c3a582b52bfa1aec0dd94e726fe3dca03dc44f0eb616d429a8235184255541ed8bad2632142c2848c9d0fbe1bbcaad4007804a009c056800700f600ac0118090815f094409d85b50ebe0f943ef86ef071e455a03dc00708b600ac03d40ad8a6a011c34885b50159001e01280270a6a011c2da80070d2202b6227861d045620343ad81172686183c12a85db0baa0734171927121c5001e29a802b015a001caf48ee0815b188c01585b5042e086410e820f00fe370412982510276248c1f280eb071e06ea003c02b29d620048598007046e42dcaf49060800f53ac40090af0c4600ac2da956d042a208c03f8315015a30fc445878b02820afc9658f37000e0c7a056d4eb100242f48598809234e006c1fd890720c2420c9e5854d0fda03bc0a085fb09063d1204fc21d0821010e95196b6804b0094021809f014f008c81a409f8086027c0568024813f027c0218025004e011c22d8023093a3fec09384d4813f029c0128043013e02b60118ec2813f009c012804308b600ac0f980230a6a35ac17880b1013e030a030c21d0206018203dd5e900f502aeaf48c2f26cd022e85a93c48087010c013808b093a011a053c691004d022e01280230086022c048d5e91dad022e00d813701be116c15b8d3d0149012e10c96968087010c0128027008e00ac00d804b042e086430e80ad26860242025c01b29d649a4458804b21ea4714069404b914a11c2021c0250086008c0534043804a008c04d8043004e14d4023804b02ba358469d84850115026e10c821d0655010e0138047004a008c29a80430136029e41182fa81370094025c823009659b4195404b8432008c411804b2951010e06f8011033616dc021803102be2afc95840478d2e00ac34a4025808e009401590451d8a3b048194025808e00ac0138695014e026c015803f004a3b8c76e81a3023a02ba012c09b004e00ac34a803f018e53ac24e906320ba20140d181ef21de0094a51409b804e00ac34a809b014f0864165409b8056009c34a85b701363b7424e880d045601fc10981cf0b8e3c5a04dc02b29d6202440091a72166031c831905d20be08fc9e2971904c6050479b83bb020a455a023c0270d22009c0238697187e026c7959043206640fc762811d043a058a04dc0470b5a009c34b8c3f01360f94053907d1dc241840e38f450a0203ea053c01b2a6e20248d3821d25be501204dc07f03de0864a3a880521de5a34770816320c1011e0138697004e14d42db809b208640cc81f8ec520820874055807f07ca011c42880a6815713ec10e8127040e018c0b988010aae42f4a82409b8b6e03b404d807f07ca02ac10e8dc1016102aea758809234e029e311822919a65014b78823704a6098402881eb22ae0dac0e6409b843253ac40290ef01365a3483e409b8432006c1fd808b090a0b04770908301de35847a2408b824e1762013c02725e6022a04bc44f2051022e013802b014e022c0fc409190aa171c9aa408b8f3a2034451822b0b5a084c9dd81cd0d364494048408980364e4201ec61d045a4d0a013c03d019e009c44880a7011200f401380231dae41a422d942d116249a42e89593065502260138891007a41f401381c70ba200f483e80a70f3a0cac3b787370786022a01ec027112200f2020c11d024e3c3c265807e807b029c01e8041004d00f6013803d1fba022419b8026811317440538733004e1e743b7807f05da049c08780631012201c2c290d90182124201ec027007a029c020c0410ba21cd439980232015010601380a70f3a0104044842717f901060538027084e1e743b78bfc807b010401e818e808300f402080a681130c9404486a30ed102261148b3f064a1da435486a7185900f601385d1014e009c3ce876f00fe1cd41e18be722ea06fa013c027007a02f401e808904da009a044c03d004e578c0118ea4807b00f401382dd007a009c0118ed708b601ee00d919b0ae2215201ed5e9007a009c0538023043a08a403d90370b5a2eec2cb9677206901ee10e859101120bc201ed5e900f63acc01395e9014e208c01e407b804e008caf48ffb004e116caf480a7007b1cd41e180231c5e1e7401e94a92b9a178a01ec76f058e022a013c027014e01ec7e28fe1007a026c7ee96b70e52025a04dc733012f589c94f403d81be04dc15d8d090092085c08f95730162021c01e407b814e009c7f0807f0e6a0bb4b018fc480831e7403f876f2d4d009e0138ee1008201ec076962e80f7009c0208451043a029c07681370576132c3ce8ec51dba3a2400d8733023a553c8d88b8b0b1a182c3b48edf00b23b8a020c0a700fe))) (q (ReplayFast.packedGroup 6 0x1a5401640d18b9a3fa202cc0cd000a01640688feb00563fa4af18ea881a3343c685817508b24a0c45790b301a23aa202cc5ad019a041469280050812165c0b6845100ea1a4c02c85ad02e243d4071813705762ab43b4812d164105c66928399190105b62cb8005019a0064015807908de22c4934888f28ea103c09385c725ae32020b1c45908ae3fc2082c0cd000a01d40828163004605d4640816d1a0633fc7ea82f71d4105b67548eab024e10f20aac14102a9058e01181751fa63a946818cff055643d49fd8f0c820b0f94082413b8d1a1d6cb4e85b10cb253945c485cb0a85042e406827503cd033606680050276216c01588a502c64d740b6810b1d3e576c2c988b1232a49a410b9475298604843b38ebe8217216c00c810b263905b601588a51d363bb494188b126ce49a410b9475298604843b3800c82c705b442d40fb889e03ea09dc0cd000a216c011802b02763b642278507250622c42d292b482bb586c45840ef83ee073a05bc61d016d0336a328005019a03bc09dd6c710b503460fa9115033d033601180d1000a00641fd845910b600fc941931d0b92173c63a88b1115e30cc93490b328ea04eca0e8127090e147443686130442211440e888105860b2463e80cd033d04ee42d813b1da5056e2e381eb26a904ee9a88cac81a32254002c00501a20a02002c0d104da034401180051d4a116c0ad400582760014068802300ea057422580230c521a44010879d1faa11ac7ec877903122cb209dc0d100463a940688079000a008c03a813b02bb4bd47eb413b889618a43488803196a31d45878415005e0bb409d8d5a82b731d42c194b4800b034400281bc81a30344065800501a2056c188815d005e058c0118dfb188653144589269035e5b2c7204163a5ea057e0118e6082b7008c72e4129822a23fa068d46501a103ee3ad868d02510346068800501f601cc0ad815f1d8e3a4c94188b124d24b1409081151d6652c4742415f996a056c22c80171f024a0cac08c75116222bc0f5821724d242cc9628cad022608dc40692b3051a0a2421d8447074e1a3a0adc023207503ee068802320760c4400280d101f6008c0ad8ec3089e16cc1189705258a044c12590290026007c22c801725062abc42188af018a0a1c859939f0371056e0118ec3250622bc85980172b0207ac656823708b2466c10b92b30c4a0566ac592aa81f73b1c826845b003e31d4941957d115e07ac8598cad046e2034825821f2bbe3ffa068c0050622034407d815902be008c0ad415f82b2008c76c802308b231fc63a821f2d963ad20acc5070b4a43e40899245258903ee63280231da6008c07d811f20d103ee011801718ea560410f81eb2bbe402a068c005062203ec011815902be3b6463f96cb01a1057e452831108e200e47df802e82bb0c4401c4159804603ec0ac815ba5ea3b5a0acc0fb003e056401c901f005d056601192f520dd03ee45280231da6419c08f9069296a31d42388237043e22bc68c900b21660c8ca808f3881a3182c94188b124d2461ca1892c50226112c25688032a72152a05cd1a928e2092405c81708183112c2568c8c800b00141408005004a09b40118ea519fe034432f80c102b23c34a0380fa82b3005c28990f5005e048cad882850282471c69240c1804600947528fd5059e0304791802e81a3008c00b8ea5004a3f640ad80d121ea056478640d1804a03420adc023002e007c7ea82cf02fa00bc7918f0c82b35c1488e41558256038c0ca81b9036e16dc0ed9702825b3494399811d1e25030622b858b002e030400b801f02fa329c07d40c185263a0203cc45b00f102c640685dd045632940e74005816203040024009a1660022002d465025a053c99b80231c1e3984011811d0a0200142028f0902a303fc720414f8046398a096c0231cc64cdc7308f09189a3902063d269104a5814a0b4009829a031c004400588b24c7c002945c82531874b8a40c79ef6532a060c0b1018e030208fc2270c3a17744068c3104de4aaa087c085237504162db812c81a3507401740c788b2005ca1780c7005e008c00b93e301a203fc75a40d1805e005c9f180ff004634e469a80d0818f031c01780e3094e236c99b80231e76137494140f3843e023a060c0c101e65194409817501f701a4068858b09f61512054c01708b6165c0f491f080d3005c00f845b298a52d445888af155e560493490b303da4fec03483a10152069a079d46501df008c76c40eb843e081a060c0c128ca204c4148cf301a3005c00f845b298a55f40688aae818351940608e9e81d3008c072ced900563b5a06fc60b0a021164aa6931f116222bc20083ff11964b6429691070e721cbc43d400989f60022069d3190177089c10840b1817602c4065c0231c9d02c606580b081a3079445740cb80464a0c4589269258a049c7fd40b1a8ca401409392c524d222c4a3280b0818f1164a0e40c181e6506205dc02328ca577c0f5903b255e393c00b92832b0222c49568e84816b4b6440040b1a98a3b32057c2b724925b9c7ba956906aa0b9a046c8a3065a004404695fb26a902b62899208804f009c07f8006811f46e42188206804f001c19b8007004e011c21380ed0b6e2afc29a92bf094e0ecc21a843922be35843df8703011e45a456493a5032207242ae408f894e457c21384ef257e10ec04781cb0bf2) (q (ReplayFast.packedGroup 6 0x9601280231dae02ac22d812d007d02ae22d803f0156009405e885b007d030e0a19360814f0014047c1ff079d00fe012800905b9009601295e9007d009601f801b112a009201fc03f0087008c0048ec2807f116cb36803f04ae087422d8005004e00bc6b280a72cee0c84021403f8046002401f8fc30036009201fc0051a9600140ff845b0012088c0ac8625011e00bcb36845b2d4a0c5400292cd0446002410782372b3a171ca3280232076182c01f8f29043e334c7f2408f800a088c0ff800902b2189410782490a661abc03896a91246023a057c131015d029e00480a6811f001400485c2808700240118ffa80130014004802700ee0cdc002403f8c6a116c479858523ea22d4a41806302f611ca004d465000a224400482b10012032401f8009000a010c01380232016023c9bb9068811f0014013821f1a6e4b32021c03f0012001401780231b32402c021810d20d1010e0908023000a06bc10f81fb0206171c9668fd2807f002406482b1271600240119069007e04947e9400980124bcc002403fadbe0012004c009005e0014006c539004d00260048023001a3f6476c907508b63932006c023001216640068fd71dae553445888af24d242cc8658001282d00360ba800908b2008c6b2821d05da4abc20340098012008c76c9075004600340b79070801b008c22d83d12022048c22d80230b3211cc4998cbf066a3cf2004c03f004600348378ed70012097a006c4590b320014aa688af008600241e8822303fe073415b800c8087008c0b78ed4807f11642cc802308e622c44578825007e3b5c63e8c7f07a2048c75a80df03323a1a01fc4590b3211cc45790b30046001449981231aca32fca17821702820004035823703fe07349598441088e477caef80431e1200fc79d404383fe073478d803f856a138a002c03f0086032c0218023000a116c6fd4005829e00fc002802301a2010c0478e5d093e05440a292e71c1e4e0caa38cb31c82046c061414582a2010c011808f1cba112c0a781451c450546021803f000a008c0478e5d093e112c6218c4101a2087423988b1083a12ac93491870b8e175c93880630c76044c9e7408f807e0014011804301a208746b2802f011e162c72f815f0185023e068803f000a08746b2802f0046010c0478150829f00fc002802301a20874021814f1bf608fc551415f8226057ca8f8e5c82bf04741f541458086310c62085930b3a397c73284990a0e4094102958681cb0c8c8f440df88b2182c68f80df028a4882021c03f000a008c0688629043a4aec93488b12b22439c9418043046e501476c40d181a2057c01180d1007e4cdc72740d1807e001401180d12b220392021c8230085034601f80050046034494188af216647dc76b40d1a66e00fc00280232b223b0a021c0170136466a01fc043007e034401195e31cc104b600d936710aa085c95340d1825a00fe00c803f1aa200fcaf480d082bb16cc09c90ff0946038c0dc939707560142068c0d101d104b60118dfa81172acc0a1808a81a3008c0688459008659b473040d188b2010c01f92831162223c00c9367273a02aa021c02b01a2053c0ae80430ece04b20aec0d10046010c0ae955f1c1d057606880231cba5c14a3b404380460344720804b008504b600d9283181e5a5a025c01b00950416451880d06360ebc9a940d1807e008c00c802b01a2354476c40e1807a577a068c257003200ac22c9697275e085c2e3861d041e183c27540cd8432439a03cc11d2b32570a021c0790046010c01f80051c8200bc0a7812103b101e6a328078815359c468c9461051102469ba90d080870244ae68042812b046c02e40438086024403c8005062204e4111885b269e077430e8247049209cc13a92fb00a206dc35680e0808743d403c8091044640a421d80428123024403c885b0009024603c803f000a0254054802b012239cc6ff81c31cb9024600d802b019a00342c5809128c6044c0428602819b00ac0938090815343d404ac02b065e02540ec8e72812b00ac0ec8e4b1c32140470192d505aa171c73e868d03490246a3a81d924d239cc6f48e7680f300fc14040598d22008201fc0cd000a00fc02c4025804a008caa18fd6807f0334015807902c600fc0028409012a1d6c015801908e2303c0484095825a349203cc02b004603347ec8079007e03340028023005e3a942d38fbf035a349203cc03f019a00146108c81089e00ac61290f5090a54f487788b325063c5408d93c280b3008c7eb96211d4900fe0668059007e181c002801900f23d8c7f384572bb64654458821724d2223ca3a8121274e320203cc01900f200acb05941d1ece09a47b240798c0e00641fd8163283a46542378f65042e22c4934949b048a51d4304812728fa320201fc0cd00b2001401f8f63196a3aa2034c09528e900fe01f807900d25b7409193891d5901a632f854f00d23a3a03cc07901525074665403f805600fc054c0a900f250742378ccf1d1e22bc459801f1fda5052054c0190b323da466784591d1e0aaca3a85231865016606681051a4a01643068005003202a47f3845708de22c4447840f01a205b469240a9819a041469280590c1a05d400281712c1611bc0ae801907f6465423788b124d2223ca3a840f0a3a21b43168ead1a36345c0544171800a03340828d2500b205b6204802b025b) (ReplayFast.packedGroup 6 0x27ca328041033e0ba410e829d260e11440d383792432008204fd465013e125200cc1cb03e200620c1c46103060b3c16082bc859f00a4230801b059e048c07a8e051ce90b3e8478bcb1ce1060e7f78fe91c720b3c7b3409fa8ca009c171946500ee114416d81c7052e043408b92190306173416a8021013e16ac91d42db81ce006c230802900d2070c12681f9051203d404281c52cc20cfa034c06900fe08849c4406981ce569416d806885c75194149827905c357a40864279a60e006c23080292cee08e4165827928e90a9e153885b033e06940d382cf03550b7642d819f035206940d381070a2e05c424295b685af319ca554069803654dc03442ab9f520aac84742d5852e045c90c80de8527006c0e180cf05260a22157c1c5038603d412641618946146419882b7026a04f40b5824301462b0455d86150da22b0c0b082ae85a7311409882bb06c10b2e121823926c10a9e23091c282cb095c31b813707c20354b6981bb02ca07f2127c2a70379036e09580e300e2093c06d83f71ac10b268bf838e858f22349d3425387821cec1ad42438486094a161c46107fa21a430493788077009c05e40198586225c00c801f00761fec93491e1042e4e9c04d42c3803247d43ff91e1296e085cac4809a84ef006400f91f50ffe478413b958d00750b066289340857f005c95d81f124d652da0abc3e3002e00ac0e1811905b211940ab807f23f612b406295be857b388471595e91c390ae6b6c807e8563058c0ca90a503250ab62868133010a3dd45509217290e027202ecc6b00b90aae7a9810720dd017602e8d071c290a9e69380d0854b04540a8429d82e202640d44293a062050417481c708c200a4965829285374f2c0a2429989364f5214ac017270d0a4ea58807e85234e1c0964179830a070c0cf810302f1059e042816704aa0b84172424b95b2092c56a425f8036097a147c12102e5090e0a18242851b061411f8c51123502e605c96b28513071c9c3816c850f5b54a0b406fa15e55dc037428583fe088caef80d701672ebc92480b28507049c03f92af04c90a06014919684b732a412d427f8456408207bc44d01ed09ee08292a324b909be13795de84ef0bb48f0427585be092404942718cbe02c4136c0bd0396182c77a85c72372570c03f40b5823a02d488e4269846e087c48d4267a7c601fa131c60b043e4962130d3bf291901860de80610499097e05e8061039501be85990af00de0f6407e425b8c3a089c880853311e109660a0903102ad094e0ab811884a3072c28d81aa80cb087c032424ba6620ea41f64243829a0562003c223000d035e11192490152092412380d68153088c0544005800a154206ec00501b909060028c5e8473001458b4221800a554a10ac0051975084e0028cb6842300146e3420b800a311a104c0051b7d081e0029088840b001462441fb800a32f20fcc0051b8107de0028db080ff001403f41f5800a36d20f7c0051b6d07b60028f9c83d300146e241e5800a36ea0f0c0051b9507760028dce83b700146e841d9800a37220ebc0051b7107560028ce483a3001464241cb800a39aa0e3c00520c107160029082838700147cd41c1800a3f8a0dec0051fb906de0028d08836b00146d641b3800a42020d7c00520f506b60028e688357001472841a9800a40ca0d3c005207d0696002904083470014823419f800a3dfa0cec0051d89066e0028d6c833300146b74195800a41120c9c005210906460028e6c831f001483f4189800a3f7a0c2c0051ec105ee0028f9e82ef00147cb4171800a3caa0b7c0051d1105b60028f4482c700147a3415f800a32e20acc0051e8505460028f40829f00147084145800a3cda09dc0051e1d04b600290628253001482f4125800a396a08bc00520b904360028fd081d300146c940df800a4192068c0051ccd032e0028e6e8193001471240bd800a38d2055c0051dc5029e0028e9680f7001476f404b800a3b72021c005190500fe0028ed0806300146fe402f800a3b82012c0051dc9008e0028ea6800f48d40ac4005800e0014012862901d1001622c8007004a00ac002802304ae009c03b802f00364d9c941931d009630cc10b8c511162171c24292f1007e3ae401e91ca804700bc00d8459000e00148cd8023263a085c14a8ea4805f001c0214009844e4d3c137829a800f0014012800704ae009c03b8030800f00bc011800708b600943148aeb00560024002903b1fb2006cb6e823120d6113c09d90790b3a58eca2e812902260a3c964402f8046001c002845b004a00ac004903b1fb200bc00d81ff046201c405380ab20d641e40e7859729dd00fe9349475022605d401294c3022e5b943ad863d03820a72003c03f000e05d403b8025006308ac00280250c522bac015880d0426183c0e6825505c20b8c018838500f500fe05e8007007e032c068845b01920092068c023001251bc81a403f800e008c012862915d6113c118813b007e001422d800908e604a49838f2881934bf406440cb82ea002400281230242104c0e88ffe819322c4457926921664a1402f40bda50622bc859845b004a001440692cd046e171c03580012639001e01780bd004a0024002800700e208c40ff80230c522bac48c8d6b298a007494888af15f20a2205ec01b004a00240028007046247b2055c68d281d00fe004859d2079)))) (q (q (ReplayFast.packedGroup 6 0x36f40fc80210032071400681cb003e005c0be85250499011600c80c10042011403f821f00ce02b400280550b5a05d406e80a123c22004a3280df057e043206fc623216642dc18b82372c9d028606881250a02188ca3290d10142200206ec2150426053c0a291e108c203ca022c019004203042d684a7188a038c09b91bb29b2582405282bb01060acc30f804480ab009c61a80548183006401080c1001a01fc10f8067015a001407180dd035a06bc12080eb237216242179465294e01d40c48141264a214a06ec0c100fe0b64232801900420304006807f043e019c056800502a2053c12091e101d6066c4008557217a51ec0a240c1804203fc00c40ad8032127c01085b301c65824a6c8920814311a416183170f16011a04cc0ff00fd019e0108f23003100ee0a1814a8043008414b802b0042070ca32818502320282010c02b0132071c04c803b0232037410e80212b3e200485990af024a05140a1920500ce0c54927402181ba026401d8119004200640a280c1024a050ca4a80ad100210b485990af0212019a06ec09928ca043204cc03b023200ac01084690032118404c816d0286045408383b50315026601d811928ca016c10e80992bba053a02dc13b052a02f201dc03b052e00ec01581c700760084289811928ca00ac02d8123021a486410e959f100242cc06f91c702820494a538067046e0394411405b80b600ee08c9465005600ec0e1818501435774064403b82325194015803b0142033ca9a81ca814300ec09185190042144ca3280770056028410e959f02e620040a090b3238e42dc11b80e500fe03741f9876f24a5028601d81230a32118401085130232519403b802b017a5064a538801028242cc8e390b71a4a08dc39980e501ba2c0a01dc02b00760284126403b8252118401081190032087431191bd01a24aec48d8809100208dc43f90b300764f2a050c0a1004104a6a328021014206f201dc14101ca00ea08cc01928ca0e4202dc05b022d042611b91eb01f90306089811502a2112ca3f40ada94e049201dc07f0056093410f8513015a471c01d40a18bca006201dc1b3062a00ea02dc02108d20ed400c404d8b4a0302010c019004201341f1805b023a05dc44881570191016e02682430042046402d83e308ca00ac0e182d9021201fc10e96b50309016e026824302d6008408c801902ee224403981f2809b0064253808501b2063401082970042006401581c303aa338c25380d902ee0134064811908ca529c27d801700be200440287fd00b601fc0758557217a51ea02dc183052d013604280e72382044c02640218302016c0d68017004205649c381288043060402d81ad005607140f78019094e03640d7948f004201fa02dc18103ea00ac0e281d7003222440d78123009a05640838128809b129c8af85c7257e10ec21a8891084e039c042839f014201fc0e4823b00b61624162807707661a2c381804d274906060158019029a0604039817f02d608840f98115047205840a841f388ca2a740f9818a84430534232802b05a2072c0a78109043a519405e41f388ca00ac09e807f0336072c00b8bb103e25194067419b88ca0b64a53814e82ff129c04280d902fe063608982210147028c15b807e82ff053423284a703160b4427d858f039603ac0bf418ba94e03420c0c0191122066c0c5818102460a920c5c019112200ac0b6824d020e071a0c0c019112200d40a6840903e6163c28b824f100220d4464824503160634af6800105ea1ce40c0424fa1665c6414d41f3829a0544282814b022d066e00c92bf0872129c8af842701ce021418180a102260724885805b003a01dc8f2880f24d24ae403141839bba497c0c24181891e15920bfd48f00fd052e9e5880f104a4e1c08a916e81e72d2c1868eb680d33c7409d4021a832201c86c88050ffa2004859880910fe048c00b801f043e1cec8dc842f0862529c0a5958501d614bc0c0817f06be00dc368911680330084015801903e606a403481ab28ca5774020406980d251940134003823a00a40be800305f901a600c81a908c2008401581f3033e01a40d580730852005caee9387008205c4079845106f20a9a079c017206204cc0a08aa9176204840f596d300fd01a600c819f0352008401581f300d211440d38123020e05c40798041043a05cc1bc814d034903ce00c81a9033e01a40d3810702e20084015845101ce06640f985350d16068c59180f300fe0b4c16e40698032067c010802b03e64c1ca32829d043a010201dc12129b9006600c802b038e066c1704019805601a442d8027007657a400c403b819e00ecb468277112d01a6230801b004200ac0c1819b00ee011c2d5806908522c2412795e90386072cb7c8e04849f006c0c280cf017a5be49c440698336060c00d802b04f2114403495e903860de4144419b8056216a0c1c02b10b60a7c0cd8183049e57a40c2812327110a7e015885b0052118400d827900d257a4157406980d2033a149c01b0526141c2d291cd10022234a758217274e0bb20cdc0770052118400d84a302c20b2c06cd39701b23a42010c02b0041027e09094a68043008404f819b1afa35a461e84612bba249435a8cf7294d066e04f80211a8e095c24a409f80420a7c15180e70c7e027424281130336352c9819475100242cc2e682d68043519424a9465004e) (q (ReplayFast.packedGroup 6 0xdc983800f011e59dc11c803d28ea2004859846704ae352c01a806b01120a5a01ed67700fe003c0479307112206a40b8819f0c72203c9348095089e042a01bc00f011e4c1c44882571a9607fcb3b8239006e0664142403790b64b5411892a48033006c061400f81ce009c01e8077045600f401b84090032187400a800f2686014a01ec027007a00dc2048179009e015c0868045019d015ea7588012166040c060404f8036013c10e809b01164abc0b6404f821a033c9c382ed255e04ea01ec037007a013c2048019043a081a027c037081200640e0403d806e53ac40290ef08120064b4682068073577c03f4037806e009c03b833700ce3b040d44037804e01dc19b80408067005c00f87fb101e546a00ac80d0c1e00540f182548003013c01b8001002e03642338033007200f4a808153201e203ca5381a7111e001408a95c302ee171cad49652807b00cc06c8001006e013c01c801708ce197c0a8815f03f601f4168880d114608ac1f18237075e4adc407926900be0014ab980d503fa00f201cc01708ce0d04253803902a205b416893e301320f8a01cc153201e062c00281152ca605da019c057006600dc0008017003e0364233803900e605841654057809e00dc00080d908ce197c251805d00fa54044079269104a015c18a809500fe0adc11495df027a0e1c0cb820c812b434408d947505d101f601b8001002e007c06c817102da304444a813a80bb128c30e880d114608ac11b83af05420c5495b880f24d2209402b81fb02e251d4089827b2c5e577c0ef92f880af054c282810101fa01f4089811b0145013e02b880f24d2013c0d7803702b2000400b801f01b2197c02e8189182240240e2808781c201fa02ec4a303ae07d402e824704924be4b1783d700fe044c8689475038a047c0d2405d83ae07d4959880d0c4a0714868805f00fe044c14c8c9080af013c0d784a3006e000406c8467256e47dc96082370312090c95981390b663ac2027c03702b2000400b80d908ce447440090b3256e47dc11b8189256634643048315016900de00080d908ce00dc03f813128e60c8c22395d328fa050410b93d3258100de01b804f035e000400b80d908ce049c02f880121664adc11b880d27c6071201bc037009f573425040378002005c06c865f009e06d40fb8085006e038c791812b034e4da404e88db056a125c02b824d0a36018202bd55b101a08ac11e935501de02dc13582cc806f013c0008017003e036423381772bde0534407881124d21ff404f807f23c2085cad280c52b1200da027c001002e0364233865f09f60b4402e807f024e529c02f81411002201c8fa90b321b24d948fb8477046e015c027807302f602547a5808701a6070a04ac3fd052d021e2338f4b2332070c330868d1659013e00082d1024e005c02f880721b211dc02781e103ba3c8c75081a2809f000416880d908ce049ca538141002e017c40090b323ee201c86c847700ae04ac23394a70282013a02bc075030a3494071805680bb000416880d908ce313413e828c809f038c07c400388ee16341304001835a0364233804f01920534000807f010e04840d5801b26c200a40924001835a013c064814d00e6000c05e8c4d029e05ac02e8115213604f440080d1282e031c000880f23c9021e253804f019206b40438d5f02fd021e02780c900fe04840d6814d00e6000c05e80d908ce053c0b5805d03361414236813f0396145407d80ca809f000c05e820b040a06b402781ab1e46053c041807f05b2047c0e54083894e038c8dd8225026e0aec0438083014a48cc7e082b301c9013e00180bd035a102400d82510c3a089c027947d1bb2053c80780d0809f06b403f80bb029e025402740bb80fe000c05e840904a206b4079812b0176573406840bb87f6000c05e81ad01b2119c32f812728ea200440390b31dee43640368477046e198406580bb0d1a4c645c640f381c605040a9814f1e4604ac6269031136606ac07c807f01a213e400d81d30195000e001825700ea06b406c815d01a203ac40090b32e324f140aa814e81d7095c13881ab050651d2001c257035a03640648ff9101e49a4001825f039606aca4a817f029d000e06c81ad029a197c1058205024a11ac01480eb029e000c8528115068603440d58219057103ae30e820b040a03ac0d584a701ee339a075c4672596557c03f40b1823e02c206cc02101e6063c075802101b2064c0ca8465020a07b412c82b1294e52c4090807e820b128c2d9813902ba5adc47d80750a36081c3b3810481eb1d9c0c340f381b203ac010842b002e007c0c98211032a119407a900f03da058c750812704fa01fa06cc0eb0042005c00f80d901e605f40c940f381d6008406c80f1002e007c253819303d2063c232815323f6031401c95bf059503660b180f3094e3c8c06c818e81e7005c00f8f23032609740f640eb80420642072c53305cd037e2c29720811b182c10f90c680d72034451823704920c5403590b72b3a007409280e9028a023400a40dd900242f46bd40c18042081c11f90b7038d02b695b90b70249028642d82e880cf00640ca4055902e4c6a022c2812d190046042822711462034194801124920e32010c02102ea00640158067008a08240f2816d014201540e581c7003e118480a824d002e047471e805e8143019c015804502da) (ReplayFast.packedGroup 6 0x4064646811300be200485991f7021a016c0c2400984ae0c4400f800300023114008800f08ce001c22785a5094640a4646902502d21d3c00a8009028a0a5c00c81a8801300440018001000e16942279029094632340b4825706223114812874f002a10a403980f5002e003c32f90c50bd207ac58685f50151001e0028011001e119c08b969900aa2282002c00f08ce000c0028007017a08fc0758801216602b2003c003000a001c0a7850104ca00440078467044e008418a800900de0aa44008e9c8013001c00d80050006053c01088f9002218741138533000205040a180c90b5a038c2c08ac90982203413f81e70492080c88780090cba09cc18940219146004200dc003000a001c0a7801b0192041c092401b8022000c002822d000e053c2808265001e119c00085ad01c604dc00d880100de05040dc81bb07c201d200dc003000a001c132820b040a003c0759475017a020c0d540078022228c00381410006000400290f50192082c1028c450022003c233832d002a06aca48880121664f1403693510179001e001800121ea511c1968003000a00440008c45040a082c00a80070355005625384a4800f000c09280c9000e003a002c011001e119c0028021006d001600a8011001e119c01a80150036000c00090f503f6038c2d680170a32203c934805f02ca001201bc01b07c6005400b8011001e119c626807f024e017c40090b3006b4d4495b401b801e119c00b911d100242cc95b8237002a4d3c0084015802a005c008800f08ce00d409d801b223900d600180150022003c233800121ea0614010d41900372004859931a802b004400784670cbe095c11f891b0432021a008c01b002a004400780030002033c42d82e9009a40540e3816d1b02070a00cc1150031006e00180010022141c00785a50042006c02690fb024a053c6c080c8803700540018021017a00440d58251003603240929387029e3134818807f0282087c1474021801e000c00080110c16005c0198429004100ce2d284a30a0e112c40190f9204a171c089813d0e52017c03f80df10110086010800f002e0054008916b008206a486292d1044607ac11b95d68043003c022801510b6043200ac015001e119c11f821d12363bd42e3825700060044401825f0355005600181cb001e22ac0e34011801e000c0008011002a007c00b8021047e47dc608880f24d2005c32f824d00ea36f40fc8691223a2b8c0b3816c8043000c0008c45002a005c008800f0092033c03081b727c601fcb7d95c3064a01a42ef8040802b0044007800304da0342008c011049a000c0688017000231140fb82570622003c2338895034e129c0498275046e091c05692f9101e31841eb4011801e000c0008011002a182c01096fb237201fa010c003001e0054305814f0a0235340648251024a353c47582630131005600181ca8023003c23380030002004462281f9002a070ca0c880121664adc11b885b01260ba200ac1f9002e003c2338003000243d40b6911d100242cc95b82370142311404940118022146c00180010b5a003c00b80e3002a129ca6c82570c6e020c13340158006000487a800f002e05c4280911d1002353c0d44011802e003c23380030002311442d8011048a200485992b7046e00540a481d50126067a00ac1fb012605c2008c003002e003c00096fb04cd003e001800100420644108842b001e019c008818f0946141c2d2812d002a11840f68033228649a442d82072576070200ac175000600040108011031e1694251800f00ce064400b812d270e058c6468435089e216c14940118042000c0c8800f00ce0044a48880521de00548708206802b004409180030042003c03381911d6e4b540f581f10b8e350c0e04011801e019c01080030322005c00081ed21ea058c88e811d100a43bc8708eb725aa056c103400f800600040108191002e10ac108800f03da04b480a90f508c2063c0b1911d24d200ca007c0210006064400b800f0522058a007c021025a00840018191000201340c79419100242cc404887f0246144c0428461294e050408896e7062a01fc00781c1002a026c12980c0801f118401084a70006000462281d903225bec03f8d5f012609a41034003801e008400181d9025a00d40ca8891001a063c0f681070022058a01ac021000604b40ec800f04ae352c00d8011050a058c038938703d9001e06e94908007003c01b8003000e00d40ff928900e2095c6a596d300fe049c01d81fb01ad00ee06d812b1ac21ab437786f109a2136497785bf03b500d60a881f701b5001e0018037001e001c0a881f70023095c6a582230165001e001800f04ae352c111800703aa02cc1f14007801e4b342e38223000607fc23382571a9600d409195df249201fc003803b25e601ac407926928ea066400881708077095c6a581f9098e05b2003c21f21560232001c00f259a088c0ff81cd0dc603c412b8d4b2492000c6228007050a48cc02980710a660b2412483cd05cd001e007822301e207fcaef81a10d5a09fc97d844108764afc0034003801e07fcaef807f01e200dc01e82df03ee075c07480510a02000c01d81db1f6e075201ec0f1001e07fcaef800500fe088c92482571a960a14038813f02d6090c0df8b47043e0f3412d82ab05d242940e14037801e00dc01e804f10b5014e91992b2809f))) (q (q (ReplayFast.packedGroup 5 0x43c013400b802e2004857800b04ce00d4014846309f6182c00b803702ea048c6a08039004e04c4017403781fe008a01ac3fb2c82598a016c00f09f6002400b803500321634016808100fd00b601a800f00360094004938b0032153c014802d008e08cc1fd8037258e1824137820e806f005c1634035803600d401b80292abe01e40134037803600d43ae801f0002113411a85dd1abe4dcc32d4035803600940048035016200a201ac07f024e51d440090bd2d320072007c01d0012005c0128021001e008c1439698801f003c03f8229007600d40018009002e5aac013811d00be201487793a7005100d601d800f00fe5aac013811d0006002400b801d006e499c008400f801e006c01a811f007900d6007801b00560cc42d6803d21ea09fc1018035003100f6007801b101a08dc0018009019a0042007c21f00761cec09380030012005c0218011001e46c201dc03d000e00fc008885b007500f601f8011000e03ec01e403f807e011600d804380060024020d5dd003900fe0038507007a4034610812f00060024013807f002e402440287fd24be007201ec0070006025c00d90150052146c945403ba02a00a201cc00300e500de00f8001010500d60018009004a005c00e879d005200d4b4c85e90852226c44f888f0fde038c118840d0c02498a01ac0030012009445580108017002cb20403180060022017c05f126e4dd2000c00103a100a6000819c804f00040b74025800202aa011c001014d0086000807a803f0004021401d800200fa00dc001005d0066000802480230004011400d82660ab4553400380320004001807f002200bc00680230b9a067444884270516012a00cc001001a008c01380a7000601fc008802f0436048403188090b0a596402588912bd20672001c001000659dc02540038002003401380a702460044017800327120672001c00d00060cda008c001001a009c053801100fe008c10c8003078200ac11592fd049500560b58115028e04f454e401180560384006c001002200bc9798001033a4b342e3800d25a9004600881ff002900460088809001a018a008c1ff0022005610f8038801f0004305800e802300042c29465259a5794055400d800200340e88043022a0484091816f00fe012c286822f015d003600081ff014e01c4076800d251e067401f801d10b600ac11880ab154a073a007d465015500260008030800f000402540058b6612ba001c077004e01d2000c011001e119c0018001000a311400380d1040a082c283844f0b4a128c8a19025024a3234064874f0052053c00a80190355001e00480170022003c0018001000e113c2d284a32052) (ReplayFast.packedGroup 4 0x5094013811b00ca2004800801c802b002c24f8006800b002c003800d0896007c000942b093e00143a986b709f900360058007001a0044011807f002a02e40134015804601fc07880148047003c012803900460084231800b000e00b4013816b0a0a051c49d802f003600cc97a80288067003c012802108c600b4013850502d600e40118147127600bc00d8121001a004400580071566201c41c838301f60062017c60b012100b6011800f004a048401c8031002e0084231800b000e00b400d860b1d2240c47fe8133017e4c640178aab0ab62ad2016c00b000e1434011800f004a048401c80211ffa04cc98c8ab50ef252b400c400d8072008c005800704ae00cc03f8219078204840068023006601fc0108219005a006c01c802702d6051c1158ab6806700b400d955f002b00e401180210016001c00a8026805b003c01280230c16008401880172a6e2004afc80271012161410e862904ae00b403f96c100b100b60058135000d00ae9738026801f003ca328010801f00ac022400b801e00440188003001600ac020801a801f000ca32800a8013002c0128009000e003c00d860b002e01040088895006600a2007c0250016001c00492f50b4a113c2838029256a080400e400b801e0024012802d006a002ca0c802900464b14093811d00fe)) (q (ReplayFast.packedGroup 2 0x2c00385b30022007c000813902ba2fec1188013268a06c2008c00b000e0034001807502b900160078025003600140148031001a146c008821d2345001600780250036182c0068031002e002c003800500fe087c00a801d00321cd48d8811b0055007600780250016001c225860b001a00c400b80210b6a) (ReplayFast.packedGroup 0 0x18001001e0022000c005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42720 : (runProg 6 (evenMask 217) (s42720,get4 s42720 0) p42720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h36 h38 h52 h56 h71 h74 h82 h85 h99 h104 h108 h116
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s42720 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,Z7692,(R u1 Z3 1)⟩,⟨(R u82 Z1029 82),Z4440,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5788 u36 36),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R u52 (R Z2668 u36 36) 52) u56 56),(R Z6745 u71 71),(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R u52 (R Z2668 u36 36) 52) u56 56)⟩⟩,⟨⟨(R u1 Z424 1),Z3613,(R Z7807 u104 104),(R u1 Z424 1)⟩,⟨Z1244,Z4688,Z1244,Z1244⟩,⟨(R u121 Z2106 121),(R (R Z6137 u71 71) u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2856,(R Z7056 u71 71),Z2856,Z2856⟩⟩,⟨⟨(R Z644 u5 5),Z3833,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1422 91),(R Z4856 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2285 37),(R Z6458 u99 99),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u108 Z3094 108),Z7302,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z787,Z4128,Z787,Z787⟩,⟨Z1544,Z5176,Z1544,Z1544⟩,⟨Z2431,Z6560,Z2431,Z2431⟩,⟨Z3233,Z7447,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3439,Z7720,(R u1 Z90 1)⟩,⟨(R (R Z1117 u18 18) u21 21),Z4508,(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R Z1787 u36 36),(R Z5882 u71 71),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u101 Z2740 101),Z6783,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3651,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4753 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2155 108),(R Z6168 u71 71),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2929 57),(R Z7107 u71 71),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u6 Z685 6),Z3875,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1477,(R Z4887 u8 8),Z1477,Z1477⟩,⟨Z2341,Z6486,Z2341,Z2341⟩,⟨(R u121 Z3143 121),Z7348,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z813,Z4192,Z813,Z813⟩,⟨(R u27 Z1570 27),(R (R Z5378 u36 36) u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2460 u44 44),(R Z6590 u99 99),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3267,Z7474,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z173,Z3527,(R Z7743 u104 104),Z173⟩,⟨Z1168,(R Z4568 u36 36),Z1168,Z1168⟩,⟨(R u101 Z1896 101),(R Z5994 u99 99),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2790,(R Z6830 u99 99),Z2790,Z2790⟩⟩,⟨⟨(R u91 Z558 91),Z3718,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1365 27),(R Z4775 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2203 108),Z6282,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2948 57),(R Z7127 u71 71),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z724,(R Z3992 u8 8),Z724,Z724⟩,⟨Z1510,(R Z5020 u36 36),Z1510,Z1510⟩,⟨Z2375,(R Z6503 u104 104),Z2375,Z2375⟩,⟨Z3181,(R Z7371 u104 104),Z3181,Z3181⟩⟩,⟨⟨Z829,(R Z4276 u36 36),Z829,Z829⟩,⟨Z1620,(R Z5544 u36 36),Z1620,Z1620⟩,⟨(R u121 Z2516 121),(R Z6620 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3297,Z7642,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z3569,(R (R Z7773 u99 99) u104 104),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4628,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z1971 37),(R Z6106 u71 71),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2821,(R Z6853 u99 99),Z2821,Z2821⟩⟩,⟨⟨(R u74 Z603 74),Z3763,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1390 91),(R (R Z4816 u8 8) u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2264 108),(R Z6317 u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2980 121),(R (R Z7149 u71 71) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z754,Z4052,Z754,Z754⟩,⟨Z1527,(R Z5128 u36 36),Z1527,Z1527⟩,⟨Z2401,Z6530,Z2401,Z2401⟩,⟨Z3201,(R Z7426 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u91 Z971 91),Z4352,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1646,Z5736,Z1646,Z1646⟩,⟨(R Z2588 u116 116),Z6672,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3314,(R Z7664 u104 104),Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3378,(R (R Z7697 u99 99) u104 104),(R u1 Z11 1)⟩,⟨(R u85 Z1072 85),(R Z4456 u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1712,(R Z5848 u56 56),Z1712,Z1712⟩,⟨Z2700,Z6767,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z443 65),Z3619,(R Z7815 u104 104),(R u65 Z443 65)⟩,⟨Z1248,Z4704,Z1248,Z1248⟩,⟨Z2134,(R Z6146 u71 71),Z2134,Z2134⟩,⟨Z2889,(R (R Z7060 u71 71) u104 104),Z2889,Z2889⟩⟩,⟨⟨(R Z665 u69 69),Z3841,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1426 91),(R (R Z4861 u8 8) u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2307 101),(R Z6464 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3106 57),Z7332,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z796,Z4144,Z796,Z796⟩,⟨Z1548,(R Z5187 u56 56),Z1548,Z1548⟩,⟨Z2435,Z6566,Z2435,Z2435⟩,⟨Z3240,Z7452,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3449,Z7725,(R u1 Z101 1)⟩,⟨(R u85 (R u82 Z1126 82) 85),Z4524,(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z5958 u71 71),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2753,Z6788,Z2753,Z2753⟩⟩,⟨⟨(R u27 Z518 27),Z3666,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1329 u18 18),(R (R Z4758 u8 8) u36 36),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6246,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 Z2933 121),(R Z7112 u71 71),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z694 u10 10),Z3881,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u85 Z1487 85),(R (R Z4898 u8 8) u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2350 u38 38),Z6491,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3158,(R Z7353 u99 99),Z3158,Z3158⟩⟩,⟨⟨Z817,(R Z4216 u36 36),Z817,Z817⟩,⟨(R u91 Z1584 91),(R Z5412 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2465,(R Z6600 u99 99),Z2465,Z2465⟩,⟨Z3274,Z7480,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z177,Z3539,Z7754,Z177⟩,⟨(R u85 Z1176 85),(R Z4584 u36 36),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6000 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2794,Z6836,Z2794,Z2794⟩⟩,⟨⟨(R Z586 u10 10),Z3742,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u27 Z1376 27),(R Z4783 u8 8),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2252 108),Z6289,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2952 57),(R Z7132 u71 71),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z729,(R Z4008 u8 8),Z729,Z729⟩,⟨Z1514,Z5065,Z1514,Z1514⟩,⟨Z2379,Z6512,Z2379,Z2379⟩,⟨Z3186,(R Z7376 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u82 Z924 82),Z4292,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1626,Z5606,Z1626,Z1626⟩,⟨(R u52 Z2544 52),(R Z6624 u104 104),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3302,Z7647,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z3575,(R Z7784 u99 99),(R (R Z322 u5 5) u8 8)⟩,⟨Z1229,Z4644,Z1229,Z1229⟩,⟨(R u101 Z1998 101),(R Z6121 u71 71),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2830 u56 56),(R Z6858 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z3809,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1394,(R (R Z4828 u8 8) u36 36),Z1394,Z1394⟩,⟨(R u108 Z2268 108),Z6332,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7161 u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z771 u71 71),Z4080,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1531,(R Z5144 u56 56),Z1531,Z1531⟩,⟨Z2407,(R Z6534 u99 99),Z2407,Z2407⟩,⟨Z3205,Z7432,Z3205,Z3205⟩⟩,⟨⟨(R Z985 u81 81),Z4380,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1651,(R Z5749 u56 56),Z1651,Z1651⟩,⟨(R u52 Z2600 52),Z6701,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3319,Z7675,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3385,(R Z7703 u99 99),(R u65 Z27 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4472,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z1737 u38 38),Z5852,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2712 37),(R Z6771 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u74 Z491 74),Z3635,Z7835,(R u74 Z491 74)⟩,⟨Z1252,(R Z4716 u56 56),Z1252,Z1252⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z6152 u71 71),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7071 u71 71),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R Z670 u69 69),Z3860,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1430 91),(R (R Z4865 u8 8) u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2316 101),Z6472,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3117 57),Z7337,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z805,Z4160,Z805,Z805⟩,⟨Z1553,Z5191,Z1553,Z1553⟩,⟨Z2443,(R (R Z6571 u99 99) u104 104),Z2443,Z2443⟩,⟨Z3257,(R Z7458 u99 99),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3463,Z7732,(R u65 Z117 65)⟩,⟨(R u82 Z1134 82),(R Z4539 u56 56),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u37 Z1885 37),Z5968,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2771,Z6819,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z541 91),Z3690,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u82 Z1344 82),(R (R Z4764 u8 8) u56 56),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u74 Z2163 74),Z6256,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2939 121),(R Z7117 u71 71),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z703 74),Z3886,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1500,(R Z4902 u8 8),Z1500,Z1500⟩,⟨(R Z2355 u38 38),Z6495,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3169,Z7359,Z3169,Z3169⟩⟩,⟨⟨Z821,Z4236,Z821,Z821⟩,⟨(R u91 Z1591 91),Z5443,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2473 108),(R Z6608 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3283,Z7487,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z187,Z3545,Z7760,Z187⟩,⟨(R u85 Z1187 85),Z4596,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z1957 u70 70) u104 104),Z6018,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2798,(R Z6840 u104 104),Z2798,Z2798⟩⟩,⟨⟨(R Z590 u44 44),Z3750,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1380 91),(R Z4797 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2256 108),Z6304,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2956 57),(R (R (R Z7137 u71 71) u99 99) u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z738,(R Z4024 u8 8),Z738,Z738⟩,⟨Z1519,(R Z5084 u56 56),Z1519,Z1519⟩,⟨Z2383,Z6516,Z2383,Z2383⟩,⟨Z3193,Z7387,Z3193,Z3193⟩⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z4308,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨Z1630,Z5661,Z1630,Z1630⟩,⟨(R Z2566 u18 18),(R Z6628 u104 104),(R Z2566 u18 18),(R Z2566 u18 18)⟩,⟨Z3306,(R (R Z7652 u99 99) u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z396,Z3589,(R Z7789 u99 99),Z396⟩,⟨Z1235,(R Z4659 u56 56),Z1235,Z1235⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z6126 u71 71),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2839,Z6871,Z2839,Z2839⟩⟩,⟨⟨Z618,Z3816,Z618,Z618⟩,⟨(R u27 Z1398 27),(R Z4838 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2272 108),Z6342,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7171 u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z775 u71 71),Z4096,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1536,(R Z5154 u36 36),Z1536,Z1536⟩,⟨Z2418,Z6545,Z2418,Z2418⟩,⟨Z3209,(R Z7436 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u52 Z1008 52),Z4404,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1655,(R Z5773 u36 36),Z1655,Z1655⟩,⟨(R Z2642 u116 116),(R Z6732 u71 71),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3331,Z7680,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3432,(R Z7709 u104 104),(R u1 Z39 1)⟩,⟨(R u6 Z1109 6),Z4492,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R Z1761 u66 66),(R Z5863 u56 56),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u101 Z2732 101),Z6777,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u74 Z501 74),Z3642,Z7852,(R u74 Z501 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4732,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2148,(R Z6162 u71 71),Z2148,Z2148⟩,⟨(R u57 Z2915 57),(R Z7076 u71 71),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z675,Z3866,Z675,Z675⟩,⟨Z1470,(R (R Z4879 u8 8) u56 56),Z1470,Z1470⟩,⟨Z2329,Z6482,Z2329,Z2329⟩,⟨(R u121 Z3136 121),Z7343,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z809,(R Z4176 u56 56),Z809,Z809⟩,⟨(R u27 Z1560 27),(R Z5276 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2450,(R Z6580 u99 99),Z2450,Z2450⟩,⟨Z3262,(R Z7463 u104 104),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3472,(R Z7738 u99 99),(R (R Z163 u8 8) u36 36)⟩,⟨Z1154,Z4552,Z1154,Z1154⟩,⟨(R u101 Z1891 101),Z5986,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2778 u38 38),Z6826,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z550 91),Z3707,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u82 Z1351 82),(R Z4770 u8 8),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R Z2193 u44 44),(R Z6262 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2943 121),(R Z7122 u71 71),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z710 74),(R Z3980 u8 8),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1504,Z4914,Z1504,Z1504⟩,⟨Z2368,(R Z6499 u99 99),Z2368,Z2368⟩,⟨Z3175,(R Z7364 u99 99),Z3175,Z3175⟩⟩,⟨⟨Z825,Z4248,Z825,Z825⟩,⟨(R u91 Z1598 91),(R (R Z5469 u36 36) u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2485 u104 104),(R Z6612 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3292,Z7637,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3563,Z7767,(R Z191 u66 66)⟩,⟨Z1202,Z4612,Z1202,Z1202⟩,⟨(R u37 Z1961 37),Z6024,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2803,Z6847,Z2803,Z2803⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z3758,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1385 91),(R Z4802 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2260 108),Z6312,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2976 121),(R (R Z7143 u71 71) u99 99),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z747,(R (R Z4036 u8 8) u56 56),Z747,Z747⟩,⟨Z1523,Z5100,Z1523,Z1523⟩,⟨Z2392,Z6524,Z2392,Z2392⟩,⟨Z3197,Z7396,Z3197,Z3197⟩⟩,⟨⟨(R u27 Z941 27),Z4328,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1635,(R Z5715 u36 36),Z1635,Z1635⟩,⟨Z2584,Z6663,Z2584,Z2584⟩,⟨Z3310,(R Z7658 u99 99),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R (R Z404 u71 71) u104 104),Z3595,(R Z7796 u99 99),(R (R Z404 u71 71) u104 104)⟩,⟨Z1240,Z4672,Z1240,Z1240⟩,⟨(R u57 Z2070 57),(R (R Z6133 u71 71) u99 99),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2850,Z6881,Z2850,Z2850⟩⟩,⟨⟨(R Z639 u5 5),Z3823,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1402 27),(R Z4847 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2276,Z6452,Z2276,Z2276⟩,⟨(R u52 Z3063 52),Z7297,(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨Z780,Z4112,Z780,Z780⟩,⟨Z1540,(R Z5168 u56 56),Z1540,Z1540⟩,⟨Z2427,Z6552,Z2427,Z2427⟩,⟨Z3219,Z7442,Z3219,Z3219⟩⟩,⟨⟨(R u82 Z1018 82),Z4424,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1659,(R Z5782 u36 36),Z1659,Z1659⟩,⟨(R u52 Z2649 52),(R Z6738 u71 71),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3351,Z7687,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,Z7694,(R u1 Z5 1)⟩,⟨Z1032,Z4444,Z1032,Z1032⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5829,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R u52 Z2669 52) u56 56),(R Z6746 u71 71),(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3614,(R Z7809 u104 104),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1245,Z4692,Z1245,Z1245⟩,⟨Z2112,(R (R Z6138 u71 71) u104 104),Z2112,Z2112⟩,⟨Z2857,(R Z7057 u71 71),Z2857,Z2857⟩⟩,⟨⟨Z647,Z3835,Z647,Z647⟩,⟨(R u91 Z1423 91),(R Z4857 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2287 37),(R Z6459 u99 99),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u108 Z3097 108),Z7304,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z789,Z4132,Z789,Z789⟩,⟨Z1545,Z5177,Z1545,Z1545⟩,⟨Z2432,Z6561,Z2432,Z2432⟩,⟨Z3234,Z7448,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3441,Z7721,(R u1 Z92 1)⟩,⟨(R u85 (R u82 Z1122 82) 85),Z4512,(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R Z1788 u36 36),(R Z5918 u99 99),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6784 u99 99),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3661,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4755 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6234,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u121 Z2930 121),(R Z7108 u71 71),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u6 Z686 6),Z3876,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R u85 Z1481 85),(R Z4888 u8 8),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2342,Z6488,Z2342,Z2342⟩,⟨(R u121 Z3144 121),Z7350,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z814,Z4196,Z814,Z814⟩,⟨(R u27 Z1571 27),(R Z5381 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2461 u44 44),(R Z6592 u99 99),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3268,Z7476,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z174,Z3528,(R Z7745 u104 104),Z174⟩,⟨(R Z1169 u21 21),(R Z4572 u36 36),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1898 101),(R Z5996 u99 99),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2791,(R Z6831 u104 104),Z2791,Z2791⟩⟩,⟨⟨Z560,Z3719,Z560,Z560⟩,⟨(R u27 Z1366 27),(R Z4776 u8 8),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R Z2222 u99 99),Z6284,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u57 Z2949 57),(R (R Z7128 u71 71) u99 99),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z726,(R Z3996 u8 8),Z726,Z726⟩,⟨Z1511,(R Z5038 u56 56),Z1511,Z1511⟩,⟨Z2376,(R Z6504 u104 104),Z2376,Z2376⟩,⟨Z3182,(R Z7372 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R (R Z852 u18 18) u21 21),Z4280,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1621,(R Z5550 u36 36),Z1621,Z1621⟩,⟨(R u121 Z2519 121),(R Z6621 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3298,(R Z7643 u99 99),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z3570,(R (R Z7774 u99 99) u104 104),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4632,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z1972 37),(R Z6108 u71 71),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2824,(R Z6854 u99 99),Z2824,Z2824⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z3764,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1391 91),(R (R Z4822 u8 8) u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2265 108),(R Z6318 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2981 121),(R (R Z7150 u71 71) u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z757,Z4056,Z757,Z757⟩,⟨Z1528,(R Z5134 u56 56),Z1528,Z1528⟩,⟨Z2403,Z6531,Z2403,Z2403⟩,⟨Z3202,Z7428,Z3202,Z3202⟩⟩,⟨⟨(R u91 Z979 91),(R Z4356 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1647,Z5737,Z1647,Z1647⟩,⟨Z2594,Z6678,Z2594,Z2594⟩,⟨Z3315,(R Z7665 u104 104),Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3380,(R Z7699 u99 99),(R u1 Z16 1)⟩,⟨(R u85 Z1077 85),Z4460,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5849 u56 56),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u37 Z2703 37),Z6768,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u65 Z447 65),Z3620,(R Z7816 u104 104),(R u65 Z447 65)⟩,⟨Z1249,Z4708,Z1249,Z1249⟩,⟨(R Z2138 u44 44),(R Z6148 u71 71),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2894,(R Z7065 u71 71),Z2894,Z2894⟩⟩,⟨⟨(R Z666 u69 69),Z3854,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1427 91),(R (R Z4862 u8 8) u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2310 101),Z6469,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3110 57),Z7333,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4148,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1550,(R Z5188 u56 56),Z1550,Z1550⟩,⟨Z2437,Z6568,Z2437,Z2437⟩,⟨Z3245,(R (R Z7453 u99 99) u104 104),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3456,Z7726,(R u1 Z103 1)⟩,⟨(R u85 (R u82 Z1128 82) 85),Z4528,(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R u37 Z1878 37),(R Z5960 u71 71),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2758,Z6790,Z2758,Z2758⟩⟩,⟨⟨(R u27 Z522 27),Z3668,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1330 u10 10),(R Z4760 u8 8),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2160,Z6248,Z2160,Z2160⟩,⟨(R u121 Z2934 121),(R Z7113 u71 71),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z698 74),Z3882,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1489,(R (R Z4899 u8 8) u56 56),Z1489,Z1489⟩,⟨(R Z2351 u38 38),Z6492,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3160,(R Z7354 u104 104),Z3160,Z3160⟩⟩,⟨⟨Z818,Z4224,Z818,Z818⟩,⟨(R u91 Z1585 91),Z5431,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2467 108),(R Z6605 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3276,Z7481,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z184,Z3540,Z7756,Z184⟩,⟨(R u85 Z1178 85),(R Z4587 u36 36),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1936 101),Z6005,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2795,Z6837,Z2795,Z2795⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3743,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u27 Z1377 27),(R (R Z4789 u8 8) u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2253 108),Z6301,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2953 57),(R Z7134 u71 71),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z732,(R (R Z4012 u8 8) u36 36),Z732,Z732⟩,⟨Z1515,Z5066,Z1515,Z1515⟩,⟨Z2380,Z6513,Z2380,Z2380⟩,⟨Z3187,Z7383,Z3187,Z3187⟩⟩,⟨⟨(R u82 Z927 82),Z4296,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1627,(R Z5616 u36 36),Z1627,Z1627⟩,⟨(R u52 Z2552 52),(R Z6625 u104 104),(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3303,Z7649,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z3577,(R Z7785 u99 99),(R (R Z323 u5 5) u8 8)⟩,⟨Z1232,Z4648,Z1232,Z1232⟩,⟨(R (R (R Z2009 u71 71) u99 99) u104 104),(R Z6122 u71 71),(R (R (R Z2009 u71 71) u99 99) u104 104),(R (R (R Z2009 u71 71) u99 99) u104 104)⟩,⟨(R Z2831 u56 56),(R Z6860 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z608,Z3810,Z608,Z608⟩,⟨(R u27 Z1395 27),(R Z4831 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2269 108),Z6338,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7164 u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z772 u71 71),(R Z4084 u36 36),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1532,(R Z5151 u36 36),Z1532,Z1532⟩,⟨Z2411,(R Z6536 u99 99),Z2411,Z2411⟩,⟨Z3206,Z7433,Z3206,Z3206⟩⟩,⟨⟨Z989,(R Z4384 u36 36),Z989,Z989⟩,⟨Z1652,(R Z5760 u36 36),Z1652,Z1652⟩,⟨(R u52 Z2601 52),Z6702,(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3321,Z7676,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3386,(R Z7704 u99 99),(R u65 Z32 65)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z4476 u36 36),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1750,(R Z5853 u56 56),Z1750,Z1750⟩,⟨(R u37 Z2714 37),Z6773,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u74 Z495 74),Z3637,Z7836,(R u74 Z495 74)⟩,⟨Z1253,(R Z4720 u56 56),Z1253,Z1253⟩,⟨(R u108 Z2144 108),(R Z6158 u71 71),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R Z2909 u104 104),(R Z7072 u71 71),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z671,Z3861,Z671,Z671⟩,⟨Z1446,(R (R Z4866 u8 8) u36 36),Z1446,Z1446⟩,⟨(R u101 Z2317 101),Z6473,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3118 57),Z7340,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z806,Z4164,Z806,Z806⟩,⟨(R u27 Z1554 27),Z5192,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2444,(R (R Z6572 u99 99) u104 104),Z2444,Z2444⟩,⟨Z3258,(R Z7459 u99 99),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z3465,(R (R Z7733 u99 99) u104 104),(R (R Z139 u71 71) u99 99)⟩,⟨Z1136,(R Z4540 u56 56),Z1136,Z1136⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5969,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6820 u99 99),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3691,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u74 Z1345 74),(R Z4765 u8 8),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2170,(R Z6257 u99 99),Z2170,Z2170⟩,⟨(R u121 Z2940 121),(R Z7118 u71 71),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z704 74),Z3891,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1501,(R Z4903 u8 8),Z1501,Z1501⟩,⟨Z2361,Z6496,Z2361,Z2361⟩,⟨Z3172,Z7360,Z3172,Z3172⟩⟩,⟨⟨Z822,(R Z4239 u56 56),Z822,Z822⟩,⟨(R u91 Z1592 91),Z5452,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2474 108),(R Z6609 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨(R Z3288 u56 56),Z7633,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3546,Z7761,(R Z188 u66 66)⟩,⟨(R u85 Z1189 85),Z4600,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1958,Z6020,Z1958,Z1958⟩,⟨Z2800,Z6842,Z2800,Z2800⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3752,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u91 Z1381 91),(R Z4798 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2257 108),Z6305,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2973 121),(R (R Z7139 u71 71) u99 99),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z739,(R Z4028 u8 8),Z739,Z739⟩,⟨Z1520,(R Z5092 u36 36),Z1520,Z1520⟩,⟨Z2386,Z6521,Z2386,Z2386⟩,⟨Z3194,Z7389,Z3194,Z3194⟩⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z4312,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨Z1631,(R Z5671 u36 36),Z1631,Z1631⟩,⟨Z2573,Z6654,Z2573,Z2573⟩,⟨Z3307,(R Z7654 u99 99),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R (R (R Z401 u70 70) u71 71) u104 104),Z3591,(R Z7790 u99 99),(R (R (R Z401 u70 70) u71 71) u104 104)⟩,⟨Z1236,(R Z4660 u56 56),Z1236,Z1236⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6128 u71 71),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2840,Z6872,Z2840,Z2840⟩⟩,⟨⟨Z619,Z3817,Z619,Z619⟩,⟨(R u27 Z1399 27),(R (R Z4839 u8 8) u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2273 108),Z6343,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7172 u71 71),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z776 u71 71),Z4100,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1537,(R Z5155 u36 36),Z1537,Z1537⟩,⟨Z2420,Z6546,Z2420,Z2420⟩,⟨Z3210,Z7438,Z3210,Z3210⟩⟩,⟨⟨(R u52 Z1009 52),Z4412,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1656,(R (R Z5775 u36 36) u56 56),Z1656,Z1656⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z6733 u71 71),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3337,Z7681,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3433,(R Z7710 u104 104),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1110,Z4496,Z1110,Z1110⟩,⟨(R Z1762 u66 66),(R Z5869 u56 56),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u101 Z2734 101),Z6778,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u74 Z504 74),Z3644,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4747 u8 8) u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u74 Z2150 74),(R Z6164 u71 71),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2917 57),(R Z7077 u71 71),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u6 Z679 6),Z3868,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R Z1473 u21 21),(R Z4882 u8 8),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2332,Z6483,Z2332,Z2332⟩,⟨(R u121 Z3137 121),(R Z7344 u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z810,Z4180,Z810,Z810⟩,⟨(R u27 Z1564 27),(R Z5308 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2451,(R Z6581 u99 99),Z2451,Z2451⟩,⟨Z3263,(R Z7465 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3475,(R Z7739 u99 99),(R (R Z164 u8 8) u36 36)⟩,⟨Z1156,(R Z4556 u36 36),Z1156,Z1156⟩,⟨(R u101 Z1892 101),Z5988,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6827,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3708,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u74 Z1352 74),(R Z4771 u8 8),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2194 u44 44),(R Z6263 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2945 121),(R Z7123 u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z713,(R Z3983 u8 8),Z713,Z713⟩,⟨Z1505,(R Z4917 u56 56),Z1505,Z1505⟩,⟨Z2370,(R Z6500 u99 99),Z2370,Z2370⟩,⟨Z3178,(R Z7367 u99 99),Z3178,Z3178⟩⟩,⟨⟨Z826,Z4252,Z826,Z826⟩,⟨Z1606,(R Z5490 u56 56),Z1606,Z1606⟩,⟨(R u57 Z2490 57),(R Z6617 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3293,Z7638,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3564,Z7768,(R Z193 u66 66)⟩,⟨Z1203,Z4616,Z1203,Z1203⟩,⟨(R u37 Z1962 37),Z6026,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2804,(R (R Z6848 u99 99) u104 104),Z2804,Z2804⟩⟩,⟨⟨Z596,Z3759,Z596,Z596⟩,⟨(R u91 Z1387 91),(R (R Z4803 u8 8) u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2261 108),(R Z6313 u99 99),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2977 121),(R (R Z7144 u71 71) u99 99),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z749,(R Z4040 u8 8),Z749,Z749⟩,⟨Z1524,(R Z5105 u36 36),Z1524,Z1524⟩,⟨Z2394,Z6525,Z2394,Z2394⟩,⟨Z3198,Z7423,Z3198,Z3198⟩⟩,⟨⟨(R u27 Z945 27),(R Z4332 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1640,(R Z5716 u36 36),Z1640,Z1640⟩,⟨(R u82 Z2585 82),Z6664,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3311,(R Z7659 u99 99),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R (R Z405 u70 70) u104 104),Z3596,(R Z7803 u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨Z1241,Z4676,Z1241,Z1241⟩,⟨(R u57 Z2076 57),(R (R Z6134 u71 71) u99 99),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2853,Z6882,Z2853,Z2853⟩⟩,⟨⟨(R Z640 u5 5),Z3824,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1403 27),(R (R Z4849 u8 8) u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2278 37),Z6454,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u52 Z3070 52),(R Z7298 u99 99),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨Z781,Z4116,Z781,Z781⟩,⟨Z1541,Z5171,Z1541,Z1541⟩,⟨Z2428,Z6557,Z2428,Z2428⟩,⟨Z3220,Z7443,Z3220,Z3220⟩⟩,⟨⟨Z1021,Z4428,Z1021,Z1021⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5783 u36 36) u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2651 52),(R (R Z6739 u71 71) u99 99),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3352,(R Z7688 u99 99),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3375,Z7695,(R u1 Z7 1)⟩,⟨(R Z1040 u116 116),Z4448,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5833 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),(R Z6747 u71 71),(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3615,(R Z7810 u104 104),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1246,(R Z4696 u56 56),Z1246,Z1246⟩,⟨Z2117,(R (R Z6140 u71 71) u104 104),Z2117,Z2117⟩,⟨Z2858,(R Z7058 u71 71),Z2858,Z2858⟩⟩,⟨⟨Z650,Z3837,Z650,Z650⟩,⟨(R u91 Z1424 91),(R Z4858 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2291 37),(R Z6460 u99 99),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3100 u116 116),Z7305,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z790,Z4139,Z790,Z790⟩,⟨Z1546,(R Z5179 u56 56),Z1546,Z1546⟩,⟨Z2433,Z6562,Z2433,Z2433⟩,⟨Z3236,Z7450,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3443,Z7722,(R u1 Z99 1)⟩,⟨(R u85 Z1123 85),(R Z4516 u36 36),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1791,Z5946,Z1791,Z1791⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6785 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3663,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1307,(R Z4756 u8 8),Z1307,Z1307⟩,⟨(R u108 Z2157 108),Z6236,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2931 121),(R (R Z7109 u71 71) u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z687,Z3879,Z687,Z687⟩,⟨(R u85 Z1482 85),(R (R Z4890 u8 8) u56 56),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2345,Z6489,Z2345,Z2345⟩,⟨(R u121 Z3150 121),Z7351,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z815,Z4200,Z815,Z815⟩,⟨(R u27 Z1572 27),(R Z5404 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 Z2462 108),(R Z6593 u99 99),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3270,Z7477,Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z175,Z3530,(R Z7746 u104 104),Z175⟩,⟨(R Z1170 u21 21),(R (R Z4576 u36 36) u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1899 101),(R Z5997 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2792,Z6833,Z2792,Z2792⟩⟩,⟨⟨Z565,Z3722,Z565,Z565⟩,⟨(R u27 Z1369 27),(R Z4777 u8 8),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2250 108),Z6285,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2950 57),(R (R Z7129 u71 71) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z727,(R Z4000 u8 8),Z727,Z727⟩,⟨Z1512,(R Z5052 u56 56),Z1512,Z1512⟩,⟨Z2377,Z6509,Z2377,Z2377⟩,⟨Z3183,(R Z7374 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u82 Z920 82),Z4284,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1622,Z5587,Z1622,Z1622⟩,⟨(R Z2537 u81 81),(R Z6622 u104 104),(R Z2537 u81 81),(R Z2537 u81 81)⟩,⟨Z3299,(R Z7644 u104 104),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),Z3572,(R (R Z7775 u99 99) u104 104),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4636 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u37 Z1973 37),(R Z6109 u71 71),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2827 u56 56),(R Z6855 u99 99),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u74 Z605 74),Z3783,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1392 91),(R Z4826 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2266 108),(R Z6320 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2982 121),(R (R Z7151 u71 71) u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z760,Z4060,Z760,Z760⟩,⟨Z1529,(R Z5138 u36 36),Z1529,Z1529⟩,⟨Z2404,Z6532,Z2404,Z2404⟩,⟨Z3203,Z7429,Z3203,Z3203⟩⟩,⟨⟨(R u91 Z980 91),Z4360,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1648,(R Z5747 u56 56),Z1648,Z1648⟩,⟨(R u52 Z2595 52),Z6680,(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3316,(R Z7666 u104 104),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3382,(R Z7700 u99 99),(R (R u1 Z18 1) u5 5)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4464,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5850,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u37 Z2706 37),Z6769,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u65 Z450 65),Z3632,(R Z7817 u104 104),(R u65 Z450 65)⟩,⟨Z1250,(R Z4712 u56 56),Z1250,Z1250⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z6149 u71 71),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨Z2900,(R Z7066 u71 71),Z2900,Z2900⟩⟩,⟨⟨(R Z668 u69 69),Z3858,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1428 91),(R (R Z4863 u8 8) u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2311 101),Z6470,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3111 57),(R Z7334 u99 99),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4152 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1551,(R Z5189 u56 56),Z1551,Z1551⟩,⟨Z2438,(R (R Z6569 u99 99) u104 104),Z2438,Z2438⟩,⟨Z3247,(R Z7455 u99 99),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3460,Z7730,(R u1 Z104 1)⟩,⟨(R u85 Z1130 85),Z4532,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1879 37),Z5965,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2760,Z6791,Z2760,Z2760⟩⟩,⟨⟨(R u27 Z531 27),Z3670,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z4761 u8 8),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u74 Z2161 74),Z6250,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2935 121),(R Z7115 u71 71),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z700,Z3883,Z700,Z700⟩,⟨(R u85 Z1493 85),(R (R Z4900 u8 8) u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2353 u38 38),Z6493,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3161,Z7356,Z3161,Z3161⟩⟩,⟨⟨Z819,Z4228,Z819,Z819⟩,⟨(R u91 Z1586 91),Z5432,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 Z2468 108),(R Z6606 u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3277,Z7482,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z185,Z3542,Z7757,Z185⟩,⟨Z1181,(R Z4588 u36 36),Z1181,Z1181⟩,⟨(R u101 Z1937 101),Z6009,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2796,Z6838,Z2796,Z2796⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3746,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1378 91),(R (R Z4795 u8 8) u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2254 108),Z6302,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2954 57),(R Z7135 u71 71),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z733,(R Z4016 u8 8),Z733,Z733⟩,⟨Z1516,Z5072,Z1516,Z1516⟩,⟨Z2381,Z6514,Z2381,Z2381⟩,⟨Z3188,Z7385,Z3188,Z3188⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),(R Z4300 u56 56),(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1628,(R Z5634 u56 56),Z1628,Z1628⟩,⟨(R u52 Z2553 52),(R Z6626 u104 104),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3304,Z7650,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z3578,(R Z7786 u99 99),(R (R Z324 u5 5) u8 8)⟩,⟨Z1233,Z4652,Z1233,Z1233⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z6124 u71 71),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2834,(R Z6861 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u108 Z609 108),Z3811,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1396 27),(R (R Z4834 u8 8) u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2270 108),Z6340,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7165 u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z773,Z4088,Z773,Z773⟩,⟨Z1533,(R Z5152 u36 36),Z1533,Z1533⟩,⟨Z2414,(R Z6538 u104 104),Z2414,Z2414⟩,⟨Z3207,Z7434,Z3207,Z3207⟩⟩,⟨⟨(R u52 Z999 52),Z4388,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1653,(R Z5767 u36 36),Z1653,Z1653⟩,⟨(R u52 Z2604 52),Z6704,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3322,Z7677,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3388,(R Z7706 u104 104),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z4484,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1752,(R Z5857 u56 56),Z1752,Z1752⟩,⟨(R Z2722 u21 21),Z6774,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u74 Z497 74),Z3639,Z7840,(R u74 Z497 74)⟩,⟨Z1254,Z4724,Z1254,Z1254⟩,⟨(R u108 Z2145 108),(R Z6160 u71 71),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R Z7073 u71 71) u99 99),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u6 Z673 6),Z3863,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨Z1447,(R (R Z4867 u8 8) u36 36),Z1447,Z1447⟩,⟨(R u101 Z2320 101),Z6474,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3123 57),Z7341,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z807,Z4168,Z807,Z807⟩,⟨(R u27 Z1558 27),(R Z5218 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2445,(R Z6577 u99 99),Z2445,Z2445⟩,⟨Z3259,(R Z7460 u99 99),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z141,Z3469,(R Z7735 u99 99),Z141⟩,⟨(R u82 Z1139 82),Z4544,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1889 101),Z5970,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6821 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z546 91),Z3694,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z4767 u8 8),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2181,(R Z6258 u99 99),Z2181,Z2181⟩,⟨(R u121 Z2941 121),(R (R Z7119 u71 71) u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z707,(R Z3976 u8 8),Z707,Z707⟩,⟨Z1502,Z4906,Z1502,Z1502⟩,⟨Z2365,(R Z6497 u99 99),Z2365,Z2365⟩,⟨Z3173,Z7361,Z3173,Z3173⟩⟩,⟨⟨Z823,(R Z4240 u56 56),Z823,Z823⟩,⟨(R u91 Z1596 91),(R Z5460 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2477,(R Z6610 u104 104),Z2477,Z2477⟩,⟨(R Z3290 u56 56),(R Z7634 u99 99),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3550,Z7762,(R Z189 u66 66)⟩,⟨(R Z1199 u71 71),Z4604,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u37 Z1959 37),Z6021,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2801,Z6845,Z2801,Z2801⟩⟩,⟨⟨(R u74 Z592 74),Z3756,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1383 91),(R Z4799 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2258 108),Z6308,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2974 121),(R (R Z7140 u71 71) u99 99),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z742,(R Z4032 u8 8),Z742,Z742⟩,⟨Z1521,Z5095,Z1521,Z1521⟩,⟨Z2388,Z6522,Z2388,Z2388⟩,⟨Z3195,Z7390,Z3195,Z3195⟩⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z4320,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z1632,(R Z5689 u56 56),Z1632,Z1632⟩,⟨(R u82 Z2574 82),Z6656,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3308,(R Z7655 u99 99),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R (R (R Z402 u70 70) u71 71) u104 104),Z3593,(R Z7794 u99 99),(R (R (R Z402 u70 70) u71 71) u104 104)⟩,⟨Z1237,Z4664,Z1237,Z1237⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z6130 u71 71),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2841,Z6875,Z2841,Z2841⟩⟩,⟨⟨Z621,Z3818,Z621,Z621⟩,⟨(R u27 Z1400 27),(R Z4842 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2274 108),Z6348,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7295,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z777,Z4104,Z777,Z777⟩,⟨Z1538,(R Z5156 u36 36),Z1538,Z1538⟩,⟨Z2424,Z6548,Z2424,Z2424⟩,⟨Z3211,Z7439,Z3211,Z3211⟩⟩,⟨⟨(R Z1010 u18 18),Z4416,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1657,(R Z5778 u36 36),Z1657,Z1657⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6736 u71 71),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3339,Z7685,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3434,(R Z7711 u104 104),Z88⟩,⟨(R u6 Z1111 6),(R Z4500 u56 56),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R Z1763 u66 66),(R Z5870 u56 56),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6781,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3645,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4751 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u74 Z2152 74),(R Z6165 u71 71),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z2918 57),(R Z7079 u71 71),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u6 Z680 6),Z3873,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u85 Z1475 85),(R (R Z4885 u8 8) u56 56),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2336,Z6484,Z2336,Z2336⟩,⟨(R u121 Z3138 121),(R Z7345 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z811,Z4184,Z811,Z811⟩,⟨(R u27 Z1565 27),(R Z5309 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2455,(R Z6582 u99 99),Z2455,Z2455⟩,⟨Z3264,(R Z7466 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3483,(R Z7740 u99 99),(R (R Z166 u8 8) u36 36)⟩,⟨Z1157,(R Z4560 u36 36),Z1157,Z1157⟩,⟨(R u101 Z1894 101),Z5990,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2781,Z6828,Z2781,Z2781⟩⟩,⟨⟨(R u91 Z555 91),Z3713,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z4772 u8 8),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R Z2195 u44 44),(R Z6264 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2946,(R Z7125 u71 71),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z716 74),(R Z3984 u8 8),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1507,(R Z4962 u56 56),Z1507,Z1507⟩,⟨Z2371,(R Z6501 u104 104),Z2371,Z2371⟩,⟨Z3179,(R Z7368 u99 99),Z3179,Z3179⟩⟩,⟨⟨Z827,Z4256,Z827,Z827⟩,⟨Z1608,(R Z5504 u56 56),Z1608,Z1608⟩,⟨(R u57 Z2493 57),(R Z6618 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3294,Z7640,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u6 Z264 6),Z3566,(R (R Z7770 u99 99) u104 104),(R u6 Z264 6)⟩,⟨Z1206,Z4620,Z1206,Z1206⟩,⟨(R u37 Z1969 37),Z6028,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2805,(R Z6850 u99 99),Z2805,Z2805⟩⟩,⟨⟨(R u108 Z600 108),Z3760,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1388 91),(R Z4806 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2262 108),(R Z6314 u99 99),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2978 121),(R (R Z7146 u71 71) u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z751,(R Z4044 u8 8),Z751,Z751⟩,⟨Z1525,Z5107,Z1525,Z1525⟩,⟨Z2395,Z6528,Z2395,Z2395⟩,⟨Z3199,Z7424,Z3199,Z3199⟩⟩,⟨⟨(R u27 Z954 27),Z4344,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1641,(R Z5734 u56 56),Z1641,Z1641⟩,⟨(R u82 Z2586 82),Z6665,(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3312,(R Z7661 u104 104),Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z406,Z3602,(R Z7805 u104 104),Z406⟩,⟨Z1242,(R Z4680 u56 56),Z1242,Z1242⟩,⟨(R u121 Z2096 121),(R (R Z6135 u71 71) u99 99),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2854,Z6883,Z2854,Z2854⟩⟩,⟨⟨(R Z642 u5 5),Z3825,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1404 27),(R Z4852 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2281 37),Z6456,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3075 u44 44),(R Z7299 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z783,Z4120,Z783,Z783⟩,⟨Z1542,(R Z5174 u56 56),Z1542,Z1542⟩,⟨Z2429,Z6558,Z2429,Z2429⟩,⟨Z3231,(R Z7444 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R u82 Z1026 82),(R Z4432 u36 36),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5784 u36 36) u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2656 52),(R (R Z6740 u71 71) u104 104),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3353,(R Z7689 u104 104),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3376,Z7696,(R u1 Z9 1)⟩,⟨(R u85 Z1070 85),Z4452,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5847 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),Z6764,(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3616,(R Z7811 u104 104),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1247,Z4700,Z1247,Z1247⟩,⟨Z2122,(R Z6145 u71 71),Z2122,Z2122⟩,⟨Z2887,(R (R Z7059 u71 71) u99 99),Z2887,Z2887⟩⟩,⟨⟨Z660,Z3840,Z660,Z660⟩,⟨(R u91 Z1425 91),(R (R Z4859 u8 8) u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2304 101),(R Z6462 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3105,Z7306,Z3105,Z3105⟩⟩,⟨⟨Z793,Z4140,Z793,Z793⟩,⟨Z1547,(R Z5183 u56 56),Z1547,Z1547⟩,⟨Z2434,Z6564,Z2434,Z2434⟩,⟨Z3239,Z7451,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3446,Z7724,(R u1 Z100 1)⟩,⟨(R u85 Z1125 85),Z4520,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u108 Z1859 108),(R Z5957 u71 71),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6787,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z512,Z3665,Z512,Z512⟩,⟨(R (R Z1328 u10 10) u18 18),(R Z4757 u8 8),(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6245,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u121 Z2932 121),(R (R Z7110 u71 71) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u6 Z691 6),Z3880,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1483,(R (R Z4894 u8 8) u56 56),Z1483,Z1483⟩,⟨Z2348,Z6490,Z2348,Z2348⟩,⟨Z3155,Z7352,Z3155,Z3155⟩⟩,⟨⟨Z816,Z4212,Z816,Z816⟩,⟨(R u91 Z1580 91),(R Z5408 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2464,(R Z6598 u99 99),Z2464,Z2464⟩,⟨Z3271,Z7478,Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z176,Z3538,(R Z7747 u104 104),Z176⟩,⟨(R u85 Z1175 85),(R Z4580 u36 36),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1901 101),(R Z5998 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2793,Z6834,Z2793,Z2793⟩⟩,⟨⟨Z582,Z3724,Z582,Z582⟩,⟨(R u27 Z1372 27),(R (R Z4780 u8 8) u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2251 108),Z6286,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2951 57),(R Z7131 u71 71),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z728,(R Z4004 u8 8),Z728,Z728⟩,⟨Z1513,Z5058,Z1513,Z1513⟩,⟨Z2378,Z6510,Z2378,Z2378⟩,⟨Z3184,(R Z7375 u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u82 Z922 82),Z4288,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1625,Z5596,Z1625,Z1625⟩,⟨Z2541,(R Z6623 u104 104),Z2541,Z2541⟩,⟨Z3301,Z7646,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z3574,(R Z7782 u99 99),(R (R Z321 u5 5) u8 8)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4640,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z1974 37),(R Z6110 u71 71),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2829 u56 56),(R Z6857 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z3799,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1393 91),(R Z4827 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2267 108),Z6328,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7160 u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z766,Z4068,Z766,Z766⟩,⟨Z1530,Z5141,Z1530,Z1530⟩,⟨Z2406,(R Z6533 u99 99),Z2406,Z2406⟩,⟨Z3204,Z7431,Z3204,Z3204⟩⟩,⟨⟨(R u91 Z982 91),Z4364,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1649,(R Z5748 u56 56),Z1649,Z1649⟩,⟨(R u52 Z2597 52),Z6681,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3317,Z7673,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3384,(R Z7702 u99 99),(R u65 Z25 65)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z4468,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5851,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u37 Z2708 37),(R Z6770 u99 99),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u74 Z488 74),Z3633,Z7834,(R u74 Z488 74)⟩,⟨Z1251,(R Z4715 u56 56),Z1251,Z1251⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z6150 u71 71),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7070 u71 71),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R Z669 u69 69),Z3859,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1429 91),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2313 101),Z6471,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3112 57),(R Z7335 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4156,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1552,Z5190,Z1552,Z1552⟩,⟨Z2439,(R (R Z6570 u99 99) u104 104),Z2439,Z2439⟩,⟨Z3251,(R Z7456 u99 99),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3462,Z7731,(R u65 Z116 65)⟩,⟨(R u82 Z1132 82),Z4536,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u37 Z1880 37),Z5966,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2762,Z6818,Z2762,Z2762⟩⟩,⟨⟨(R u27 Z532 27),Z3689,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R (R Z1332 u10 10) u18 18),(R Z4762 u8 8),(R (R Z1332 u10 10) u18 18),(R (R Z1332 u10 10) u18 18)⟩,⟨(R u74 Z2162 74),Z6254,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2936 121),(R Z7116 u71 71),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z701,Z3885,Z701,Z701⟩,⟨Z1496,(R Z4901 u8 8),Z1496,Z1496⟩,⟨(R Z2354 u38 38),Z6494,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3166,Z7357,Z3166,Z3166⟩⟩,⟨⟨Z820,Z4232,Z820,Z820⟩,⟨(R u91 Z1590 91),Z5441,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2471,(R Z6607 u104 104),Z2471,Z2471⟩,⟨Z3280,Z7486,Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z186,Z3543,Z7758,Z186⟩,⟨Z1183,Z4592,Z1183,Z1183⟩,⟨(R u101 Z1939 101),Z6012,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2797,(R Z6839 u99 99),Z2797,Z2797⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3749,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1379 91),(R Z4796 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2255 108),Z6303,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2955 57),(R Z7136 u71 71),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z735,(R Z4020 u8 8),Z735,Z735⟩,⟨Z1518,(R Z5078 u36 36),Z1518,Z1518⟩,⟨Z2382,Z6515,Z2382,Z2382⟩,⟨Z3192,Z7386,Z3192,Z3192⟩⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z4304,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1629,(R Z5648 u56 56),Z1629,Z1629⟩,⟨(R u52 Z2555 52),(R Z6627 u104 104),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3305,Z7651,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3579,(R Z7788 u99 99),(R Z326 u5 5)⟩,⟨Z1234,Z4656,Z1234,Z1234⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6125 u71 71),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2837,(R Z6862 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u108 Z611 108),Z3813,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1397 27),(R Z4836 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2271 108),Z6341,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7170 u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z774 u71 71),Z4092,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1534,(R (R Z5153 u36 36) u56 56),Z1534,Z1534⟩,⟨Z2415,(R Z6540 u104 104),Z2415,Z2415⟩,⟨Z3208,(R Z7435 u99 99),Z3208,Z3208⟩⟩,⟨⟨(R u52 Z1007 52),Z4396,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1654,(R (R Z5770 u36 36) u56 56),Z1654,Z1654⟩,⟨(R (R Z2641 u99 99) u116 116),Z6709,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3326,Z7679,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3390,(R Z7707 u104 104),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1095,Z4488,Z1095,Z1095⟩,⟨(R Z1760 u66 66),(R Z5858 u56 56),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u101 Z2729 101),Z6776,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u74 Z498 74),Z3641,Z7846,(R u74 Z498 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4728,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z6161 u71 71),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R Z7074 u71 71) u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z674,Z3864,Z674,Z674⟩,⟨(R Z1469 u21 21),(R Z4876 u8 8),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2322 101),Z6481,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3132 121),Z7342,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z808,Z4172,Z808,Z808⟩,⟨(R u27 Z1559 27),(R Z5264 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2449,(R Z6578 u99 99),Z2449,Z2449⟩,⟨Z3260,(R Z7462 u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3470,(R Z7736 u99 99),(R Z162 u8 8)⟩,⟨Z1148,Z4548,Z1148,Z1148⟩,⟨(R u101 Z1890 101),Z5982,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6823,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3696,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u82 (R u74 Z1350 74) 82),(R Z4769 u8 8),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨Z2188,(R Z6261 u104 104),Z2188,Z2188⟩,⟨(R u121 Z2942 121),(R (R Z7120 u71 71) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z709 74),(R Z3979 u8 8),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1503,Z4910,Z1503,Z1503⟩,⟨Z2367,(R Z6498 u99 99),Z2367,Z2367⟩,⟨Z3174,(R (R Z7362 u99 99) u104 104),Z3174,Z3174⟩⟩,⟨⟨Z824,Z4244,Z824,Z824⟩,⟨(R u91 Z1597 91),Z5462,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2480 108),(R Z6611 u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3291,(R Z7635 u104 104),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3551,Z7766,(R Z190 u66 66)⟩,⟨Z1201,(R Z4608 u56 56),Z1201,Z1201⟩,⟨(R u37 Z1960 37),Z6022,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2802,Z6846,Z2802,Z2802⟩⟩,⟨⟨(R u74 Z593 74),Z3757,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1384 91),(R Z4800 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2259 108),Z6310,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2975 121),(R (R Z7142 u71 71) u99 99),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z745,(R (R Z4035 u8 8) u56 56),Z745,Z745⟩,⟨Z1522,(R Z5098 u56 56),Z1522,Z1522⟩,⟨Z2389,Z6523,Z2389,Z2389⟩,⟨Z3196,Z7395,Z3196,Z3196⟩⟩,⟨⟨Z936,Z4324,Z936,Z936⟩,⟨Z1634,(R Z5710 u36 36),Z1634,Z1634⟩,⟨(R u82 Z2577 82),Z6661,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3309,(R Z7657 u99 99),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R (R (R Z403 u70 70) u71 71) u104 104),Z3594,(R Z7795 u99 99),(R (R (R Z403 u70 70) u71 71) u104 104)⟩,⟨Z1238,Z4668,Z1238,Z1238⟩,⟨(R u57 Z2067 57),(R Z6132 u71 71),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2842,Z6876,Z2842,Z2842⟩⟩,⟨⟨Z622,Z3820,Z622,Z622⟩,⟨(R u27 Z1401 27),(R (R Z4845 u8 8) u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2275 108),Z6450,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3052,Z7296,Z3052,Z3052⟩⟩,⟨⟨Z778,(R Z4108 u56 56),Z778,Z778⟩,⟨Z1539,Z5165,Z1539,Z1539⟩,⟨Z2425,Z6550,Z2425,Z2425⟩,⟨Z3214,Z7441,Z3214,Z3214⟩⟩,⟨⟨(R u82 Z1016 82),Z4420,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1658,(R (R Z5779 u36 36) u56 56),Z1658,Z1658⟩,⟨(R Z2646 u99 99),(R Z6737 u71 71),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3341,Z7686,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3437,Z7718,(R u1 Z89 1)⟩,⟨(R u6 Z1115 6),Z4504,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R Z1786 u36 36),(R Z5871 u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u101 Z2738 101),Z6782,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3649,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4752 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2154 108),(R Z6166 u71 71),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2924 57),(R Z7080 u71 71),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z681,Z3874,Z681,Z681⟩,⟨Z1476,(R Z4886 u8 8),Z1476,Z1476⟩,⟨Z2339,Z6485,Z2339,Z2339⟩,⟨(R u121 Z3142 121),Z7347,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z812,Z4188,Z812,Z812⟩,⟨(R u27 Z1566 27),(R Z5375 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2458 u44 44),(R Z6584 u99 99),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3265,(R Z7467 u104 104),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3512,(R Z7742 u104 104),(R (R Z167 u8 8) u36 36)⟩,⟨Z1158,(R Z4564 u36 36),Z1158,Z1158⟩,⟨(R u101 Z1895 101),(R Z5993 u99 99),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2784,Z6829,Z2784,Z2784⟩⟩,⟨⟨(R u91 Z557 91),Z3716,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1363 27),(R (R Z4774 u8 8) u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2197 108),Z6270,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2947 57),(R Z7126 u71 71),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z721 u70 70),(R Z3988 u8 8),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1509,Z5005,Z1509,Z1509⟩,⟨Z2374,(R Z6502 u104 104),Z2374,Z2374⟩,⟨Z3180,(R Z7369 u99 99),Z3180,Z3180⟩⟩,⟨⟨Z828,Z4272,Z828,Z828⟩,⟨Z1617,Z5529,Z1617,Z1617⟩,⟨(R u57 Z2506 57),(R Z6619 u104 104),(R u57 Z2506 57),(R u57 Z2506 57)⟩,⟨Z3295,Z7641,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z3568,(R (R Z7771 u99 99) u104 104),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨Z1212,Z4624,Z1212,Z1212⟩,⟨(R u37 Z1970 37),(R Z6105 u71 71),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2806,(R Z6851 u99 99),Z2806,Z2806⟩⟩,⟨⟨(R u74 Z602 74),Z3762,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1389 91),(R (R Z4809 u8 8) u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2263 108),(R Z6315 u99 99),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2979 121),(R (R Z7147 u71 71) u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z753,(R Z4048 u8 8),Z753,Z753⟩,⟨Z1526,(R Z5123 u56 56),Z1526,Z1526⟩,⟨Z2398,Z6529,Z2398,Z2398⟩,⟨Z3200,(R Z7425 u99 99),Z3200,Z3200⟩⟩,⟨⟨(R u91 Z967 91),Z4348,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1642,Z5735,Z1642,Z1642⟩,⟨(R u82 Z2587 82),Z6666,(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3313,(R Z7662 u104 104),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z417 1),Z3603,(R Z7806 u104 104),(R u1 Z417 1)⟩,⟨Z1243,Z4684,Z1243,Z1243⟩,⟨(R u121 Z2100 121),(R (R Z6136 u71 71) u99 99),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2855,(R Z7053 u71 71),Z2855,Z2855⟩⟩,⟨⟨(R Z643 u5 5),Z3830,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1421 91),(R (R Z4855 u8 8) u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2284 37),(R Z6457 u99 99),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u108 Z3090 108),Z7301,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z784,Z4124,Z784,Z784⟩,⟨Z1543,Z5175,Z1543,Z1543⟩,⟨Z2430,Z6559,Z2430,Z2430⟩,⟨Z3232,(R Z7445 u104 104),Z3232,Z3232⟩⟩,⟨⟨(R u82 Z1027 82),Z4436,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z5785 u36 36) u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2662 52),(R Z6742 u71 71),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3359,Z7691,Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42720 ok42720)
