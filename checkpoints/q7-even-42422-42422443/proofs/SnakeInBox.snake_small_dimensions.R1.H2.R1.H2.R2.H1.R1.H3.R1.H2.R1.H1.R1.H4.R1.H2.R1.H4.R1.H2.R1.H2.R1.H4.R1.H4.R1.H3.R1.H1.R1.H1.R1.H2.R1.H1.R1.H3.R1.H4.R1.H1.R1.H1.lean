import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s25923 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 1035953267949748324) (lf 22542605918217) (lf 22542605918217)) (node (lf 56630687899719) (lf 1116985074618597416) (lf 56630687899719) (lf 56630687899719)) (node (lf 1007699) (lf 122056126218266) (lf 1007699) (lf 1007699))) (node (node (lf 11342651529) (lf 1008892087766876188) (lf 11342651529) (lf 11342651529)) (node (lf 1071953480082833550) (lf 7379481339386699038744) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5839167571) (lf 7379535394676855488558) (lf 5839167571) (lf 5839167571)) (node (lf 141304224768189) (lf 8781650085962545086532) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 5838725143) (lf 1116987274916986924) (lf 5838725143) (lf 5838725143)) (node (lf 8120639513) (lf 9150359765465805717532) (lf 8120639513) (lf 8120639513)) (node (lf 16846119067) (lf 9371972920119112007752) (lf 16846119067) (lf 16846119067)) (lf 9482770506747171569856)) (node (node (lf 999903581552459926) (lf 1008913531800387648) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100905971869) (lf 6420223629252828135454) (lf 139100905971869) (lf 139100905971869)) (node (lf 131407143526567) (lf 140746616209416) (lf 131407143526567) (lf 131407143526567)) (lf 3522871))) (node (node (node (lf 1335435) (lf 125353654517827) (lf 1335435) (lf 1335435)) (node (lf 828755251310133384) (lf 136348770959472) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13490512009) (lf 9150395803058917769260) (lf 13490512009) (lf 13490512009)) (node (lf 8389566549) (lf 1343524) (lf 8389566549) (lf 8389566549))) (node (node (lf 11745222791) (lf 864777999202385950) (lf 11745222791) (lf 11745222791)) (node (lf 11216124835161333678124) (lf 9371846792941266337816) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16443416773) (lf 1116988373153480750) (lf 16443416773) (lf 16443416773)) (node (lf 14093889002892771967038) (lf 140750776959046) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 12416393365) (lf 1116999921649516590) (lf 12416393365) (lf 12416393365)) (node (lf 11585104751533025091610) (lf 7084360458003596869660) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 122610245099679) (lf 1144037459111051360) (lf 122610245099679) (lf 122610245099679)) (lf 3178765)) (node (node (lf 1297089473536049180) (lf 1008916277022687304) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 8523341855) (lf 8264952079822667284510) (lf 8523341855) (lf 8523341855)) (node (lf 16846266603) (lf 1163278) (lf 16846266603) (lf 16846266603)) (lf 3227973))) (node (node (node (lf 11074084997) (lf 1008913529116033048) (lf 11074084997) (lf 11074084997)) (node (lf 499757) (lf 6862891440528599253016) (lf 499757) (lf 499757)) (node (lf 1794255) (lf 9371810775139363586092) (lf 1794255) (lf 1794255)) (node (lf 2039929) (lf 108863462883376) (lf 2039929) (lf 2039929))) (node (node (lf 945840594210685075) (lf 878300894658461736) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11363716799950966136868) (lf 7379409283991684235292) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16711868629) (lf 1008908578629353530) (lf 16711868629) (lf 16711868629)) (lf 70927023841393)) (node (node (lf 1286173) (lf 1035926879670681652) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 9150449837458353291292) (lf 33539064438813) (lf 33539064438813)) (node (lf 6913040483) (lf 7305577260705321746440) (lf 6913040483) (lf 6913040483)) (lf 3162395)) (node (node (lf 95119098552483) (lf 1026937272601968724) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362543153) (lf 7379472340983537303592) (lf 4362543153) (lf 4362543153)) (node (lf 1135037413930598572) (lf 8781496937186935144468) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3490135))) (node (node (node (lf 13355786375) (lf 878294296783290396) (lf 13355786375) (lf 13355786375)) (node (lf 129754989961380) (lf 7084306412609045069848) (lf 129754989961380) (lf 129754989961380)) (node (lf 6375989263) (lf 9150593961442522431532) (lf 6375989263) (lf 6375989263)) (node (lf 16980598971) (lf 122058407919676) (lf 16980598971) (lf 16980598971))) (node (node (lf 117108525703317) (lf 1135014319756378152) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515687) (lf 8264898035527627112476) (lf 1515687) (lf 1515687)) (node (lf 16711950489) (lf 9371954901322555981888) (lf 16711950489) (lf 16711950489)) (lf 70926621089857)) (node (node (lf 2080595983) (lf 1026922978950807610) (lf 2080595983) (lf 2080595983)) (node (lf 106115557187741) (lf 8412724189696705167388) (lf 106115557187741) (lf 106115557187741)) (node (lf 134706081079493) (lf 107761266884616) (lf 134706081079493) (lf 134706081079493)) (lf 3359023)) (node (node (lf 1368103) (lf 1117010368419266646) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 8412580081105698816040) (lf 581699) (lf 581699)) (node (lf 1144045712696983726) (lf 96767358402586) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 3391869) (lf 286739) (lf 286739)) (node (lf 89462576903014139050622984) (lf 1117018061242564708) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 98531217821735768159698950) (lf 9372062974519473537064) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007267) (lf 96768029491236) (lf 2007267) (lf 2007267))) (node (node (lf 1171595) (lf 1035935127148740636) (lf 1171595) (lf 1171595)) (node (lf 26941189365801) (lf 9371729699350954491928) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916691) (lf 8412616113201252728878) (lf 14295916691) (lf 14295916691)) (node (lf 141304224653501) (lf 140750642741316) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10671546515) (lf 1144008872681259052) (lf 10671546515) (lf 10671546515)) (node (lf 16711622837) (lf 6862972507520915324956) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 1144024264971518024) (lf 69825498701911) (lf 69825498701911)) (lf 3162371)) (node (node (lf 2080612377) (lf 105562445316160) (lf 2080612377) (lf 2080612377)) (node (lf 9298023808194401697948) (lf 756691606333358110) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130857387704486) (lf 90169483231246) (lf 130857387704486) (lf 130857387704486)) (lf 3522875))) (node (node (node (lf 1597603) (lf 774702708119928856) (lf 1597603) (lf 1597603)) (node (lf 1342104577880981538) (lf 139647305891952) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 13490495625) (lf 7822257251347178405932) (lf 13490495625) (lf 13490495625)) (node (lf 7852433461) (lf 130852890460196) (lf 7852433461) (lf 7852433461))) (node (node (lf 11879440521) (lf 954849991749959710) (lf 11879440521) (lf 11879440521)) (node (lf 106114751783081) (lf 9371954879332323426328) (lf 106114751783081) (lf 106114751783081)) (node (lf 1761367) (lf 7379562419573154644020) (lf 1761367) (lf 1761367)) (node (lf 141304358887615) (lf 1933420) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 32437673631771) (lf 878304193998700596) (lf 32437673631771) (lf 32437673631771)) (node (lf 137451705696443) (lf 7084387479601361141788) (lf 137451705696443) (lf 137451705696443)) (node (lf 8265145767599913156766) (lf 1135032458745348196) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3293453)) (node (node (lf 11208532131) (lf 1035937874786959432) (lf 11208532131) (lf 11208532131)) (node (lf 17114341567) (lf 8265042151815214858270) (lf 17114341567) (lf 17114341567)) (node (lf 68727060930661) (lf 130851414065166) (lf 68727060930661) (lf 68727060930661)) (lf 3211591))) (node (node (node (lf 13221798021) (lf 1035935126880305176) (lf 13221798021) (lf 13221798021)) (node (lf 4094042157) (lf 9150287705672744402968) (lf 4094042157) (lf 4094042157)) (node (lf 1925315) (lf 7896161321232462676012) (lf 1925315) (lf 1925315)) (node (lf 206716776947768) (lf 129754184122416) (lf 206716776947768) (lf 206716776947768))) (node (node (lf 46731190542357) (lf 900812293779554344) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447573) (lf 8412426952121298173980) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101255833) (lf 8412616123096857378880) (lf 15101255833) (lf 15101255833)) (lf 70927023808609)) (node (node (lf 4093878299) (lf 1116999922052169780) (lf 4093878299) (lf 4093878299)) (node (lf 35738221977629) (lf 900805694897848348) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772475619) (lf 6936669400828223897608) (lf 15772475619) (lf 15772475619)) (lf 3211553)) (node (node (lf 99517413531813) (lf 1117009268907638868) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197744829) (lf 9150359772062875484200) (lf 141300197744829) (lf 141300197744829)) (node (lf 1957999) (lf 108861583835156) (lf 1957999) (lf 1957999)) (lf 3318163))) (node (node (node (lf 13355901063) (lf 878297595318222876) (lf 13355901063) (lf 13355901063)) (node (lf 7449485359) (lf 9297915701458217795608) (lf 7449485359) (lf 7449485359)) (node (lf 1958095) (lf 9371972904725949218860) (lf 1958095) (lf 1958095)) (node (lf 16846250171) (lf 130854501072956) (lf 16846250171) (lf 16846250171))) (node (node (lf 117108525670533) (lf 878300894926897196) (lf 117108525670533) (lf 117108525670533)) (node (lf 1368215) (lf 9297915703657241051164) (lf 1368215) (lf 1368215)) (node (lf 1117015867253227672) (lf 1116998268758130752) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304359002361)) (node (node (lf 4228112399) (lf 1116999922454822970) (lf 4228112399) (lf 4228112399)) (node (lf 139100906021045) (lf 9371954881531346681884) (lf 139100906021045) (lf 139100906021045)) (node (lf 1099008066820260036) (lf 108860778528776) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3309873)) (node (node (lf 6912598055) (lf 1144031966183538774) (lf 6912598055) (lf 6912598055)) (node (lf 1859779) (lf 9298023796645367906344) (lf 1859779) (lf 1859779)) (node (lf 9372022478413690945710) (lf 103364428267546) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218145800) (lf 1144039659006836836) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8486430125394151096454) (lf 7379481350381815316524) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859795) (lf 103365099356196) (lf 1859795) (lf 1859795))) (node (node (lf 17985536028) (lf 1116999920441557020) (lf 17985536028) (lf 17985536028)) (node (lf 62125695688745) (lf 7379562404179991855128) (lf 62125695688745) (lf 62125695688745)) (node (lf 46734814781461) (lf 9298059828740921819182) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153060609606975676) (lf 129755660517446) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1253401) (lf 864786795295408174) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 7895990175650529263644) (lf 12416524441) (lf 12416524441)) (node (lf 69825364418591) (lf 9298167936022699835476) (lf 69825364418591) (lf 69825364418591)) (lf 3416479)) (node (node (lf 6509813785) (lf 1135012668542779456) (lf 6509813785) (lf 6509813785)) (node (lf 4362592315) (lf 7895981169550786134046) (lf 4362592315) (lf 4362592315)) (node (lf 1925227) (lf 8191201123528620867598) (lf 1925227) (lf 1925227)) (lf 3375425))) (node (node (node (lf 2483101701) (lf 864774700667502616) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 1144050654123114616) (lf 1417261) (lf 1417261)) (node (lf 876635) (lf 9150422824656682041388) (lf 876635) (lf 876635)) (node (lf 16712114357) (lf 8707709976285125509168) (lf 16712114357) (lf 16712114357))) (node (node (lf 11812323464) (lf 1035914785042776094) (lf 11812323464) (lf 11812323464)) (node (lf 11879686313) (lf 9298275989428408090648) (lf 11879686313) (lf 11879686313)) (node (lf 14430134471) (lf 900818889037381684) (lf 14430134471) (lf 14430134471)) (node (lf 140203773386943) (lf 129757271130206) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 102815008792731) (lf 900827139937992756) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548349) (lf 837755300114546716) (lf 1548349) (lf 1548349)) (node (lf 9371950412022486253726) (lf 1144052852273938544) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3244303)) (node (node (lf 1351717) (lf 1117002668079775816) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 9150593953745941037086) (lf 12819226783) (lf 12819226783)) (node (lf 13429734148749317144620) (lf 90169885884436) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3342667))) (node (node (node (lf 1543577607) (lf 1116999920173121560) (lf 1543577607) (lf 1543577607)) (node (lf 7315365933) (lf 6346391613663047041048) (lf 7315365933) (lf 7315365933)) (node (lf 8634058124478226382986) (lf 9371900847131911159852) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 140754200461496) (lf 129754184122416) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 83418980732527781374738436) (lf 1008898684836642856) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702859460757) (lf 9371657643955939688476) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101239497) (lf 9298059838636526469184) (lf 15101239497) (lf 15101239497)) (lf 70927023611969)) (node (node (lf 4093878293) (lf 1144021519816441908) (lf 4093878293) (lf 4093878293)) (node (lf 68723570810925) (lf 954848890426392604) (lf 68723570810925) (lf 68723570810925)) (node (lf 59930162520133) (lf 8707556831907562078216) (lf 59930162520133) (lf 59930162520133)) (lf 3375401)) (node (node (lf 125906229502117) (lf 1144030866671910996) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197695665) (lf 7379481348182792060968) (lf 141300197695665) (lf 141300197695665)) (node (lf 69826438291503) (lf 129752305074196) (lf 69826438291503) (lf 69826438291503)) (lf 3457381))) (node (node (node (lf 9740061028098481635332) (lf 878304192388087836) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7449468943) (lf 7084324427007554584600) (lf 7449468943) (lf 7449468943)) (node (lf 13893165199) (lf 1135001672419770412) (lf 13893165199) (lf 13893165199)) (node (lf 70926889492541) (lf 108864805060676) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 7822230220957885309074) (lf 878307491996762156) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3825639465) (lf 7084324429206577840156) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 9372062987713613070400) (lf 1794139) (lf 1794139)) (lf 141304358969537)) (node (node (lf 87421577519247) (lf 1144021520219095098) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557138605) (lf 9371972895929856196636) (lf 106115557138605) (lf 106115557138605)) (node (lf 9003074083391570215076) (lf 1114120) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473717)) (node (node (lf 15503532199) (lf 123154631360608) (lf 15503532199) (lf 15503532199)) (node (lf 11953940559313576148996) (lf 9150485872852442087464) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 70926084186161) (lf 107762474844186) (lf 70926084186161) (lf 70926084186161)) (lf 3506547)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 101716168319113) (lf 1117019160754192486) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512069) (lf 9297942734051098345516) (lf 13490512069) (lf 13490512069)) (node (lf 8121131109) (lf 107763145932836) (lf 8121131109) (lf 8121131109))) (node (node (lf 1216014782356905990) (lf 1144021518205829148) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 62126769446957) (lf 9298023787849274884120) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308434414017740820) (lf 9150593962542034059310) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2089087) (lf 8707863110767084290118) (lf 2089087) (lf 2089087))) (node (node (lf 10268893333) (lf 963865987097739310) (lf 10268893333) (lf 10268893333)) (node (lf 4228358203) (lf 9150368772665060474908) (lf 4228358203) (lf 4228358203)) (node (lf 140202833862871) (lf 9298185957018279116896) (lf 140202833862871) (lf 140202833862871)) (lf 3178761)) (node (node (lf 6510092317) (lf 954873081494143048) (lf 6510092317) (lf 6510092317)) (node (lf 4228341791) (lf 9371720695450234617886) (lf 4228341791) (lf 4228341791)) (node (lf 8255299691) (lf 9445615749340171108366) (lf 8255299691) (lf 8255299691)) (lf 3522881))) (node (node (node (lf 565253) (lf 954846693215076376) (lf 565253) (lf 565253)) (node (lf 7315267629) (lf 5829873772398985314328) (lf 7315267629) (lf 7315267629)) (node (lf 1794253) (lf 8265006130714777223212) (lf 1794253) (lf 1794253)) (node (lf 16443547861) (lf 107763951239216) (lf 16443547861) (lf 16443547861))) (node (node (lf 10134659219) (lf 1135014319085289502) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 6420178592157042720796) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 1135006070466281524) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153061708313116862) (lf 130857722298476) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 8043492070650799079562) (lf 1008905281906409524) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723839311931) (lf 7379562406379015110684) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248821471) (lf 78074452492296) (lf 17248821471) (lf 17248821471)) (lf 3277077)) (node (node (lf 55528894308389) (lf 1144024269602144328) (lf 55528894308389) (lf 55528894308389)) (node (lf 1581121) (lf 9372080983420424912926) (lf 1581121) (lf 1581121)) (node (lf 139104127639725) (lf 8707655917696434176020) (lf 139104127639725) (lf 139104127639725)) (lf 3490133))) (node (node (node (lf 2617368583) (lf 1144021517937393688) (lf 2617368583) (lf 2617368583)) (node (lf 130304812884133) (lf 8264852997332330070040) (lf 130304812884133) (lf 130304812884133)) (node (lf 6375989319) (lf 9298122878036193493036) (lf 6375989319) (lf 6375989319)) (node (lf 8523833403) (lf 107764756545596) (lf 8523833403) (lf 8523833403))) (node (node (lf 99516339626131) (lf 107213658914856) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098981675520925844) (lf 7084306414808068325404) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14295834777) (lf 963875880890449984) (lf 14295834777) (lf 14295834777)) (lf 70926889525345)) (node (node (lf 12617752730) (lf 900827140340645946) (lf 12617752730) (lf 12617752730)) (node (lf 95509714830349899919622172) (lf 8265105201110486532124) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13134604253569890156580) (lf 96766150443016) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3162411)) (node (node (lf 8412490009117514285188) (lf 1035945571368353878) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231151792) (lf 810740299420041256) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140203773485231) (lf 130851816718356) (lf 140203773485231) (lf 140203773485231)) (lf 3178861))) (node (node (node (lf 9740205152083657170948) (lf 900827138327379996) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131403384938639) (lf 774702706307989528) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679561) (lf 9372080991117006307372) (lf 1679561) (lf 1679561)) (node (lf 14020102025499227553852) (lf 129755526299716) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1237015) (lf 1026915282369413164) (lf 1237015) (lf 1237015)) (node (lf 4362543129) (lf 8264916049926136627228) (lf 4362543129) (lf 4362543129)) (node (lf 14967070931) (lf 1008916275210747976) (lf 14967070931) (lf 14967070931)) (lf 141304224555201)) (node (node (lf 122606218043535) (lf 954870336271843392) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472877) (lf 9298275991627431346204) (lf 139101174472877) (lf 139101174472877)) (node (lf 1612349146651181094) (lf 122054918258696) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3408183)) (node (node (lf 15503581351) (lf 1135030260728823904) (lf 15503581351) (lf 15503581351)) (node (lf 8412634141899923931268) (lf 9150593959243499175976) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1657395039200706608) (lf 1261594) (lf 1657395039200706608) (lf 1657395039200706608)) (lf 3424633))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 26940786663433) (lf 1035953271707844708) (lf 26940786663433) (lf 26940786663433)) (node (lf 98530627489893313900199942) (lf 1134999473396514856) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811091) (lf 130852219371546) (lf 811091) (lf 811091))) (node (node (lf 13490135177) (lf 1008913529384468508) (lf 13490135177) (lf 13490135177)) (node (lf 1071961176731410574) (lf 783709905562746904) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6107603027) (lf 7379562416274619760686) (lf 6107603027) (lf 6107603027)) (node (lf 139105067180221) (lf 9445732872617296904260) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10268893331) (lf 1116999921515298860) (lf 10268893331) (lf 10268893331)) (node (lf 12953526453) (lf 9297933718055750565916) (lf 12953526453) (lf 12953526453)) (node (lf 1126021967331868826) (lf 1035937872975020104) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 1157564759124213952)) (node (node (lf 999903581552459918) (lf 1026926277485690944) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139100905906333) (lf 7084306415907579953182) (lf 139100905906333) (lf 139100905906333)) (node (lf 127008828350631) (lf 81373390077966) (lf 127008828350631) (lf 127008828350631)) (lf 3359035))) (node (node (node (lf 1597579) (lf 878287699444989976) (lf 1597579) (lf 1597579)) (node (lf 828759099802173576) (lf 136352529055856) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13490512009) (lf 9297969755648862617644) (lf 13490512009) (lf 13490512009)) (node (lf 8389566517) (lf 129753378816036) (lf 8389566517) (lf 8389566517))) (node (node (lf 11745353871) (lf 878307491057238046) (lf 11745353871) (lf 11745353871)) (node (lf 11216124835161333661736) (lf 1008889886931681304) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14295802005) (lf 9298276001523035996206) (lf 14295802005) (lf 14295802005)) (node (lf 141304358985967) (lf 1818718) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 12416393353) (lf 1135002772938129454) (lf 12416393353) (lf 12416393353)) (node (lf 105016045559963) (lf 810733702350274588) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612319) (lf 9298276029010826690656) (lf 140202699612319) (lf 140202699612319)) (lf 3195149)) (node (node (lf 1297089473536032792) (lf 1008916280780783688) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12953575611) (lf 7379562407478526738462) (lf 12953575611) (lf 12953575611)) (node (lf 16040943843) (lf 140747018862606) (lf 16040943843) (lf 16040943843)) (lf 3293509))) (node (node (node (lf 13221568645) (lf 1026904287253135384) (lf 13221568645) (lf 13221568645)) (node (lf 892973) (lf 7084252369413516525592) (lf 892973) (lf 892973)) (node (lf 1925327) (lf 900814490990870572) (lf 1925327) (lf 1925327)) (node (lf 206716776947828) (lf 8781541988576371720240) (lf 206716776947828) (lf 206716776947828))) (node (node (lf 1220629) (lf 837761898996252712) (lf 1220629) (lf 1220629)) (node (lf 11363716799950966136852) (lf 7822131141761518780444) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14430150809) (lf 7822320312737077985344) (lf 14430150809) (lf 14430150809)) (lf 70927023841377)) (node (node (lf 1946378261) (lf 98965375549492) (lf 1946378261) (lf 1946378261)) (node (lf 68723570860077) (lf 9298023790048298139676) (lf 68723570860077) (lf 68723570860077)) (node (lf 6778806307) (lf 81372987424776) (lf 6778806307) (lf 6778806307)) (lf 3195163)) (node (node (lf 99517145063587) (lf 116557561593940) (lf 99517145063587) (lf 99517145063587)) (node (lf 8657575985) (lf 7822194198753371848744) (lf 8657575985) (lf 8657575985)) (node (lf 1067481769849749676) (lf 107762072190996) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3539287))) (node (node (node (lf 10134610055) (lf 774704907143184412) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877965025444) (lf 8264898033328603856920) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7449731087) (lf 9371954890327439704108) (lf 7449731087) (lf 7449731087)) (node (lf 17114816747) (lf 1540156) (lf 17114816747) (lf 17114816747))) (node (node (lf 99516071190661) (lf 1144006673658003496) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515671) (lf 8412471988117571960860) (lf 1515671) (lf 1515671)) (node (lf 16711753881) (lf 1026926275673751616) (lf 16711753881) (lf 16711753881)) (lf 70926620958785)) (node (node (lf 6375596059) (lf 1035935129162006586) (lf 6375596059) (lf 6375596059)) (node (lf 139101174472891) (lf 1008892085954936860) (lf 139101174472891) (lf 139101174472891)) (node (lf 134706081079461) (lf 107761266884616) (lf 134706081079461) (lf 134706081079461)) (lf 3178801)) (node (node (lf 2751782947) (lf 1135024763170685014) (lf 2751782947) (lf 2751782947)) (node (lf 1614019) (lf 8486367057400671240232) (lf 1614019) (lf 1614019)) (node (lf 1076488969238724782) (lf 8191147086930162090010) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3309935)))) (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10920724719606218145828) (lf 1117018065000661092) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 127008023060679) (lf 9372080988917983051816) (lf 127008023060679) (lf 127008023060679)) (node (lf 2007251) (lf 8707655926492527198244) (lf 2007251) (lf 2007251))) (node (node (lf 1269899) (lf 85771236016156) (lf 1269899) (lf 1269899)) (node (lf 35737416622125) (lf 7084360455804573614104) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 8486403089496225153070) (lf 14430134419) (lf 14430134419)) (node (lf 139104664527037) (lf 8781713136357328388164) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14429642899) (lf 1144021519279570988) (lf 14429642899) (lf 14429642899)) (node (lf 12953526441) (lf 7084333436405832597532) (lf 12953526441) (lf 12953526441)) (node (lf 53332690001951) (lf 9298276015816687157320) (lf 53332690001951) (lf 53332690001951)) (lf 3227907)) (node (node (lf 4362330141) (lf 107215269527616) (lf 4362330141) (lf 4362330141)) (node (lf 9298023808194401632412) (lf 6641602572536254922782) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 127008761233574) (lf 9445471634152094990350) (lf 127008761233574) (lf 127008761233574)) (lf 3277117))) (node (node (node (lf 7158066364012550996100) (lf 878296495538143256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342130966160048162) (lf 139651063988336) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1646729) (lf 7896044227642150830124) (lf 1646729) (lf 1646729)) (node (lf 16980582645) (lf 140748495257636) (lf 16980582645) (lf 16980582645))) (node (node (lf 1171593) (lf 963857191004717086) (lf 1171593) (lf 1171593)) (node (lf 11879702697) (lf 1116976278525575192) (lf 11879702697) (lf 11879702697)) (node (lf 1540282755446358038) (lf 7822284277342989189172) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 141304358756543) (lf 1949806) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10404368998033204142098) (lf 864790093830291508) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126004373065261210) (lf 7822257242551085383708) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9371954918371161194654) (lf 1135033558256975974) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3326221)) (node (node (lf 15235063971) (lf 1035937878545055816) (lf 15235063971) (lf 15235063971)) (node (lf 12819325103) (lf 900806794409476126) (lf 12819325103) (lf 12819325103)) (node (lf 62129722662957) (lf 140747018862606) (lf 62129722662957) (lf 62129722662957)) (lf 3227975))) (node (node (node (lf 882795696851320965) (lf 83572212760600) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 7315267629) (lf 9297861658262689251352) (lf 7315267629) (lf 7315267629)) (node (lf 1925339) (lf 8412670155297269645356) (lf 1925339) (lf 1925339)) (node (lf 17249018101) (lf 130853695766576) (lf 17249018101) (lf 17249018101))) (node (node (lf 46732801155093) (lf 900827139132686376) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 711654510547943452) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711868617) (lf 8486403099391829803072) (lf 16711868617) (lf 16711868617)) (lf 70927023808577)) (node (node (lf 237589) (lf 1135006071473012788) (lf 237589) (lf 237589)) (node (lf 68723839311925) (lf 9371846795140289593372) (lf 68723839311925) (lf 68723839311925)) (node (lf 15504007331) (lf 84671522357256) (lf 15504007331) (lf 15504007331)) (lf 3277089)) (node (node (lf 95119098552453) (lf 1135023663659057236) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197744817) (lf 9297933724652820332584) (lf 141300197744817) (lf 141300197744817)) (node (lf 69826572574823) (lf 8781541973183208931348) (lf 69826572574823) (lf 69826572574823)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 810733704162213916) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060943) (lf 6420241640352802766872) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695887) (lf 9150620983040286703660) (lf 1695887) (lf 1695887)) (node (lf 16846119099) (lf 140750105870396) (lf 16846119099) (lf 16846119099))) (node (node (lf 117110136348821) (lf 837764098019508268) (lf 117110136348821) (lf 117110136348821)) (node (lf 104465954029718) (lf 9371702679952213475356) (lf 104465954029718) (lf 104465954029718)) (node (lf 1117010369560772760) (lf 1135012667536048192) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 141304359002337)) (node (node (lf 6375596047) (lf 1135009370007896122) (lf 6375596047) (lf 6375596047)) (node (lf 103916399599773) (lf 1026906484464451612) (lf 103916399599773) (lf 103916399599773)) (node (lf 1099008066820260004) (lf 8707754990291166740488) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3375413)) (node (node (lf 11342766243) (lf 1026943869671735392) (lf 11342766243) (lf 11342766243)) (node (lf 1613893) (lf 9371810772940340330536) (lf 1613893) (lf 1613893)) (node (lf 70926084202605) (lf 9445579727140221845530) (lf 70926084202605) (lf 70926084202605)) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 1144039662764933220) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466157489704943750) (lf 8264925065921484406828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 137455329886418) (lf 8707709969688055742500) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 147337511141380) (lf 1134992877333479452) (lf 147337511141380) (lf 147337511141380)) (node (lf 62126769446959) (lf 7822284261949826400280) (lf 62126769446959) (lf 62126769446959)) (node (lf 1531287650685304900) (lf 9371846805035894243374) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1153060609606910140) (lf 130855172161606) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1677910025) (lf 878307492130979886) (lf 1677910025) (lf 1677910025)) (node (lf 16711622825) (lf 8264925057125391384604) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664121374) (lf 1135023662652325972) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3514795)) (node (node (lf 6510092319) (lf 1135014321366990912) (lf 6510092319) (lf 6510092319)) (node (lf 4362592303) (lf 8264916051025648255006) (lf 4362592303) (lf 4362592303)) (node (lf 7449976939) (lf 103363622961166) (lf 7449976939) (lf 7449976939)) (lf 3408193))) (node (node (node (lf 4630585349) (lf 878307490654584856) (lf 4630585349) (lf 4630585349)) (node (lf 3288703013) (lf 1144050657881211000) (lf 3288703013) (lf 3288703013)) (node (lf 1486246157188972610) (lf 9297996777246626889772) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16980549861) (lf 7305793455477668479024) (lf 16980549861) (lf 16980549861))) (node (node (lf 1812111379) (lf 86870747643934) (lf 1812111379) (lf 1812111379)) (node (lf 12953460909) (lf 9372080980121890029592) (lf 12953460909) (lf 12953460909)) (node (lf 14967038151) (lf 9371846808334429126708) (lf 14967038151) (lf 14967038151)) (node (lf 1153061709118554334) (lf 130856782774366) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 102815008776339) (lf 954862086377865268) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738222026805) (lf 9150422815860589019164) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 9372081032898448162936) (lf 1843297) (lf 1843297)) (lf 3260687)) (node (node (lf 55528088969251) (lf 1117002671837872200) (lf 55528088969251) (lf 55528088969251)) (node (lf 17114325167) (lf 9298194927933650157598) (lf 17114325167) (lf 17114325167)) (node (lf 13429788193594314407980) (lf 96766955749396) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3375445))) (node (node (node (lf 2617319431) (lf 1134990678310223896) (lf 2617319431) (lf 2617319431)) (node (lf 103915728511141) (lf 6641539518842936737816) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679557) (lf 8265105209906579554348) (lf 1679557) (lf 1679557)) (node (lf 2056315) (lf 130853695766576) (lf 2056315) (lf 2056315))) (node (node (lf 83418980840616371656237060) (lf 1026913083346157608) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702322458773) (lf 6346436651858344083484) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711950549) (lf 9371846814931498893376) (lf 16711950549) (lf 16711950549)) (lf 70926889590897)) (node (node (lf 103914386186389) (lf 864793392365174842) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570810909) (lf 9150539909450900865052) (lf 68723570810909) (lf 68723570810909)) (node (lf 64328745918533) (lf 7231862342004387381256) (lf 64328745918533) (lf 64328745918533)) (lf 3408169)) (node (node (lf 125906229436549) (lf 1008923973604081750) (lf 125906229436549) (lf 125906229436549)) (node (lf 869299194305118384) (lf 8264925063722461151272) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 110621361578709332567834702) (lf 140747421515796) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3359079))) (node (node (node (lf 9740205143286557491204) (lf 864776899690758172) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026049777679) (lf 7822194189957278826520) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040845519) (lf 1144008871808729132) (lf 16040845519) (lf 16040845519)) (node (lf 14020102025499227619436) (lf 8781541999571487998020) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 7822230218758660702340) (lf 900827139401121836) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825639449) (lf 7379472334386467536924) (lf 3825639449) (lf 3825639449)) (node (lf 6376087635) (lf 9372081002112122585152) (lf 6376087635) (lf 6376087635)) (lf 141304358772929)) (node (node (lf 105014032031887) (lf 900825487919087680) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557138589) (lf 1116978477548830748) (lf 106115557138589) (lf 106115557138589)) (node (lf 1099008066820014244) (lf 129751499767816) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3506485)) (node (node (lf 11745419427) (lf 123158389456992) (lf 11745419427) (lf 11745419427)) (node (lf 11953940565910645915652) (lf 9298059825442386935848) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1657395039200723052) (lf 8191246166121964421146) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (node (lf 6789194545579406164104) (lf 1117019164512288870) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490512069) (lf 6862999537914772619308) (lf 13490512069) (lf 13490512069)) (node (lf 8121131093) (lf 108862657576996) (lf 8121131093) (lf 8121131093))) (node (node (lf 1216014783430647814) (lf 756691608145297438) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 62126769446953) (lf 9371810764144247308312) (lf 62126769446953) (lf 62126769446953)) (node (lf 1531287650685190164) (lf 9298167915131978907694) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 70927023726687) (lf 8781650087062056714310) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10268893321) (lf 1026916381881040942) (lf 10268893321) (lf 10268893321)) (node (lf 4094124059) (lf 9297942725255005323292) (lf 4094124059) (lf 4094124059)) (node (lf 140202833862863) (lf 1035951067114553440) (lf 140202833862863) (lf 140202833862863)) (lf 3211529)) (node (node (lf 6510092313) (lf 954873085252239432) (lf 6510092313) (lf 6510092313)) (node (lf 8523341883) (lf 7084333437505344225310) (lf 8523341883) (lf 8523341883)) (node (lf 909419) (lf 108861181181966) (lf 909419) (lf 909419)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 963853892469833752) (lf 4630683653) (lf 4630683653)) (node (lf 4094009381) (lf 6198808653873847435288) (lf 4094009381) (lf 4094009381)) (node (lf 1925325) (lf 864785693971841068) (lf 1925325) (lf 1925325)) (node (lf 16443547829) (lf 8707746005082144538672) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403094675) (lf 1144001176099864606) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286613) (lf 6641539521041959993372) (lf 33538930286613) (lf 33538930286613)) (node (lf 999917328870719638) (lf 7379562422871689527354) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1148555359906676926) (lf 140753327095916) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8043618172539944263818) (lf 1008913530995081268) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 33539064504365) (lf 7822284264148849655836) (lf 33539064504365) (lf 33539064504365)) (node (lf 17248821471) (lf 9445372551661757775880) (lf 17248821471) (lf 17248821471)) (lf 3375385)) (node (node (lf 55528894341157) (lf 963886877818667092) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592305) (lf 6420241649148895789096) (lf 4362592305) (lf 4362592305)) (node (lf 139104127590605) (lf 8781442893991406600212) (lf 139104127590605) (lf 139104127590605)) (lf 3359063))) (node (node (node (lf 4764852231) (lf 711654512359882780) (lf 4764852231) (lf 4764852231)) (node (lf 103365905588388) (lf 711652311524687896) (lf 103365905588388) (lf 103365905588388)) (node (lf 7449731143) (lf 9371909854331165917228) (lf 7449731143) (lf 7449731143)) (node (lf 17114833147) (lf 8707746011679214305340) (lf 17114833147) (lf 17114833147))) (node (node (lf 117108525670547) (lf 1116985075893731368) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098979476296204436) (lf 7379454319987958022172) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16711852185) (lf 1008911877164236864) (lf 16711852185) (lf 16711852185)) (lf 70926889525313)) (node (node (lf 103364630364308) (lf 963872584167505978) (lf 103364630364308) (lf 103364630364308)) (node (lf 95509714830349899516968988) (lf 963856089681149980) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 130307497681093) (lf 103363220307976) (lf 130307497681093) (lf 130307497681093)) (lf 3195179)) (node (node (lf 8412526037914533249156) (lf 117657073221718) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231119024) (lf 7379562412976084877352) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140203773452463) (lf 140747421515796) (lf 140203773452463) (lf 140203773452463)) (lf 3309933))) (node (node (node (lf 10268778631) (lf 954848892238331932) (lf 10268778631) (lf 10268778631)) (node (lf 131404458745999) (lf 9297933715856727310360) (lf 131404458745999) (lf 131404458745999)) (node (lf 1843405) (lf 7379508373079091216430) (lf 1843405) (lf 1843405)) (node (lf 14020088513050675347516) (lf 130855037943876) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1677910035) (lf 1026927928967725100) (lf 1677910035) (lf 1677910035)) (node (lf 8120705081) (lf 8412490002516081475612) (lf 8120705081) (lf 8120705081)) (node (lf 16846151899) (lf 9150593976835685220424) (lf 16846151899) (lf 16846151899)) (lf 141303956119745)) (node (node (lf 122608365592719) (lf 963875882702389312) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472861) (lf 9372062967922403770396) (lf 139101174472861) (lf 139101174472861)) (node (lf 1612345298024710182) (lf 8707863076682223829000) (lf 1612345298024710182) (lf 1612345298024710182)) (lf 3424567)) (node (node (lf 15503515783) (lf 1135030264486920288) (lf 15503515783) (lf 15503515783)) (node (lf 8412670170696942895236) (lf 9298167911833444024360) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1007733) (lf 129752707727386) (lf 1007733) (lf 1007733)) (lf 3449251))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 26940786647049) (lf 125353654616164) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217785703672605851654) (lf 1144006672785473576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1666398940121808978) (lf 140747824168986) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 13490266249) (lf 1026906486276390940) (lf 13490266249) (lf 13490266249)) (node (lf 1071961176664227982) (lf 9150368770466037219352) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704933395) (lf 8265006131814288850990) (lf 5704933395) (lf 5704933395)) (node (lf 141304224719085) (lf 129755526299716) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10671562903) (lf 1135001673426501676) (lf 10671562903) (lf 10671562903)) (node (lf 12416622761) (lf 9371720694350722990108) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 1117002666804641864) (lf 1826911) (lf 1826911)) (lf 1157564758855778496)) (node (node (lf 999903581552427150) (lf 1026927930309902400) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 7084401006900703232156) (lf 7379454321087469649950) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407143297191) (lf 6493947546356924235790) (lf 131407143297191) (lf 131407143297191)) (lf 3391803))) (node (node (node (lf 1335443) (lf 711652313336627224) (lf 1335443) (lf 1335443)) (node (lf 828759099802157192) (lf 138547794247792) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1646789) (lf 9371756731943835041836) (lf 1646789) (lf 1646789)) (node (lf 7852564565) (lf 130852890460196) (lf 7852564565) (lf 7852564565))) (node (node (lf 13892837519) (lf 900806796221415454) (lf 13892837519) (lf 13892837519)) (node (lf 106114751783085) (lf 9150593950447406153752) (lf 106114751783085) (lf 106114751783085)) (node (lf 16443416725) (lf 7084387492795500675124) (lf 16443416725) (lf 16443416725)) (node (lf 141304358985951) (lf 129757271130206) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 828746454143238280) (lf 1135014320159031342) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138001394393243) (lf 9297969746852769595420) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699579551) (lf 9372063005305799114848) (lf 140202699579551) (lf 140202699579551)) (lf 3244301)) (node (node (lf 1335331) (lf 1026930675532202056) (lf 1335331) (lf 1335331)) (node (lf 12953575599) (lf 8265006123018195828766) (lf 12953575599) (lf 12953575599)) (node (lf 16846282987) (lf 122055320911886) (lf 16846282987) (lf 16846282987)) (lf 3342661))) (node (node (node (lf 11074183301) (lf 1026927927625547800) (lf 11074183301) (lf 11074183301)) (node (lf 3288703013) (lf 8264843990133075312664) (lf 3288703013) (lf 3288703013)) (node (lf 1695883) (lf 9298059827641410191404) (lf 1695883) (lf 1695883)) (node (lf 1693423836756607032) (lf 122057602613296) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 29139004465171) (lf 864783496760524840) (lf 29139004465171) (lf 29139004465171)) (node (lf 11363716797751741415444) (lf 7895918118056491204636) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 15101255881) (lf 7896107289032050409536) (lf 15101255881) (lf 15101255881)) (lf 70927023841345)) (node (node (lf 237595) (lf 107214464221236) (lf 237595) (lf 237595)) (node (lf 68723570860061) (lf 9371810766343270563868) (lf 68723570860061) (lf 68723570860061)) (node (lf 15504023779) (lf 8191020976244990836744) (lf 15504023779) (lf 15504023779)) (lf 3293467)) (node (node (lf 99517413499043) (lf 116561319690324) (lf 99517413499043) (lf 99517413499043)) (node (lf 96718788228421268288241712) (lf 8264916056523206393896) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1135037413930401964) (lf 107762072190996) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3162463))) (node (node (node (lf 11208351879) (lf 878296495806578716) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 756688307798474776) (lf 1433647) (lf 1433647)) (node (lf 1695943) (lf 9150611975841031946284) (lf 1695943) (lf 1695943)) (node (lf 17114816731) (lf 122058407919676) (lf 17114816731) (lf 17114816731))) (node (node (lf 117110136316053) (lf 1144021519011135528) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564839) (lf 756690506821730332) (lf 1564839) (lf 1564839)) (node (lf 1117015867253227720) (lf 9298185939426093072448) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70926084087873)) (node (node (lf 2080563215) (lf 102263910432826) (lf 2080563215) (lf 2080563215)) (node (lf 103916399665325) (lf 9150593952646429409308) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307497435301) (lf 9445615746041636225032) (lf 130307497435301) (lf 130307497435301)) (lf 3211569)) (node (node (lf 3154452519) (lf 1135024766928781398) (lf 3154452519) (lf 3154452519)) (node (lf 1630403) (lf 864783494948585512) (lf 1630403) (lf 1630403)) (node (lf 1144045712696787118) (lf 96767358402586) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3441009)))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (node (lf 10920688686960707141640) (lf 1135032459752079460) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 8486466157489772093634) (lf 6641611587432091074604) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2056419) (lf 7305757420083579682852) (lf 2056419) (lf 2056419))) (node (node (lf 17985404932) (lf 107212853608476) (lf 17985404932) (lf 17985404932)) (node (lf 62125695688749) (lf 8264952076524132401176) (lf 62125695688749) (lf 62125695688749)) (node (lf 8043744303020015894674) (lf 900815590502498350) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153060609606975724) (lf 122059079008326) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14429708439) (lf 810743599766863918) (lf 14429708439) (lf 14429708439)) (node (lf 12953526425) (lf 7379481341585722294300) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701855) (lf 9372062992111659581512) (lf 69825498701855) (lf 69825498701855)) (lf 3252619)) (node (node (lf 6509813789) (lf 1116998270033264704) (lf 6509813789) (lf 6509813789)) (node (lf 9298010295745849426076) (lf 6862963501421172195358) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 130857387475110) (lf 8191147080333092323342) (lf 130857387475110) (lf 130857387475110)) (lf 3309885))) (node (node (node (lf 73733) (lf 810731505138958360) (lf 73733) (lf 73733)) (node (lf 1342130966965370924) (lf 1135043454868357240) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 745551) (lf 8412553061706957799468) (lf 745551) (lf 745551)) (node (lf 16712114405) (lf 9445795905419894161444) (lf 16712114405) (lf 16712114405))) (node (node (lf 1450127) (lf 1008893187278503966) (lf 1450127) (lf 1450127)) (node (lf 12953460911) (lf 1134990677303492632) (lf 12953460911) (lf 12953460911)) (node (lf 1540278906820018198) (lf 864790092018352180) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 140204578824415) (lf 2097280) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10404369013426366930962) (lf 878307492533633076) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 137451571470490) (lf 8264979100320919928860) (lf 137451571470490) (lf 137451571470490)) (node (lf 9371954918371161129118) (lf 1135043453861691504) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162383)) (node (node (lf 15235080355) (lf 109960491827272) (lf 15235080355) (lf 15235080355)) (node (lf 12819325087) (lf 9371846796239801221150) (lf 12819325087) (lf 12819325087)) (node (lf 68727060930605) (lf 84672327663636) (lf 68727060930605) (lf 68727060930605)) (lf 3162443))) (node (node (node (lf 1105927) (lf 107212585173016) (lf 1105927) (lf 1105927)) (node (lf 4094009381) (lf 9371648634557661675544) (lf 4094009381) (lf 4094009381)) (node (lf 1794187) (lf 9150539918246993887276) (lf 1794187) (lf 1794187)) (node (lf 16712114361) (lf 122057602613296) (lf 16712114361) (lf 16712114361))) (node (node (lf 46732801187861) (lf 954870334661230632) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996881045) (lf 9150296715071022415900) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430052505) (lf 900825486107148352) (lf 14430052505) (lf 14430052505)) (lf 70927023743073)) (node (node (lf 4093878293) (lf 1135014320561684532) (lf 4093878293) (lf 4093878293)) (node (lf 68723839311917) (lf 8265096193911231774748) (lf 68723839311917) (lf 68723839311917)) (node (lf 8634112179769926238370) (lf 8191047997842755108872) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3227941)) (node (node (lf 125905692598437) (lf 1135023667417153620) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197728441) (lf 9371720700947792756776) (lf 141300197728441) (lf 141300197728441)) (node (lf 62129856897071) (lf 122055723565076) (lf 62129856897071) (lf 62129856897071)) (lf 3375461))) (node (node (node (lf 1122313) (lf 878300893853155356) (lf 1122313) (lf 1122313)) (node (lf 3154436111) (lf 6641602569237720039448) (lf 3154436111) (lf 3154436111)) (node (lf 14966972615) (lf 9298194935630231552044) (lf 14966972615) (lf 14966972615)) (node (lf 9372081034554964132026) (lf 9445795918614033694780) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6641530511650192507012) (lf 878304193461829676) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515577) (lf 6420241642551826022428) (lf 1515577) (lf 1515577)) (node (lf 1117015867253129368) (lf 1144019866925006912) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 141304359002305)) (node (node (lf 17044242358287) (lf 1135014320964337722) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100906021037) (lf 9150611967044938924060) (lf 139100906021037) (lf 139100906021037)) (node (lf 1062975421309026468) (lf 8781541966586139164680) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3391797)) (node (node (lf 11745435815) (lf 1026943873429831776) (lf 11745435815) (lf 11745435815)) (node (lf 55531042054213) (lf 8265042157312772997160) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856946225) (lf 107762474844186) (lf 62129856946225) (lf 62129856946225)) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 126453166243942) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 783720900679024684) (lf 1646665) (lf 1646665)) (node (lf 2007157) (lf 9445579732637779984420) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 1135014318951071772) (lf 1171471) (lf 1171471)) (node (lf 35737416605737) (lf 8265006119719660945432) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531287650685304852) (lf 8486511175887282241582) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1139548161054703804) (lf 140750776959046) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1677893641) (lf 900827139535339566) (lf 1677893641) (lf 1677893641)) (node (lf 16711622809) (lf 8412499009715336232988) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424395685918) (lf 1008923971792142422) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3547567)) (node (node (lf 4362313753) (lf 1144019867797536832) (lf 4362313753) (lf 4362313753)) (node (lf 8523358271) (lf 774706004842872862) (lf 8523358271) (lf 8523358271)) (node (lf 8255283307) (lf 9445579720543152078862) (lf 8255283307) (lf 8255283307)) (lf 3440961))) (node (node (node (lf 172037) (lf 900803497686532120) (lf 172037) (lf 172037)) (node (lf 4094042157) (lf 1144052853146370172) (lf 4094042157) (lf 4094042157)) (node (lf 1695949) (lf 9371783753541599313964) (lf 1695949) (lf 1695949)) (node (lf 16980549845) (lf 107763951239216) (lf 16980549845) (lf 16980549845))) (node (node (lf 1812127763) (lf 1116979578335592478) (lf 1812127763) (lf 1812127763)) (node (lf 12953460905) (lf 6198817663272125448220) (lf 12953460905) (lf 12953460905)) (node (lf 14967038103) (lf 1008905280094470196) (lf 14967038103) (lf 14967038103)) (node (lf 1153061709118554302) (lf 140752387571806) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 120409073901723) (lf 954870335466537012) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738222026797) (lf 9297996768450533867548) (lf 35738222026797) (lf 35738222026797)) (node (lf 8657838175) (lf 5460875831733246869512) (lf 8657838175) (lf 8657838175)) (lf 3391763)) (node (node (lf 29140078370853) (lf 1135017070347386952) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325151) (lf 1134993975838375966) (lf 17114325151) (lf 17114325151)) (node (lf 13429788191944845590572) (lf 8191147083631627206676) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3391829))) (node (node (node (lf 4764803079) (lf 1135014318682636312) (lf 4764803079) (lf 4764803079)) (node (lf 130304007577765) (lf 7084261376612771282968) (lf 130304007577765) (lf 130304007577765)) (node (lf 1941709) (lf 8412679162496524402732) (lf 1941709) (lf 1941709)) (node (lf 8523849851) (lf 140749300564016) (lf 8523849851) (lf 8523849851))) (node (node (lf 86321931657363) (lf 1026927928699289640) (lf 86321931657363) (lf 86321931657363)) (node (lf 846777897163456660) (lf 6420223628153316507676) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 15101239449) (lf 954868681635692608) (lf 15101239449) (lf 15101239449)) (lf 70926889590881)) (node (node (lf 103364630364308) (lf 878307492936286266) (lf 103364630364308) (lf 103364630364308)) (node (lf 68723570745373) (lf 9298113862040845713436) (lf 68723570745373) (lf 68723570745373)) (node (lf 59930162274341) (lf 90169080578056) (lf 59930162274341) (lf 59930162274341)) (lf 3424553)) (node (node (lf 6641602578041397330052) (lf 1008923977362178134) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9445602264933595545776) (lf 783718701655769128) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 110620845065368920025317422) (lf 122055723565076) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3408231))) (node (node (node (lf 9740205152082650513412) (lf 878307490923020316) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 91277957943850287122137102) (lf 8264916047727113371672) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14966972559) (lf 9298276000423524368428) (lf 14966972559) (lf 14966972559)) (node (lf 114852675792889672658419772) (lf 122058944790596) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7822230220957683957892) (lf 1008900883859898412) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120639541) (lf 7822194192156302082076) (lf 8120639541) (lf 8120639541)) (node (lf 8255168603) (lf 9371900862525073948744) (lf 8255168603) (lf 8255168603)) (lf 141304224751841)) (node (node (lf 122606218076303) (lf 900827140743299136) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472885) (lf 1134992876326748188) (lf 139101174472885) (lf 139101174472885)) (node (lf 1892455) (lf 130851011411976) (lf 1892455) (lf 1892455)) (lf 3522869)) (node (node (lf 15503515811) (lf 1117015862219309152) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172896167502018) (lf 9371846801737359360040) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13577380161132323242032) (lf 108861986488346) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3375481)))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 828759099802173604) (lf 1135033563021803622) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 110514274869385) (lf 7084360466799689891884) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121131061) (lf 8707755005684329529380) (lf 8121131061) (lf 8121131061))) (node (node (lf 1216014783430770703) (lf 774706006654812190) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11215908654132681343016) (lf 8265042148516679974936) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14295916741) (lf 9371954891426951331886) (lf 14295916741) (lf 14295916741)) (node (lf 14093889002893577404478) (lf 129755660517446) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 101715094446217) (lf 95666840666158) (lf 101715094446217) (lf 101715094446217)) (node (lf 8254890043) (lf 9371729701549977747484) (lf 8254890043) (lf 8254890043)) (node (lf 140202833862815) (lf 1117015860944175200) (lf 140202833862815) (lf 140202833862815)) (lf 3227913)) (node (node (lf 1297071879068287000) (lf 963880280748900424) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 4228243487) (lf 783713204097630238) (lf 4228243487) (lf 4228243487)) (node (lf 16040960235) (lf 108861181181966) (lf 16040960235) (lf 16040960235)) (lf 3178821))) (node (node (node (lf 4630814725) (lf 963877532842246168) (lf 4630814725) (lf 4630814725)) (node (lf 368677) (lf 6346382606463792283672) (lf 368677) (lf 368677)) (node (lf 1679499) (lf 9150449846254446313516) (lf 1679499) (lf 1679499)) (node (lf 16443416757) (lf 8781532981377116962864) (lf 16443416757) (lf 16443416757))) (node (node (lf 14161191059) (lf 878296496611885096) (lf 14161191059) (lf 14161191059)) (node (lf 33538661720085) (lf 6862900449926877265948) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101255893) (lf 9298023806540972556346) (lf 15101255893) (lf 15101255893)) (lf 2105473)) (node (node (lf 8043618171440365453450) (lf 1026919680415924276) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 8265006121918684200988) (lf 33539064504349) (lf 33539064504349)) (node (lf 2105569) (lf 5682263782215928414216) (lf 2105569) (lf 2105569)) (lf 3408153)) (node (node (lf 88255274378863047984037892) (lf 1008922874092453972) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575921) (lf 6862963506918730334248) (lf 4362575921) (lf 4362575921)) (node (lf 139104127590573) (lf 103364025614356) (lf 139104127590573) (lf 139104127590573)) (lf 3408215))) (node (node (node (lf 10134560903) (lf 878288799225069596) (lf 10134560903) (lf 10134560903)) (node (lf 129754184655012) (lf 9150296712871999160344) (lf 129754184655012) (lf 129754184655012)) (node (lf 5302181903) (lf 8412724198492798189612) (lf 5302181903) (lf 5302181903)) (node (lf 16980599019) (lf 108864268189756) (lf 16980599019) (lf 16980599019))) (node (node (lf 86321931657349) (lf 1116999921246863400) (lf 86321931657349) (lf 86321931657349)) (node (lf 1396149973103722518) (lf 7822176177757792567324) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 16711950537) (lf 9150593972437638709312) (lf 16711950537) (lf 16711950537)) (lf 70926889394241)) (node (node (lf 12617752724) (lf 1008908580441292858) (lf 12617752724) (lf 12617752724)) (node (lf 106115557187765) (lf 9150548916650155622428) (lf 106115557187765) (lf 106115557187765)) (node (lf 130307497681061) (lf 103363220307976) (lf 130307497681061) (lf 130307497681061)) (lf 3244331)) (node (node (lf 8412526040113556504708) (lf 117660831318102) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620096901296) (lf 7822284270745919422504) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140203773255855) (lf 9445795896623801139220) (lf 140203773255855) (lf 140203773255855)) (lf 3342701))) (node (node (node (lf 92919001325703) (lf 954870333855924252) (lf 92919001325703) (lf 92919001325703)) (node (lf 855780697969049742) (lf 9371720692151699734552) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1843401) (lf 8264952088618760306734) (lf 1843401) (lf 1843401)) (node (lf 14020102025498824900668) (lf 140750642741316) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 2080579607) (lf 94567329038380) (lf 2080579607) (lf 2080579607)) (node (lf 3825541145) (lf 8486276978811053899804) (lf 3825541145) (lf 3825541145)) (node (lf 14967070875) (lf 9298167929425630068808) (lf 14967070875) (lf 14967070875)) (lf 1157564759124410592)) (node (node (lf 855771350710796430) (lf 963877535526600768) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 103915996946589) (lf 9372080982320913285148) (lf 103915996946589) (lf 103915996946589)) (node (lf 1612349146650951718) (lf 129751499767816) (lf 1612349146650951718) (lf 1612349146650951718)) (lf 3473719)) (node (node (lf 8486285992611741450374) (lf 1144037459983581280) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172895966150788) (lf 9371954888128416448552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 958547) (lf 130852219371546) (lf 958547) (lf 958547)) (lf 3473785))))) (node (node (node (node (node (lf 286727) (lf 3375485) (lf 286727) (lf 286727)) (node (lf 31339370061833) (lf 125357412712548) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217821732469624815622) (lf 9298275998224501112872) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056437) (lf 9445795899922336022554) (lf 2056437) (lf 2056437))) (node (node (lf 7379454317793297612932) (lf 1026927927893983260) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1450033) (lf 9297942723055982067736) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 8265042160611307880494) (lf 14698586323) (lf 14698586323)) (node (lf 141304224719037) (lf 130855037943876) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14429659287) (lf 1135014320024813612) (lf 14429659287) (lf 14429659287)) (node (lf 12416622745) (lf 6641611578635998052380) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701915) (lf 1135017065582559304) (lf 69825498701915) (lf 69825498701915)) (lf 1157563659344150720)) (node (node (lf 8191210140077751713934) (lf 1035935129564659776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808194401697964) (lf 8264898036627138740254) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 130857387704518) (lf 9445426598155821203470) (lf 130857387704518) (lf 130857387704518)) (lf 3440955))) (node (node (node (lf 1597587) (lf 756688309610414104) (lf 1597587) (lf 1597587)) (node (lf 3959808045) (lf 138551552344176) (lf 3959808045) (lf 3959808045)) (node (lf 13490495625) (lf 7084387488397454164012) (lf 13490495625) (lf 13490495625)) (node (lf 7852564533) (lf 129753378816036) (lf 7852564533) (lf 7852564533))) (node (node (lf 7600842271574514024582) (lf 900827138461597726) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879702701) (lf 9298167903037351002136) (lf 11879702701) (lf 11879702701)) (node (lf 1098995421161226388) (lf 9297996781644673400884) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304358887647) (lf 130856782774366) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1269787) (lf 1144009972192886830) (lf 1269787) (lf 1269787)) (node (lf 104466222637210) (lf 9371756723147742019612) (lf 104466222637210) (lf 104466222637210)) (node (lf 9371954918371161194702) (lf 9372081019704308629600) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3260685)) (node (node (lf 303139) (lf 1026930679290298440) (lf 303139) (lf 303139)) (node (lf 12953575583) (lf 864777997390446622) (lf 12953575583) (lf 12953575583)) (node (lf 1941613) (lf 129751902421006) (lf 1941613) (lf 1941613)) (lf 3162439))) (node (node (node (lf 13221666949) (lf 1035911486507892760) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416805) (lf 702645112269930520) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794243) (lf 9371846803936382615596) (lf 1794243) (lf 1794243)) (node (lf 206716307144760) (lf 1441840) (lf 206716307144760) (lf 206716307144760))) (node (node (lf 29139004497941) (lf 878307491728326696) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447589) (lf 8264852999531353325596) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711950551) (lf 8265042170506912530496) (lf 16711950551) (lf 16711950551)) (lf 70927023808625)) (node (node (lf 1946378261) (lf 1116991672963498036) (lf 1946378261) (lf 1946378261)) (node (lf 35738221977645) (lf 8412616103305648078876) (lf 35738221977645) (lf 35738221977645)) (node (lf 15772459235) (lf 81372987424776) (lf 15772459235) (lf 15772459235)) (lf 3178785)) (node (node (lf 125906229436579) (lf 1117009265149542484) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691421873) (lf 774711502401011752) (lf 106115691421873) (lf 106115691421873)) (node (lf 1135037413527748780) (lf 108861583835156) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3211615))) (node (node (node (lf 13355835527) (lf 783712106397941788) (lf 13355835527) (lf 13355835527)) (node (lf 3288719375) (lf 9150341748868272947224) (lf 3288719375) (lf 3288719375)) (node (lf 1827023) (lf 9298185928430976794668) (lf 1827023) (lf 1827023)) (node (lf 17114816699) (lf 129754989428796) (lf 17114816699) (lf 17114816699))) (node (node (lf 99516339626117) (lf 878297596391964716) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564823) (lf 9150341751067296202780) (lf 1564823) (lf 1564823)) (node (lf 1008923978503880856) (lf 1035933474928508992) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 116061638510497148122693696)) (node (node (lf 6375596055) (lf 107214866874426) (lf 6375596055) (lf 6375596055)) (node (lf 103916399665309) (lf 9298167905236374257692) (lf 103916399665309) (lf 103916399665309)) (node (lf 134705543946405) (lf 108860778528776) (lf 134705543946405) (lf 134705543946405)) (lf 3244337)) (node (node (lf 6912548903) (lf 1144031962425442390) (lf 6912548903) (lf 6912548903)) (node (lf 1728707) (lf 9150449844055423057960) (lf 1728707) (lf 1728707)) (node (lf 1144045712428351662) (lf 8781442897289941483546) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 1138821) (lf 1138821)) (node (lf 10920724715757726105608) (lf 1135032463510175844) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7896134315035445444742) (lf 7084333445201925619756) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056403) (lf 103365099356196) (lf 2056403) (lf 2056403))) (node (node (lf 17985536004) (lf 1116978478823964700) (lf 17985536004) (lf 17985536004)) (node (lf 35737416622121) (lf 810731503327019032) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 9150485876150976970798) (lf 1744981) (lf 1744981)) (node (lf 9445872513900345131196) (lf 1622086) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7895918115861830975622) (lf 878300895061114926) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711688377) (lf 7822203199355556839452) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451359) (lf 9372081006510169096264) (lf 69825364451359) (lf 69825364451359)) (lf 3318163)) (node (node (lf 4362330137) (lf 1116999922857476160) (lf 4362330137) (lf 4362330137)) (node (lf 1564735) (lf 7822194193255813709854) (lf 1564735) (lf 1564735)) (node (lf 1071983720075411622) (lf 96766553096206) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 837753102903230488) (lf 1409359877) (lf 1409359877)) (node (lf 1342130966965354530) (lf 1135043458626453624) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 876623) (lf 837764096207568940) (lf 876623) (lf 876623)) (node (lf 16712114389) (lf 103365904662576) (lf 16712114389) (lf 16712114389))) (node (node (lf 1450121) (lf 1026907585788018718) (lf 1450121) (lf 1450121)) (node (lf 106114751766697) (lf 1143997876692451352) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967038163) (lf 9298023803242437673012) (lf 14967038163) (lf 14967038163)) (node (lf 140204578824383) (lf 140753327095916) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 87421711769747) (lf 900818890849321012) (lf 87421711769747) (lf 87421711769747)) (node (lf 137451705688218) (lf 8412553052910864777244) (lf 137451705688218) (lf 137451705688218)) (node (lf 9371954918370892693662) (lf 1144050653250650224) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3211535)) (node (node (lf 124255955353763) (lf 109964249923656) (lf 124255955353763) (lf 124255955353763)) (node (lf 17114325179) (lf 1008893185466564638) (lf 17114325179) (lf 17114325179)) (node (lf 68726792429613) (lf 84672327663636) (lf 68726792429613) (lf 68726792429613)) (lf 3195211))) (node (node (node (lf 1006706695) (lf 1116976279800709144) (lf 1006706695) (lf 1006706695)) (node (lf 7315234853) (lf 6198817661073102192664) (lf 7315234853) (lf 7315234853)) (node (lf 1925259) (lf 9298113870836938735660) (lf 1925259) (lf 1925259)) (node (lf 17249018041) (lf 8781650074967428808752) (lf 17249018041) (lf 17249018041))) (node (node (lf 83417800140907063963435012) (lf 963862688562855976) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702859460773) (lf 9297870667660967264284) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711868569) (lf 9150485886046581620800) (lf 16711868569) (lf 16711868569)) (lf 70927023743041)) (node (node (lf 499741) (lf 1144013270727770164) (lf 499741) (lf 499741)) (node (lf 68723839311901) (lf 8412670146501176623132) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 84671522357256) (lf 1876069) (lf 1876069)) (lf 3309861)) (node (node (lf 125906229469349) (lf 1144030862913814612) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197728433) (lf 7084333443002902364200) (lf 141300197728433) (lf 141300197728433)) (node (lf 69826572574767) (lf 1212436) (lf 69826572574767) (lf 69826572574767)) (lf 3391845))) (node (node (node (lf 40134926082057) (lf 837755301926486044) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228243471) (lf 6862963498122637312024) (lf 4228243471) (lf 4228243471)) (node (lf 16040714439) (lf 1116987273641852972) (lf 16040714439) (lf 16040714439)) (node (lf 2072701) (lf 108864805060676) (lf 2072701) (lf 2072701))) (node (node (lf 7822122132367603810436) (lf 864785695783780396) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362543157) (lf 6862963500321660567580) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867118911640) (lf 9298276011418640646208) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 141304358969569)) (node (node (lf 52228882915343) (lf 1144016569262653498) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021021) (lf 9298185919634883772444) (lf 139100906021021) (lf 139100906021021)) (node (lf 1099004218327990436) (lf 122054918258696) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424565)) (node (node (lf 11342766215) (lf 1035951072684589152) (lf 11342766215) (lf 11342766215)) (node (lf 11953868501719538221060) (lf 900812291967615016) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 70926084202545) (lf 8191237158922709663770) (lf 70926084202545) (lf 70926084202545)) (lf 3424627)))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (node (lf 101716705222821) (lf 126456924340326) (lf 101716705222821) (lf 101716705222821)) (node (lf 40136939708425) (lf 9150368781461153497132) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389599349) (lf 107763145932836) (lf 8389599349) (lf 8389599349))) (node (node (lf 1215997190170861574) (lf 1144000076588236828) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 62125695672361) (lf 864774698855563288) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544308434414017740820) (lf 1008901981559586862) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1153060609204256956) (lf 122059079008326) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10330428896601853558792) (lf 954870335063883822) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1531963) (lf 783712104586002460) (lf 1531963) (lf 1531963)) (node (lf 140202833862875) (lf 1026943867859796064) (lf 140202833862875) (lf 140202833862875)) (lf 3383707)) (node (node (lf 6509797401) (lf 1144021520621748288) (lf 6509797401) (lf 6509797401)) (node (lf 4228341807) (lf 9150359766565317345310) (lf 4228341807) (lf 4228341807)) (node (lf 893035) (lf 7305793436785970806798) (lf 893035) (lf 893035)) (lf 3473729))) (node (node (node (lf 303109) (lf 900827138058944536) (lf 303109) (lf 303109)) (node (lf 401453) (lf 1144052856904466556) (lf 401453) (lf 401453)) (node (lf 1679555) (lf 7379562415175108132908) (lf 1679555) (lf 1679555)) (node (lf 16980549813) (lf 8191237171017337569328) (lf 16980549813) (lf 16980549813))) (node (node (lf 10109185061857406386195) (lf 1134993976845107230) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 864788446912544936) (lf 6346391615862070296604) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430036119) (lf 1116991671688364084) (lf 14430036119) (lf 14430036119)) (node (lf 1153061709118423230) (lf 9445804944504986124382) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 6862900449933387776138) (lf 963869285632622644) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738222026781) (lf 9371783744745506291740) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843423) (lf 6936615357632695353352) (lf 1843423) (lf 1843423)) (lf 3227925)) (node (node (lf 55528357437477) (lf 1144024265844047944) (lf 55528357437477) (lf 55528357437477)) (node (lf 9371810785588751483038) (lf 1144001175227334686) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 139104127639781) (lf 96766955749396) (lf 139104127639781) (lf 139104127639781)) (lf 3424597))) (node (node (node (lf 1543626759) (lf 1143997877564981272) (lf 1543626759) (lf 1543626759)) (node (lf 130304812916909) (lf 7379409281792660979736) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906480325) (lf 9150548925446248644652) (lf 15906480325) (lf 15906480325)) (node (lf 8389615675) (lf 107764756545596) (lf 8389615675) (lf 8389615675))) (node (node (lf 99516071190675) (lf 92368305782824) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098981675520925860) (lf 6862945485923151052828) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16711852233) (lf 9298113881832055013440) (lf 16711852233) (lf 16711852233)) (lf 70926889590849)) (node (node (lf 10537353364) (lf 900822189384204346) (lf 10537353364) (lf 10537353364)) (node (lf 95507501207548606221221916) (lf 9371900838335818137628) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 13134604257418382426148) (lf 96766150443016) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3457321)) (node (node (lf 8412526040113757855906) (lf 1026938372113596502) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1153027620231151800) (lf 7084360464600666636328) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 110621361578709332567638062) (lf 129752305074196) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3457383))) (node (node (node (lf 9740205152083657170950) (lf 900805696709787676) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131403519221927) (lf 8412490000317058220056) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040714383) (lf 9372062976718496792620) (lf 16040714383) (lf 16040714383)) (node (lf 14020102025499227619388) (lf 1605700) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 7822230220957885309060) (lf 1008913530458210348) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362543145) (lf 7895981168451274506268) (lf 4362543145) (lf 4362543145)) (node (lf 6376087579) (lf 9371909869724328706120) (lf 6376087579) (lf 6376087579)) (lf 141304224751809)) (node (node (lf 122608365592731) (lf 954868683447631936) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557073053) (lf 1144000075715706908) (lf 106115557073053) (lf 106115557073053)) (node (lf 1612349146651181126) (lf 140746616209416) (lf 1612349146651181126) (lf 1612349146651181126)) (lf 3359031)) (node (node (lf 11745419399) (lf 1117015865977405536) (lf 11745419399) (lf 11745419399)) (node (lf 7822338331541218279556) (lf 1008898683024703528) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1657395039200722992) (lf 122056126218266) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 3408249)))) (node (node (node (node (lf 1204363) (lf 3309953) (lf 1204363) (lf 1204363)) (node (lf 792726454291169416) (lf 1144040762276560998) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1646791) (lf 810742498443296812) (lf 1646791) (lf 1646791)) (node (lf 8389566565) (lf 122056797306916) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671480967) (lf 810734803673841694) (lf 10671480967) (lf 10671480967)) (node (lf 11216124826914795126824) (lf 900803495874592792) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14295916693) (lf 8486529190285791756334) (lf 14295916693) (lf 14295916693)) (node (lf 14093889002893577273406) (lf 130855172161606) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 10268876937) (lf 107214061568046) (lf 10268876937) (lf 10268876937)) (node (lf 8254873627) (lf 6862999529118679597084) (lf 8254873627) (lf 8254873627)) (node (lf 140202699612375) (lf 1135030259722092640) (lf 140202699612375) (lf 140202699612375)) (lf 3326217)) (node (node (lf 1297089471254331416) (lf 963880284506996808) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 8523341871) (lf 9297942726354516951070) (lf 8523341871) (lf 8523341871)) (node (lf 15906726115) (lf 122055320911886) (lf 15906726115) (lf 15906726115)) (lf 3195205))) (node (node (node (lf 10000343173) (lf 1008889888743620632) (lf 10000343173) (lf 10000343173)) (node (lf 7315234853) (lf 6641530511643681980440) (lf 7315234853) (lf 7315234853)) (node (lf 1695939) (lf 9298023798844391161900) (lf 1695939) (lf 1695939)) (node (lf 9298276040562678857908) (lf 108863462883376) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14161240211) (lf 810740301231980584) (lf 14161240211) (lf 14161240211)) (node (lf 11363464596172608667668) (lf 7084261378811794538524) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14430150857) (lf 9371846811632964010042) (lf 14430150857) (lf 14430150857)) (lf 70927023841401)) (node (node (lf 8043618172539877081226) (lf 1026927929504596020) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570860085) (lf 864776897878818844) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859683) (lf 7231790284410349322248) (lf 1859683) (lf 1859683)) (lf 3490073)) (node (node (lf 88255274414894044026257412) (lf 1008922877850550356) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8657575997) (lf 7084324435803647606824) (lf 8657575997) (lf 8657575997)) (node (lf 1135037413930598604) (lf 103364025614356) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3424599))) (node (node (node (lf 11208302727) (lf 756690508633669660) (lf 11208302727) (lf 11208302727)) (node (lf 129754989985965) (lf 6346436649659320827928) (lf 129754989985965) (lf 129754989985965)) (node (lf 7449862223) (lf 1008900882047959084) (lf 7449862223) (lf 7449862223)) (node (lf 16980599003) (lf 108864268189756) (lf 16980599003) (lf 16980599003))) (node (node (lf 99516339658901) (lf 1134999474403246120) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564857) (lf 7895963154052764991516) (lf 1564857) (lf 1564857)) (node (lf 15101141145) (lf 9298167925027583557696) (lf 15101141145) (lf 15101141145)) (lf 70926621089889)) (node (node (lf 1302559) (lf 1008913531397734458) (lf 1302559) (lf 1302559)) (node (lf 106115557187757) (lf 9371909845535072895004) (lf 106115557187757) (lf 106115557187757)) (node (lf 125909316706469) (lf 7305793433487435923464) (lf 125909316706469) (lf 125909316706469)) (lf 3309867)) (node (node (lf 8412526040113757855876) (lf 1117010364661170262) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 565315) (lf 8265006128515753967656) (lf 565315) (lf 565315)) (node (lf 1144045712696983758) (lf 9445471640749164757018) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3162479))) (node (node (node (lf 10268778629) (lf 963856091493089308) (lf 10268778629) (lf 10268778629)) (node (lf 1071961176731410598) (lf 6641611576436974796824) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 123159128408264) (lf 810743597954924590) (lf 123159128408264) (lf 123159128408264)) (node (lf 141304224768237) (lf 122058944790596) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 5838675991) (lf 107213927350316) (lf 5838675991) (lf 5838675991)) (node (lf 8120639529) (lf 774704905331245084) (lf 8120639529) (lf 8120639529)) (node (lf 14698569883) (lf 9371954905720602493000) (lf 14698569883) (lf 14698569883)) (lf 1157564759124410560)) (node (node (lf 999886538786652302) (lf 1008911878976176192) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139100905971885) (lf 6346436652957855711262) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407143526599) (lf 130851011411976) (lf 131407143526599) (lf 131407143526599)) (lf 3506487)) (node (node (lf 1384489) (lf 1144037463741677664) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1026913081534218280) (lf 1630279) (lf 1630279)) (node (lf 1007715) (lf 140747824168986) (lf 1007715) (lf 1007715)) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p25923 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x212c3678f3b10ad2296405876c90770b8c16f808b011205f2414c829107625da423c6670d6d20ee17182df011602240c7817d115120a617182df0116022406588290a6e061c4528dd51b0605bc6d745738e2e1ddc16e428391b6007c00b800f108e194418a83090506134c26384dd01e626ec49b883b133a021c48c4283908e194418a830f0506132c2b94283908e19441418315061e236c00b800f010e25bc26085728eab1fec3aa496f8ca20c2418a801f001e03cc4b78939137a20fc48c89a092df194418a84e706120c3c17182df011602244b78999125620b436880fd129e3cd444f4999801e007c3288309062a03cc187899912ee20c448c89729333003c00f865106120c5407982e305be022c04486d113a603f44cc88a91e6a273a4e9c6d1062a0b7c42b865b0d6e1494412c193104926a640a87d2933303f40658999105226da4ccc65b0d6e149441488a492df007c00780f30116022479780fd133226a4065896f132222dc36881870a4a28d24b7c6dd12dd26a64e586dd12ed26664a586dd1255211e46d8017001e18c442389370996133c043892f105a01bc6b84847804218c4007862d03b618bc46d801f002e211c26584cf010e03cc4d48839907227044cc81b900de35524d4ce210372255e42189a51233032c41448b1819636c2423c0210c62003c31681db11b6275c417c1b91c410a0e187831505061304269857392f620ec0cd89d2850715cc18a830f050620e44dd8977098e066c4de457386120c54187882d125624dc263819b12710a0e18782e105be236c044882f050625ec458857303ca246414285db13b61b3c4f3428391b626a4065801f001e0c2418a80f3061e005c265808712de003c00b83150996021c26388db105e26a4065801f061203cc17182e105be1114045808900460a0c306858b1e26061c0cd89a11a6a22b2417c82f003e003c184831501e60b8c16f808b0112255c0c388468507131c4d48283033627f436789f085070b7c045832f001e005c18a84cb010e131c184864d11b6008435a86b70bb612bc309854503b60a0c3728965123a07942b949a9862a0c3c418883b098e20fc372884a905f007c0078309062a03cc18782df0116079c7a38573105e22c616f808b12b60cbc333866113ce1b144f14847802e003c42389d91162032c2658087135234d60378d3492af007c0078309062a03cc00b8957108e276406584cb010e20a44d44957803e003c184831501e60c3c16f808b03ce3d1c2b98f49105f131c4ab882f1e5e198419749578196255a7a4c2e305be1134222808b0112256c197866702fa14c24abc31505be022c00b800f0996131c04388291342255c368832f0cce26da7a3c315061e005c007897b1062132c065808712df25cc414c06f1a8d15ce31483150c9a0c3c176843d0046003c1c8833305ba1ddc38b876b05860b0406581b1036a06e441d88291086132c26383f71e5e16f42b948db92de236a777c4811dde3b524b7c8d712de234429b8f47118a0c3c32886070c563c6446f86c111c53d1e36d86cf11be238c315865b0ca20b7c35b496f8dca1b6446288df061e249e31586508fcf1fa43f341038752196c08186b69213249c484822712dd3d161bd81589e87196c3094103889a111404580890046008400b800f0a52040c0be4f3f8c760b6a13bcf3f04ee0ada79dc8311e761b6c15b8f3f10a534d604580891a6a35140b78d3c84ef0ecc35c827705d50a0e21e800f00460fe441f89bd13d624e44d083ed03720a0a7a0c17d0a513cfe32d868d04ae1a4279ec98d0dca27d279dc8310db61b3c42988571e73196c1d986b69b9710046e5457d8b9a10042be4f378e261cfa79ac525030d3cce33386129e630b340ed4f2f907e214c36e88309e5b005c0078f2b823e021a794c23d1e513b363338ecc9e53090c7054f278fa620543a84f25902a1eea6a9c65b0d690a0e0378d5285030a0417282828e7306a40fe46978fc21ce2349c6970c0e1a4a791c66106593c8631a86948adb07d42a5858887bb15b4304857287b30f7416f83d89e3f338469086e11a493c766748d2d0d8a34ba78dc6390ad13c663798f1787521ada78ac31104450f461e883cb05d53c4e259840e8f431fcc3d0441187ca1042788ca3113ea1b444c6422583e2163210fc21f05c20892081c105020614a4226802a9e1f15142c44f0d853e3c2e39188050ec93c2640187588e1b023c392870d0f420fc2783c30307ad3c161ef855507e11d7e1ef8555007a0fc2387c70f0ebd3c0e2ce84508f471e8c3a7c7c90e9d3c0627c86129dff16742e1475b900a1d6a77ec26b01353bee04d8edf9dbe1d6a77cc4fd08a13b6e01b8edb011d3bde23485e29deb00f4102841700aa01d2779c59b04d208aa778c30d07b53bbe30287bd10161fb23d3c8030f4d3bb62f685b09dd7165c2d84ee985ba1dac773c8150eed3b963ac88030e413b8e02d809a9da70ed432d8ed29dc31c84396c8030e591d0640187409dbf20143974edd8fb61f243944edb837a3b66392874d8fe61d3276bc6210ced3b5624084aa9da7147437586b69da3035406e802a9d9f07c41754ecd875e0cba765c477014d3b262ed81f90b1d3b1e0f885889d8b12ec08384ee9d8715042ab42638562098a760c2ef06660f1275fc5410af13af614c828b1941072e0e081cb0055) (q (ReplayFast.packedGroup 6 0x383e0f286191c1d3dd645086e111653dce0c7884292b7062443948ab8a6e3c623e9c1e70c8e1fd438b87770f761f4c16e85790c0612ac4ad839911553dc640a87f4863f0c7c1418f6f9ede1b5c36989889edf289437089909edb214c4c88f6b831e257445b4f5185fe3d427aacf4d04211d5e3f48756863f0a0c18f8f55120a1b4c47e4f5587520a0c7aa89fc9397272c36989c293fb27f404482ad1ecb0f6c170827c9ec7032469a4f558752252c14182271ecd257604580890a3a05fa4a5c08b0cce0cba18fc28312ba003c00f831f06e20ddc076828312963d847a5c8930da6222a4a5c94b0da6250a707c2dd0eee1c5c3fa8646945b03b47b2431f8506257418f88df91be1b4c46b495d90a61b4c425431f85060ea45168f07063d24e607f80fd11550c7e4fe81e512ba03fc07e89390da6276c18f88b2945b0224152827d05c20f524fec91d0da6248a4aec2ff106a022c7b3839705ba1ddc38b876b0fea05644ae8a251286222c30b833f018e0b0a4aec2ff0da6252c46dc61d0c8d056e14188db02b627e447a8f5d0cb625744f1c97f0dc227c24aec3790d261a4431b82b31e95056e14186df0d92235c514828302b627e249cc0ff01fa278c18f88b682b73dac14186df11b6022c010800f0cb623f41bc88350d263d8c348815b12ca16f431b888b03b628144a1833d0372383a46dc28312ba3d5446d89950dc627f246dc28312ba236c32d8f6b11a220fc4bf8f6d127218dc348838114591fe63fd87f89edb0d1c4e34f6b9e5a0a0a4aec28312ba27e64fc89f10daa28924fcc6d30dbe27e27b3c96b0da625924aec28312ba0cc41ba8f671ed3271c49c86df12853d9e007801f050625741bd837501da209c7b2c85f117e3d860638d3492bb08c44ae86df0daa1b247b04f63803e003c32d86910c6a18dc0794f61889e10f45148a250d26196c2e18f5f8c661a424aec83512ba2344045815911020d044f886c70da627f44fc89c70cb63cec49c4f599eb23d764fe86c713e13d6e0c788ac9eb31b7c3648a289eaf06444504f379e6e1ffa7aac6c90d9625fa7a9c2f50c3a36ba41ac08b10693d461088f4f8c8e3d363ab87e90ff93d2e010800f04b616f40ed4f4186060b62796c6df1e231b8c4c44daf85861db438887f70c8d28b60ca888093b324e44e3c2ff0c3a06d44a3c6470582240645287f691b7236c4fc86d712fd236e36a86e3132120b608283b502f91cf619e8dbe83070e9c0be417f82fe0b9c0c142838506022c4dd89c7050636bc4a388db01160084007882d13623cb439e89d902b203841c1884f1202075403781b51aa9276646d82831b5e271c41689b10e7a1134222808b0112007c007888f01da1354261811913ea276426a8f4093b3040c293817f031a22d239ec947003e003c51686230e7a03b426a89f50db2288239ec0c305e2022c044815901c20cc442782c300de1db4388873d022e03e407f80fd13be22d425e817d063e0e9c788482d938e236c1418daf128e022c010801f001e13640768159105a0ddc48081d5036a3882416c4d9109e134441689f4938f236c1418daf128e0bc44e389d89e833cf451049c7928e271c314808b003e003c7a0815702b2030c0798331099a0b0c4ef8f498ee6120438987b9092927661418daf128e236c17889d89e83271c4a3801f001e223c07a80cd1a6927660078947138e18a4045801f13b2030c07980f51e5a04640ac833105861dcc38987b909363d046b84f478e4620143a44f419362111421e841708fe111404580890046005c2648537081e05fc74b8d9d1bea05bc45a49d98116055c44780cd13b13cd6306868c863f0ed418f4daf850636bc79a888e9e7718dc3484f35811605641c083731e5f28b44c686db1441386638a87989b5f022c4de4d35811627660a28dac93a70ea41ed49bb82ae26ea4dec1451bf126ee44789a18116255e6e781471bf122c62a285689153021c6b8483587460c9a416c19b13190c7e0458089021a3cd2141c31f10520a0c31784d30ca222a449c4283863e0a0c46d882d105224e441a865111530c3c49586e5128520d6315894b0db2250a3ebc7e90fad20b641489330952111421e8023002e003c27084dd010e103c1fb882d125e01bc4548941107220d449e48398c5a25bc1708650906b0fb46b148298c620c24328431f91b610f40118021003e005c00782b9063e1944316862f07fa076c4d084e109ba03cc043883912ae06e441488b11069268646d831f0ca218b4315862f00420ae400781db134220bc50686d91409268621e8023001e0ff415c801f137a27ac0dc88291342138c07988b1107d20a61f68e18863f236c15c8283003e003c187864d062a20a426e84d701e60c7c4bb88311333032c6e7431f8952008c00f844d091a003c15c80f305c60b7c4cc80ff033626f4240862901960c7c30689bb12ba198479989f90d8a27f24ddc62905e2022c04483330586360c6d7876b0e2e1eec76a850502de061c456431f85e2022c197861312ba14fc19982c31b5e1dac18f87eb8e2e1fac302499d9e4a1cea4ccc44d088a022c0448f2f107e1b4442b865b1e821ada48cc2e105be1ad43068588905320a4269891892df15142c54919888a10f423f48a9880235a2414c2830952005c0078315010e193418788db0572022400f80f309ce20a441885370162) (ReplayFast.packedGroup 6 0x22c3488331109e21cc0ab838101863d4c49548c992020b0a427c08b025237e20b6c10302b61b840b6887f109e134426f808b0e7626ea427c87f119207c4464865b088a008c00b895d116a237c20784c9031e213a46fc58b12de182446f818b111d237e227843d0116056434688cf8706170a464c86b0a321474440c017088a10440458089136228644ef88b5080237d40b08d9c90d7196c227844510d51db61c1815882db1b3c370815b10fe28c2081c15b020621fc3b6410382da056c185837b119e18cc32888811442222c0818f589103056c18588cf0c6619440b6837b1102040c7ac88c882070dd41bd844f088a022400f800f0cb60ea435b8d5311a2178c0f8896f0966040c46bc0ed134123460f682a904f9220644086df111d233e0b6815b06f2003c1ba802103ba0c2c46782b50439233e227844505ca07b40f885e31aa63d644938a21119328c436689f4918b0b941ed489b8c3a226a461c4b30a5120fe7ad883e917f0c44040812491530e9c1ed489f8616274a44dc2f5128d05b60ad816d10ff0c4c493486b8d6e1ffc42bc3b30bc51db63b689f11e2228823b6cf3d10ae1b7c4bf416d82b621ac0b689f50d9a1db4518416d82b63d6442b86df02da25fa435c15b13e228843718f5902da262242bc6e10dc627c241dc2e505be088a3e9c11f01e51db6510816d1e790a0e189865082db0c2c1d482b507a9056e141815b1e5a1f4a0adc2830fa61b2436f876d02da056c18688d714520ea41eb833106f20dd47b488fc904f186c76a86471ee21eea3e9c76d02da056c14188d10fa63d7418683a907ae0cc41bc837513b223d23e9c28302da278a3dac20b0eef0b7477387508eeb040476a476d850605b44fc431f91021b54449416d82b60a0c045816d063e055a3b0c1e51ea11c461d7894a863f022c044853702fe132426f84d50186037c08f831f0c361874499431f863e1c4438988be8e230c7c22280170046103c0448713113e24cc49789370202120432387f50fee1c5c38887bb0f6a3b5425684970a22105c20083ed129e250449e85451d9224340f28f51050e02c238ac08b02b11c4e04586470fee1c443b682c3066205622fec7150ee90c7e17f82f5117d05b6141815b09aa05b443d861b099221fc42f82ff0c8e1fd438b87bb0e263d2a13bc06d024905b618f815b099213541418089003e003c0b685fd1a6a0464090811f01ea18dc3b085370fa602c448882ff04ee04043bb861b0c8e1fd438b87bb1daa14444ca86e114511ffe32d86b28fa725ec37089da8ec30a0c29b87608eef273c36589768ec3022c044817f1ee917f618f8d3502b60c340b684d5001e10f401184df07ee13242228017081e1134045801f023e03d41ba883507ae0ea41d385310bfa232446788c311c6226c09485111bde37cc20b8d4c8bfb007c007815b09aa03d4186863706ea0b5c1eb83a5074e0ea417283d9106a008c26f84c9088a005c207828305fe111422786930d22095430689090bca1b1c2c789c3123a22cc4ed8a150c36174408085110fa505b618f815b09aa0a0c00f800f1a6a03d44e5828302b6237c17f84c90c3605b42fe86d70ec225ea2fec9910d961ddc4ae818b116d05b6141815b1a6a237c264816d0bfa1dde30d82ff13ce1d862408647092a1fdc13ac80b0f6905b6141861b02b6046409088df05fe25741d4894b05d60f5c1ed81e106620dc4143853713fa3c6435c8f67072e194c2e486470fea1c5c3b087770f0609d416e8321044e05b444e431f863e052c42f431f82b6132426a828305fe0c7c0a5887b10fe186c32387f50e2e1eec389c71310b6040476a85050a22225c32d8f1910e61b844454713811602240bf81050a3a05f444b83a70d9621ca18fc28302963d2a0adc283063e056c3898a350da628a239fcf37022d1c4e141815b0bfb1b1c35f8a2482b70c7c141815b10ae1b1c425415b85060c7c2fe895b0ffe1cfc4d6815b1ec2383a0adc5fd0e7e26b4389815b12b61344477806f125e3d8443b473f8e2617f418f815b0506007c007895b01de1344477806f11891c4e14183010bfa056c00f800f0e26256c39f80c301da03bc08b8375060612f41eb83a712711cfe2fe828306021c4c4ad808b011226b439f811701f203f469a818310b51cfe2fe828312b60c7c39f883b074e0f5c1988379104e052c7b1886a8e7f1cfc3ffc8970d8e222a39fc0c70312227a389c28306021cfc38987ff115226de30d8646915317f4454895b003e003c077887b135a3d8449949ad86ea0c0c31b82d89153056c00b800f09a222a24adc08b1e8923be18f828311c61b1c46b48c5936e1b1c4d645fd863e056c14188ef01861cec2fe86e10d9628a22fec995106217f4462473b8116007c00780ef01e60e040ac45fd8602022c04484d1097a25cc4bd806f01fe045c39d873f0e2e1c4c3dd87ff0c8e17f425585050a2205fc45048ef81160224477883112b62284516c53702fd23be04581570d96215c0ca8896904f209c00f800f06f60dd4516431f8506056c18f853711dd256e045815712b53d8e4e388629c1f24cc7b1886a91df196c78c86b7071e0ebc1da83b31eea244447788310dc2212a488c8c50dc2235a477c0fd0602383c319868d0b7a23bc3708965123a089c47e48ef92a6244411388ee9c1f3ddc37089111c1e260a7bbc91d140a))) (q (q (ReplayFast.packedGroup 6 0x4da09ec08b027904fe045813e88270f94209440d87ca10326f1c0891d95029e04480a68273022c09c448d87ce12321fbc3e307ed103e1f2840e8a9b0fa42a643f587c60fd21fec3e307f90fee1f183fa87f30f8c1fc415b8d7a056a439c147016621cc0494da38f3e1c6a6c6c46f08a1230e23688c28fc71f243f14d85808a07626a6c039049e1554386405d80ba017c17549418b26175a3dac94100e60bf43da4d359e4e082a3c7c48f1a691c7e3c7871e9a6b12a408884e683bf01544a041d783be004c0eb4af18c661a5251ac303061a03b20b8c17105d528c63a381a08e8b1c3c3a2478185ba1e6c3c049738e0625cc3824743900a1d0a516c02501e528a640c8a258ff2190a510c3e308a60fda50cc1451bd1285638d8723900a1c8a4fec3c300f127e629b847e93eb0f8c02483f893e30f0c735494b8116252a4f3c6650d6d278e42385e493bf301c5fd86c91815276e349825f18e12766354827b0bc90cae1d6832a93a719c46d149c3801a270a3f6c7ed0c09273e08283b102f9272e00d81d89387006c0ea49bb8d5a184a03cc47d199901de03c800100ed1cde3f987368f7f1fec3df49b188a226562d285a30c2526461de81a0931b003400d825f03b1262618183d292ff097c578497b822203ba4bbc6090c1a1a524b9c62b0d292596330832892b70fa43094897861a0f4a1eac30b07a91f8621688968f171f843c5472b8f1e1caa3a5c7e10e95254e3b282a08eb31d644018762929f0f0c150494b817613f409c4947805a023a48cc64f1231250e10c8086928300b403a493981de0dcc0794937828a2474059887292671a043438612925f248c047492b894603ba491cedd0b651da63e487688f7700e43dd491d806a052c04647db83ce3afa297c7c90fb514ae29784410a552436221844b0a51211e1d7884691fb010c21483fa91eb0c4c11148ef8caa1b042e7869c91d7037c471c30705b122ee04588ac916f3dbc79748b3834e3b6a3d8c7b1086522b61d6832691430ea41ea489d8e4a01d438ec7f30e390c7e18f888e90a7214c437834310c5214e1a2835511d509f613e81f90bbd20fe41f8853116a1be447a4853916a2274429883f089e111429d89111166274c2f2489d90a6022441f889d0502248c45a853b07b22434449837706c22414113896a90a72274045808902fe22da409cf71102520fe41f88b482071af4081483f91fa20fa3b7c08b01121dba41fc83f11de20fc72a8853089a111429688e3115a228436888ba907f14f441f882490a7227448e8853125620943758f6c90a7214c495c95d1169214e48e8825113a24ac47a8f6b10a524ae72a889d0206264248ec83f12ba227448e86eb0a7622de47188b6923b20fc4ae88ef913a23d447788b691eb040c72a40e181c2055a41fc43d088a20fc23f485b82ae216a41fc089010602c2418c08b01120e9c086817c904b209441f897e904b23d4412883091eb066c7ab4183889a022c22280890a5a060c293489d913a22d20c1c4b5030522d621e8445011211fc21580b0913b23bc44e48b386160c340078017011202c423e8086913b227472a88fd11ea228445986c10da622ec45a83a9061e0f6a488c089074a3d9244ec8fd11ea2274450853b11c5227647e808b0a76238c486885b02b222cc337844f087a0ddc44e85c50b5a3942486c08b121305146f0412982520c8247ec08b011228b247ac53d1caa1b6c36288f512ba28a247ac53d1caa1b6c47788b2902b205440948ef8a6e238e045808911c6378c0b08d8c91c7022c044816302d6361246bc4f702de04aa468c2e707b5225e059812a91031e64047479f900a1e7a439c12b10d71d0439047bb811a0fbc3ccc72b0f1e1e923c1c37501d91dbe1d8827d05d205f239ec7990f36204239dc7fb0edd1c5e06582c28e2720543c144c58202209a1ffc08b06d23c8a0b6c1f10b15040e081815b02da0ffc4c484c509a61354510884b0d9628a4769818f1165131604584c502ae13140b6815b02060ffc4c480c31386022c0ac873b070213844a18a2105de18a438944c582da056c08183ff1312007c007888b134203bc2708a210d9628a4769818b11650ffe1ff84c5056a0f62262c95b1116007c007837501ea26821ffc95b1116007c00784d510e61354425863512b6222c227843d0116007c0078f230d2625941ff80ed1286031c39e416d8206056c2278445087a0224011801f002e003c0b6895b0f76134c31a84d509a212f4207886b098a1a4c1ff80ed0e2d21fe1d288d087ff0c2c1ff82d70392170a38bc95b0e2d13164ad84c5003e003c439c37511ad21ae32d83a90d221a344688d5306f2170c2f1884f83e225ba3ddc15b02da0c2c3dd83a9056a0f6a3ddc15b02da0c2c081895b089e111421e808b0046007c00b800f10fe1eec31b8375135a0ffc79182d701de072426f84c90b86103c1ec83d70d1e0aa410983a70c1a162c48486c711011eee00f800f12b603d438bc9a1098b223c363889687ff18cc1858375039e0b5a0b6c16d0206056c21e8023003e003c43f898d0d8e265432d8ed31142213c30486150c6a18dc319897712560ff44c182f50c8e1fd438b87bb10e61adc43582e50b160ffc46f897b098a13244b9883101e60fb40658dc491bf040424084ac90e7141428c877512f5213e76988a10e22254c32d887f131a) (ReplayFast.packedGroup 6 0x2c840658b3aa093186c32250478c6a1a32613c2430482399a126c2430499308e6138c3f18460ccc6194c27a08e309c19f8c1ca08f0ce41a58c1aa08b142c2554e0b81ca382a7c8c039011d05be3a0872d08c205ba709c0391f21382e31e82da849b384c718824d1c15384e12482451c25404e32a90130cee29ee3e4881694ef29ec53c85a914ed410e22584390b7d3f5e30e8fd6a083188c1a982c30cfa40fe2fe8810a07b1fe43f2503b8e26201a81cc03911020fba81bc04f00e940d60348410a0670114076470d87be1c32205c4bb081613ba818c46908fd3be60278ef90e4140be12585ed0b6540b60af85288983130420749239246024a815c05b0805047608e82c9859203b2814c0550805409e01c808ca04b108c04384cf081d408e0f3820e8b8f186432145c18b8210ec2e3502183f2162280fc06f1ea13c6628c8f18a03b07b410e501b89fa04ea32fc02b03e60baa32ec65d0cbe11421cfc39f0d394066006801b03b9405e32c8320a02b0dcc1eb50138caa1a72808c62105f20d2c38b4de988a637a2807c63711d540362ce85c4a017196c35b4f0588aa11fa38dc7250e461e84782871b07e1402601b9007849e023a802c3b50d75400e2468f80a00312347c14d35822612aa38dc0550e361ea40398075080a0bf469a4fff8b3a16fa7fec7570ee13f4e7e988d68f8b082c3e285569ff7112c2e147c58f8a1d4a7c7c02f1f1d3c462398f108e333be438c4f818b8e170c32e8f809ebb08f40d38f5c816f02dc38548b3847a22ca7fcc0551ee300b47b84ff788ea14a23b1c72d0ec5250e08e89429feb11840b5809c93630f944d84ff38e5a3f9a7f8c019010d3fbe27e8184929705d44a54fe38c763f8a7f6c00700e9368e20b80331b453ee61328fb88f471e8c0de4ef5805603640ee4da39dea15546d14feb8a8a184a7f4c4fb09f2156a7f3c05b08ba02627f2c4b7081d25ee01983ef00e6123c4bd4fb78fd63eda7f1c1d105ad26c623789b09fc309ac04e4fdf8b2e08e41154fdd84ce3f6e2cb822a9f2b04f47ca81389fb301841f2842308113bf62318efc9faf0bd43224fd584e237ba059c0b302550ebe33383af0d693f4e1d6813c9fa31f2433a4fcf80d616242064fcd8a0213fc2adc55b0ac2184a7e5c161103d106e20d83f69ddb07d42a581ae8247164c776411b8246046c1754fc98e4624727e3c6330ad53f161f689849f8709e413d82ea9f8305e40bd82ea9f7f0a3c5e24fbd88a204f433483289f771c6c39188729f73057c0534fb7900e19d27dac1c7005504ae0b184f702553dc60a58f711f1d3ece031806505d50ff602484390a0213fc6a683fc82e305cc0b846058f7218127d8cf8308a134d60f38d350fb512ae24084ab092a09d43de4faf8036076a7d6c5730ea208427d5c9951dc53ea6090811905d53e9e76f809c9b1b0f946c64fa59f3a3e8e0cf8fa18e961cca795c03f1e553e7e03582ea9f3b11847ce47e182c21f8404c4f9d82d60262257c4af09193e6e02d845d02c205147ccc0991dc202327cbc59d1dc7022c7714f95875a25927c9c04f00e53e463cc808c9f1f04540394d8d8b3a36327c6c245011d3e2e7c28dee9f130c2c10e4f8781da18f407747998f320fc27c2c72f0e46023a7c1c5a11f03167c3094f7f880a09942ba85e29efb08f4765c59b034e3b2a7bdc3e308ae1142495c0471255361622b8d849ef302f42464d858aca27d207bcd8505b103c607b801101e13dde27f86129eeb0eac4b24f71942a02327b7c59d04aa170a7b6c2451dea28544a34f6b8e4a1c740394f3d8e421cb479e4f699dc237ba7b3c72301251fb639487210e1e1cb43f64f65800e026a772c037034e024c7728ef29ec73cf47b0c72f0e4602427aec7091eb13d6e33286ba9eb31c840494f57809215941fe4f4b8cb61aea7a2c3af0cce1aea79ec2671bdd3cde402842f04553cbe231827110091de63eb87789e5b16842cf849d0942184a793c7a50e560232789c6350d213c463538526865719ac1954ef98e5a0262773c639094d3b8e2398ef89dab12cc2064da39b460fc23eac41707dd1f3e3e787d49d9709c411543e189520f82760c47100ce09940534e0f835200aa6a6c55f0ace184a4ecc62d0a8a15aa46bc0bb027121ce016808c8fd313dc3f4481f809e0262405c24b128d2026237840e900b013c04d480388e2019c05347fb8a5a1fce33383af06511fc61358dee82df05bc46b80050131175e2c9826b0bad1fbe02787210e5a026a3f6c09b000e08aa3dac02d0f691c3601c870c8fd300d443947df87be35323e5c47713b110262368f1287df0f7c1f743f387be0fca1f8c3df07e10f861f08408880f0f84203440587c21012201c3e108051e6e1c88ec08f131e6c3c4477d8ff61df239ac7fb0e691ede3fd87b68867201421947c18f961f023dcc7cb0f711f463f487d08f9f202c3f640b7901602da3e4c80b10111f1640587ce8f0b202c3c247af8f92207a3c6c7c90f19002e3f9800a8f571fcc3d5477b90061dea384c8030e111eb640187de8eff200c3e246058fe218123bec7ef0c0910ce3d784328ef71eb421942dd8efe0b723bcc77d05b91cd63bd82dc8e171de416e40b78e6a02da005c70b00151c26384800a9be7022c044817e9bdf11747714de980860fe247ec3e311f923be1cf88ee8277022c09d41378116)) (q (ReplayFast.packedGroup 6 0x1c54442414780a2002c06289830de2282430b871112c2195c35e8676818b040c4f581470189056e0368220828f040c4f58051011602240c9882d115d04b60cd81931086273c457405180a219bc0058703020714f400540518206014448d4103874a0ab42278445011209f4140405194221954337800b0d7a113c21e8a050b7e23bc40b87c900a2040c41f828d11f242a412f893d066210c2081c00b055e0f3c47c8835219d014600588d3052220fc1e7883512c2089c02840598102088a005c44f001e005c222801f0112002c0ad8103141a016450886c50d7e1b0c4c18a0913d621fc185882909c2137426984c7123624f43288843134a270407989d7081e1824065816d140217a42e88dca80b3002c0ad805906160ea41ed800b02b60ad402cc00b020628344c186db1409002e02c8331001639541ec83bd13050166045808900b204b40a28d86825b01640058e5504ce246c488876f130602d60c588ae80b304b40058e55028e23e4227843d110a0df41c19095127a28344c182ef0c4606fc133891b00b20b040d885bf04b901661b5896107221dac3898059016906fe442800b087a022c007801f011202c421583f91b3200e481387250f420fcc24787d302ad069e7eb893c825b002c72a808b011236546f58267123601660b090cc8017051c47c808b0016094c02c8deb028a056444240c58336210a02cc14711f2002c129808b07fe01644b0812d213a0c9c19688bb141a260c16f8607115e0d3c16c888501be3dca02cc14711f2002c12a808b0636381c2cb82b313060ce419b85b51dba0242005c287028e23e4005833104c201644c190b9127a428c50480c5054e246a062c331028e23e484f88d305fe169c227843d0116022450285bf025a19244b087fd06361f9c8528d8680b3051c028c2b311f1002e0a388f900160acc4c1400b80160e441ca90c08017051c47c800b127a0144442837d1c2a00dc0d38ed880a30514005814711f2022c6f58ddf04ae00dc0d38e07037e1d3c394900680170ee4143814711f22084045808905de0f143ca87910e761c4c0288deb1bbe361c12b8037034e01647038597016a22140058a0d0b6a04b43ec89610e120c8406285fb0585002e15c866f0c460e241618317018a002a05ac36b0706258485b8a0c80a3051414382ef078a1e4c3e487970fce1e4440a87950eaa051c47c882101120ac415388d3123628140f282091bba362c39a80b51eba01441084209805a00dc1044ddd84e2024c390816f0d42284438889611e1217d21ffc021001e24f40ed90b9055e260a1b3c7130ed5051e118844f087a170c118808b0042003c11e8e2d03ba07641ff8e07046e090472a8e6d059a37740a3888505560d9c48d90cf844e25821ffc021001e08c40ee81d9047239548678a0d07fe258411382ab1235433e2d68a049c5b090c71650cd8ede22ba85cc333217142a615990a8a197185c32250c983ca082a863c623058543161c190c3811605644428337143143064b08711142142fe30e82c0a17b0c0c85dc63705ad42e61a58961025a28320aac0df02a9273e0458089139d42de32b8320a16b195434f43ab87560cba784c5970486023c394852f0b6a3be632b84318c4619da114cef910e504b6045836d1e4500267848741045a08a42188009025942ce322867721631f243fb4fa788c63e9c7654ed9811e3b640df4831811602240bf844d088a20c437c86ed0a4d42be1748284a15b196434f4fbb805a013c7dd8074a1570c1431d81cf05b542a61b8825e9ecf1964286869e9e6f00b47b3405980ae016439a4df38e421cb4394870f1e6d20966f98824a14f0c2416c50a584e217d2851c3090c620b5a7bfc45d1efd1e2e3c58726a14309542e2509f889e10f418281c904c20b5c31d86370b7d03ae31e80eb1e8142761ae8834a1371a242e250998e3a01c284bc08b02a93d8e11b8f6291430c3c37888a0a12b0ddc1ec5093853e0bdc1504f8d834e3bca029c0371f1901460288052a12312dc2c282ea8ec71d8c14f508f8622086a76ac2e90435250e18382d48ebb01044a1446d88da3b52117c4490055002e005875d045d059602b816501311c6638c80729cb7090472d49cb801a272a846c01b0ada1042845c465084242260308410a10f15142c35085859a0752841c15312954206133809aa0ff158c2ae86129ff710e47fd478187321e0283ec1e70a8215ea83dc3790d2505a60b4881ea0f311dc033857f082140b622e902c93eb114c4fa5077846e023a7bfc05b0e5a1e9c7bf809aa0eb053c049507380720fba838c45308320fd23e7c5410b2a1f3c75f502d8f4e1cb402d902b013212a4816440580aa1012837c24b011d106e229841aa0db1844304906d08a6129a836c6110c1215141fc84a6a0d702fc246506988aa14ec23f486b90d60232833c06708130f94204449b8c42126a7cfc0691f3d419645f82e90445418e2328467097541860278f7087ab0ad41ea4b3b883e2cea82fc055082e01ca029c0530ae54176012801301e528b60228a2d03b932ae7a7820a967712cc2724a9389021252545c3a720ad032659d8a8b0192031c6554a8b94862a2c0668a92a0b70514813505980ce11c42075057861a0f5a82ac3ed1d093ebe0068faea0a72404162505185660f62827c7f50c89413602280f3209700940ed4b3b9486) (ReplayFast.packedGroup 6 0x1c342a78de90e5214bc85f8da91b2617ac6d5424780aa091c6f580ff00e5120e0a78670848f1e9c1ef845b048e37ac86684831526166430250d18fbe3882867c41f08fd1c5601c8715059a20b42a7802507e240cc3d281110e3e3e4a6f4c2531bd11f0e08a87c29e2314e478847c380ee1f0c06750cd8f4e12ac6f550cb9e8e0232338c671077e0d6a862c4171d1d430e20f84108bd719c42f54cab85fe32aa860cd81082e3a82715c5551c5542fe390872d1e5d42f66ae84171cbd42e6307868c8e33013c38c50af804a004c07a471b80721c6a2f5c5eb202d1c6e22e871aa15b251c50a8f928e2b094c38a4f5988c6013c39087250e5a1c7404c809b1eb201ca354c46f0e0e1c0c32786a921233e7c2079091082142a67cf8408a14b118c7edc2710fdb1fb40474f65811e1ca4390870f0e5a3d947ed4f5981fa0e74139c2730f69002618d814900123d6284fc121094a13ba84ec14502c63c8a772c2cd1dc91b9e2a786e68edf00643b748f583da23d23e1c1ff0572075a05cc0b90f85425e20b81de90d70154039412b828a21ac095494f8be2253a2ccc59909ea1dea385c7c90e1504ae0a2812aa10b18cc2b84f0d9e1a41ba80ac30305d53fb63768d528ebf17b480a473982e2019439c42478b26116c3bd403d80661d7c2aa8247040a1e9401e871f1fd941d63e087748d730ea435c506980e601d4826c11103fe4132257c49f095d40ae334832c8f8702ec0c044af817a12ba3c0c7810f8540a60d5854c8dcf123c826469b87861a6c37350258902181454950178b2616ca80ac269046a0a82807c5db08251f367618ebf13521f32803c37d03b53ed630885689f4f0d2c2da4fa58eb63f6a7bac2e50301086610c821505d53dce0a9813c9ecf0a541458bd29cdb04141754109821239b2380c5250e013b06150815f1d813d7613d88029dd708e47754f5784f605ec6f14f23878614d40d0473982e2028c39c414d829a068a3c2c7850e153c2634d8cec9dcb02ec0a99032967713f459d4ed9874e0f4a736c3ad02660602730c3c305451eb63d687d89c5b053c0d04e15877e0682707c1d31f69382e0ae8b3b02b128666f18019027d252e21c844b0b8912d60a0814f02962864730894b1b7905e628e852509d1043e0318179096a02e408c810e9c0f10246bc48d3886a234a6f5c45b205137a61668a2d03ae04440ff8076819f04547c78005019d377e049878b06ad377629e847e9b9714dc2964d958176054c02282cd01e936462808f769b1712c43094d87802a00a40ea42c7858e075a59dc0bb027d289631d82d69423181c306856e941b043417547e18d12402a38ac2cd03ad00f601e87148287050c3f041bf8c5206fa096c61f025928261388fa6940b01848124a01846e3b922ebc5ed0bad1c4622e87108b6b0bd42da40518c3e01424f5c6d32195275e29b8b3a939f00b483a411d807e04724e0c30320292696189901c8afb07a42be498385ea42fa4bdc39b21592586233906891b70bd446d495b8736405a257c4f9095d24f623a817b0766029a075c37301d5246e1ba90bc92230c1c70548f98c5a0a0a469c4430b8903de07b81d6917704140c248af86060f6a164c1210591221631d856890af215c2ef487f807e0f9404580bb211a00aa421c5451d8d1a5e34b8727123920c62118f2a905b0114842482187be1eea294c4271bd10f862ba83e10a511f4e232840e8f471fe43c3479b81ae00aa3cbc04f1f391e563f588070ced1e461f3895a8167050c059476f809a25ea0dec00703791d3e25e840c8e6b147435b432b88ae3d5a09ac13506551c563d183f08e23105c8154681883e12cc273463d88c202622f4c2450125179e0b58fa48bc30db47ba45dd8bce110c2f045b5a17e24047eb4431817604da1ffc3e500d6383a1b7c5d90bba11421a7c6570ced0cde30f86570b5219d213ec627058509860a78a188443142c3ba41bf819a2a4a0d3c63d01ca238a0c3c0df212d060e0f485cd1d7d04b61a685af0ce9040e30c80b585fe1912028c35103760b02005c08b00161af40288a0d016a0cc47918961020623e419a833b0682260c49e88850dee04b4075900f141220644e088430ff20c048244103816a0cc40288a0d00161af408189830dee282409688190ff2051c469909f034d051e17f8648825b022c0288a0d016a0cc4791814712c1040e0458051141a02d41988f2312c20cdc8628884816b0144506800b0d7a04b44c18183016a284438886e912c2282408182fb0f2a1fe432440b58016014450681830d0204b44c1808b030e25841b7832f110a0eb405a4187825a260c1ca800b03061af40458089020619643c88713102a405c856869d0a0a17240df891b02c622bc1d890af030d06fe32c800b0d7a04b44c183950306040c3c888150d3a173c5024183825a260c0458051141a3c8c8618960825b0144506800b01121be437689eb142204b44b0839b037e051c4188183102e22bc3c2850d202e05846c841bf8016014450686f9079e22d2096c08b06c63c8a081c10313d606fc0288a0d033204b4442891b07060a2c47c41bf80a2283400586bd0f36040c49e89eb07020664442414780a2283400586bd0df21bb441889eb142222bc062c39b1ecd014600586bd00a203144c186f11412185c0df81470413289440641bf80a21c444b08331068a)))) (q (q (q (ReplayFast.packedGroup 6 0xa445bb48c98c3a23247eb4b938d961b3c6004b919722314c5c9851118c52e4662d8b910a122e6262dc50b0a1a316a653c335069a0d1c6534f1d9fde3c747e48ceca15b0b84174804702491076021841d00c2021a852cd5d213f081471050998aaa38826dfc039006a39640238dbe9c6309047184fef8d323fba77cc33f1df141d6326909e8baf118c2eb4f8d84663e327e9c0bb1fa527ae17f89ea8f9f154c3e74fbd81163ef277ac0451de941a6331845086d30da467e4edb8a7a40c2003c205005a014c76d8725000e42627a3cf47204d38c612182371c6101d6018820500e915ae308856aa0cf177c42b89e6a0c312f482c50378856403a817c593205d403e29e8f048f1f105c7bf4047808e1e3a7f0c4631fc13f6e1218fda9c733a1471c85f11d11401e80381d8a0070ecc35a4ff98c663cd42b84ff7848a092c7114ff39f923c74699cfc91a653fbe7f98f1d1f923fba7f9c6c70d9e1b046774d338db634ca7e4c6e10d963f227f7c6c70d7e33aa7e4c6d71a613e4e3678f1c9e4f1b1c3678c3c8f5730ec63886c518e51e7e01c8f2707e51d8e3b1809a8f1f10942518a208e631c843968f9c8e231cc43d5871d0e5e1e7c20b871120e61e3c7c94fbb82d618f47d3cfc90e5d0c96280832493f3119c4fc4f658496099c7b24fa588ce14dc7824f8f9c16406a7b9c15f08ce13f459d87f31b953d66006806b1e1e0fe2779c1750a5938a628f900e9c4f00b4049454b83ea152c2c54e1d82c23f9a708c6d71f4d083e1608ffd041d381e17085889bf711542e24d259bf6381c66e86cf1a49381e36686e519e137ee37086df0d8e33826f9c045059a07722a6c59f0a99130626b84c09bd33e94397451b8a36145c2284dd7883e419a085c48b0216030231ec04f0c79369e0338471082136760018ef28eb308dc07d429f8eb20a7a6c4c73b1031360e1de88f09487290c0c881891679290e54a818d1485355612080fa9aa33fcc3904b2996860cfc594432581760c947b94d3984620ada57ec5490b111fa62e68afc8fbf0894843856d03b11f4e0a28dec8f8f090c04747c582ea029a3e1c4fd02ea3fda384c7f90b8d058e0b180b309ee1c223ddc1630fd11ed620b8ff88f4b13f40ba81388edf02ec7b9474385fe082a38fcb6b15ca06e4591471991d206e447d47098e861f1c2894681847a090470841499b7a05246d645438296373a242c105030109ce12187de84df06e444d4255809e3e3a0bbc41f09fa05a420481771f3d085e7f7813c84270df407941e388c61c62046c21704260baa03bc077011a078a100c361027d078e6e79061019f02bc6b840b780c210843e94077815e02346c180b7007234e40a58115123a384c392854f0e3a1cdc03b80cf0372362412a87c2816f02340048da7001202dc0578d7c816f00248308dd6811b02bc6d080b7011a35c422a8039215a251c02787210e4a40e439687a70e3a078c1008e8f04db119486742018a6e3e7475141e3807240dc17e804f08ba1c442028fe71bde03fc0f3839d05ba3e7483a41b384ae17043458f80816f02bc05b40fb8b3609ca05bc08d001200e41ef8287016e06c46d38d7d215a251c02787210e4a40e438e87a1206e0fc417e862503c61c246f980fb04da06ca0f1c1e30a861f120d9c26f0f6902de04680c3001200e41ef8da71c4e35f48568947009e0444390872520721cb438e87a1091e40dc1f882fd040206cc384848501f63e7405b8eb108ba14dc3408e9c8e2b05bc6a841698a6e230a05bcfcb02d202da1b4ccf90db6331a046c241011a398a123c4610e310236057823100720f7c1438d5508aa36841b487bb1c260234247854f0e421c9477f871d0e2a37a412347158ede00e47dd81b71eb238a21b4c231007205040a28831008a0da43d2871f0e2a35c21b4c3691bf135560048ea89a9f05146fd49d39ff6400a418c23d1c410da605d83f107de153c2478ffb0b8204f41b480f48fbf08f470e471580721c540ff90368edf08f46aa471b847a389a338cbf717fa1b3c5ef4009815e0022302c061106117ae1d485e48907054c46b427380724292004c0091ae1091e12982cd1b2a40646a78f9b02de35a420f8e06845b052c6a14097829e356a004c0ad0072090c04787250e3a1c8439687df050e00241168247009e42b47b881131b92025c38d42479b063fe46ce422d8072023c390872d2072123c6d0804f215a3e747b881111baa14dc3404097809e118c0b482730135002686880390486023c392871d0e421cb4394870f2072123c386854f050e030c6f486050906091c3b784691b42013c38d8f9d20d2397c74b82d30b2e12bc35389950bca099404b822d0012057c18b8b3b1be9091e01c808f0e4a1c74390872d0e1a15442a990391e5e1e9c01c82471b39120e01c808f0e4a1c7481c848f0e1a153c6f487290f1a0a1c2f58671009e1c6c8348e5f1d420ae424146719b2636ac6ce814f00aa19c415c90688edf3a7c38d8da88c0b00e4121808f0e4a1c7481c848f21a21c342a787210e5a1ca43c6841f0ede14f40228039011e1c943d0871d0e421cb481c848f0e1a153c6d0804f1f3a41a43028ea28edf107c6f4876f009e3e7483482b91052275c75a84831cc91dbe2d386931b2636ac4e983bf188a0acc66846058966102427380df0edd17ae2e48039011e1c9438e9039091e) (ReplayFast.packedGroup 6 0xf6438886fb099e14ac5628e011c9a092418d83568e2302341ec81b1034e0424429815102aa1dd41e88b470e212cb65998b7906862c02388cb550e222de45748b2d16051c4635e871116ba314e5698c2785222bfa5aec34305122b5a5aacb0916360d0c5764b478c3618845bc4b2d851234da56dc2ff20912af65bd8b1916e62b9c14890da8e87190c3fa87fd102a1d5c4bd8b1d15d6314c0f287428b8f2af459b8b330a1a1a7c40c87f90b8e051c59781cf15ad25ae36a86c316f525965b38acf0a1a2df20a8c15112c9204e321881312f52596084843d074e0c1c21882d90c6226b487a808d07b221ee29e86fc90a70234429853d07b1214e0a0843d074e0424596808d07b243d44d6830705b218c437e4445886a10e4296443d860e02341e943d1811a0c1c1d283d287970e9c0c041f7874a07dc80a43418d7e2da2046c08d0d022594222834102120acc1e58aee86570ffc36986bf16ed071636a8b7483531b4c1e8408d887a035c4b2810915b60ab40d38287068225940d8896b011a10f419582b5168e133426f864110f61e6c0e281a916aa43d4120885286570ad419582b313950cae15681a7050e0d044b281b112d60c1c7f18b5502120234222854f082a309c709832b1be12d1e430887d168e186c8798cab03ce22225aacad315ea2d545764b4790d221845aa887c92d710f44b28341011a04240d3830709c62d4c4b58b470c4a2db47f18b01202a2ccc1d2822716312d1e4b28341011a138c26f8b65099a2d744b590f516f614240d38b5301862d1c1d38acd020212aa5a3d01512d70d040848965011a138c5998891111e069c5a984cd16ba137c5b280d701860b940d490570f361af4032896b159a0404110850b0f8220744bd8b7b0dda2de431084aa90f721ec447885f16aa219a4b2c08d01060c1c4b24445821210f406b80df168d10f6183808d010604921a0c54304c2050408480d7168d061e0d481d8811b02340458261055a0acc15a808d030e10f422282870212069c183887b10be219c1a090bb036211fc5aa84e1111d0d064458863089e10f41a085c521da224a69bc1e519552d560f2874305fe186c7a747e988c6164c7ed41498292398a3bacaf516560d0c5aa42d78a221dd2046c08d0c76069c16b894301c60fec06f80d70c6e042415a82b31c42438c3f44b4788622b6e056896a8fd317043f488eb16d62bec09a90ed16dd23ae4758b0315ea2bfc2d4905491d706dc5728add0b5641523f4cadb168e06dc57942d7811a0b4c18380af0249023604682d68e231fa41a18b3316121c4456b47e995a62bb4580871183ca3d321ffcb7516f21b1c5be43d196f21b7c5b342d7860e194482b83a902120b644758a8b08623ec475682d7079737e418d8e6285af2cc459986c7166d023618382d707960234056830705b2047c08483cb060e0b6406b88eb042e25ac87b83d111d60acc15683ff0df61bc4267852b158a214c7008da50636058455e43ff860e0b5c16c80e301ae0ffc35e88eb050e011c29e8df10fd209046c98d5d1cbe01dc69b8dbf0e211fa65808aff10ca2b4c57690d302661fa26f8ce591be2090457750f7860e0b6406b88eb0212438e0568fb1042e0982800c5c5129640024b5c3a721c5214e2958ac51cc90d06429890512d60d0444950f587524052879c3a503f24052871c21702f93ec61d38b2d886209824b2c0df0249235e47e812482a3037c0ae414982a2052241ac6bf17f91e2e5968b330d922cda10bc217026d04d65b78b2f06862bea099c1f50265042618383a302121e2c16b413383f61e6a084c3a3106a0c1c82b8fb111ae04d44b287f305d604cc00e90e302113d363a186171e99438e29c86fd099e0c9e2338526826743cc41a830707460ca417583d31f62235c19381330c0e0b6407183ff011a19a430687f321c61e6c0fe843f0bca161a7a6cf4d0c8543ce18383a306520bac30382d907a60234334860d12ca438c41a82a503ee03dc3cd83e3086e43c62e28568a1db16b47334fb18f1623aa46bd0ed07463ec446b83269f6311042238fb096b30e8c1944ac5958a43bc5ac851116d143be286850b16bd2b165638ac50a122b42876c30707460b643c5c60706510d5e1ab878b012143ae2e687cca1d3133420884ba82130e8c871818502120f4c03280a90056011409250e383520baa3cdc0e30f3507be0f790e29dab0c4445f80811da9439e32c881504d20e7a7d8c4391f61091e0b582469f0b00e47c28f9c8f3300cc3cc8946a1cb05ac7f050cf8392433a871c1eb00553c0e30c8644867b0cf4063827c9c3b198c3594d49811211dc7814d37882e34dc70e8d489fa318747eb8fd10fed43867108e47040a35c22aac5551ced37c618d8df0a1bf184430685029773181c3068570973f2ed45cf85cf1771437628e8180a07b40f432245f78b9617da86dc5cf0bef1a742fb8fe98fce206a6b6c4011ad93ec61938329017614047de421b85ca0b7c10d4b3b87c63fa47d847fb89fa2cec24187faa1b317942ef81f90b15416e0a2816f0e42416a461c4fd1185435e233847ea1ab09ec6f150d3828e40f681e85f68e7b1b6c19c83c50e7a0cda868c1b91c21433e18290ba8cf319e42fd867ca19b0c1417550bf874e06127a5c3b31e95349e3678d26994b0d441a18ca49f9311ac23f4c5b8882110c3364c53963a)) (q (ReplayFast.packedGroup 6 0x2bd457c8b0315ee2bbc58281878caa3b5c28483fa826b061c5708aeb15ae2ba456f839b0cae16b433c85090269061e14b8e468213255c08481a682ab0ea437883da82a301fc85583071e7e074c092815500b2138c27084cf01560d041b9811102a211a423f843b0bca43cc2ef415588ca28120a8c3b90a86409c39087270e5a1d2c0d1819d02be43bc2958d9f1c8a3a9c3f88e8c8213074c1f183f707fa383c414843b017e1bc43368d4c81a71994780407f82aa0394488805906e20c1c03f83c7024a4054020815080ff05540728911091e042402c8371060e044445f84c3024a135403f818721ea034c6d98dd1049640541d3852b17223732069c2b9006a052c34b80d2886b10e421a83a7075214c22aac3ed1a21126e73c85551c2d113e1e38e54889b06345da434fa1620d3a1fdc39b02690c6e05a8ed70caa30d211fc6210cae0bfc35f90b282ab08fc02c837106e60c1c226815511ae150c5798afb15ea0fb473b415582120164166821702aa3aa210bc081056a087a0aac23f01c60fec02c82cd01ae1134084837106e60d741ba8155078e388410b89bd15e623ac57d4217815a085a0aac23f01c60fec02c844d06e20dcc1ba844f00b20b4416680d701c60dcc1ae83070222388472389bd0aaa001c0458431063635c41d38154889f2bec58185a915fd1136084843d84863aa21e8c657018a40ec05a4341879e20a211fc4e300b204241838083024a0b3411f8e2106620dd41ae837109be133406183411d5210942aa423f80b20c1c09282cd02120f4411f8ea887a3090c71143578b523aa21a0cc67189630b46328c5d18aa195c30d8a930daa19dc3dc880e866f305c8798c6a86371dbc1928f76845f113c11742d9889a111c0154235874e42fc05483da834f052c6e24167846e3ca20aac3e9202a01740d6802a82a308540c3413594f61a7a094c10b01821224272410980b20dd41b885c0811b05146fb4059860e023402c82e507a503161cc8128816b0d141a7400b910e002c015407d90ee21e4015405982a20554429843d074e0e3c1e890f5011a04240d3830700b242ec05a823500fa17ec0b381350d7a03145b681cf157903160d382d90bf6171c0b3861b15862d5c5a780c5039e206456e81478ff2051a16ccb4d0c362d9211ac6f707b101f60468059016a26b431b815102aa214c21e83a7071e0f4487a810900fa04d435e82d90a0a2b1408f80b1099a200c2358f0504690b6618390bb0362047c32187f5102a088c3a18b09166e2cc42e786a0846b12ec30786948437111486b4135811a0f6205ac6f907b101f6046807d0d7a0f6203ec853087a05440aa90f516f60424599865907a22c6402c838f011a01f486d8b7280fb2ccc58c807d016a08d458040b596f619648678abc80fb38bc1138b7316020a448678ae680b305440aa8853087a0e9c87a8109034e0c1c02c8fe300fa04d405a8b2f15922dc45a78b6d16c214345a38336816b04d403e815102aa214c21e83a721ea04240d38167016a1e2c10d896b06822d9205ac1a710a605440aa8135016a059e30c862516a502d60d38109011a43d421e838f074e214c0a8815500b201f41e883071fc602d409a82d90636059c24d83570be62b321abc5f316662de432b80c506ae205a2f9c643066e1fd459a88152169126e5bd8b3716fa190c32b87f706af1f2433985a704bd059e4b28ac5099a0d5c0f2849b0a1a2dec32182ff0fea059c2b9449b834e2b0c5668ac10c860fb43fe87f70fa209d424d84930186180c4a181b10ab10d5e575850d15690b661838b4d16ce189416c831b8392087216ccac716ca2b8416c8b6884372df44b28b67066e2de209ac07d02a20554429843d074e43d4267852b158a3a8a05acb0f15722c2458e8b1b162a2c4c312850d0d8642d419b881916321efc11084cf162101f618380591fc605440aa8853087a0e9c1c783d121ea023408481a707b21af437d807d026a2c3c55c8b1d16322c54312821b15aa02d43fa8815216a14442648b10826b0c1c0d3838f1fc601f409a8b71169e2dac5b688ef168e28a209ac307071e3f8c03e861f026a2dcc5658b7705b2086c57242d983ca0bfc05a87f5102a15cc0b390b4826b0c1c1c78fe300fa187c1c7813516f62b4410d8aeb03ca0bfc05a87f50ae604042648b5e84370724040821a826b16a42e788ef10361f9c2f9407d966a2df458d8b6f16ea2de432c85cf05b21a7202cc15102aa214c1e890f5011a042402c854f026a2d5403e83d90b821af418d8b35044e2c0a18dce31160a2bfc2e788ef0b523fa42fa407d82120f44429815102aa023487a8059026a2d5403e828d06350cde364881286372dd41a18b3080fb0164084885302a2055404690f507a204d45aa8b03160a01f459686bf15fe23bc16cc709103104d6717813505b22c0c5828aef15da2c0435f90e7100e0cdc57f42d9846e38ba09ace2f0a9e01f412585c11ccd01f685183070c620b64431886515da309c56981c30f3601f4111405982a2055442983d121ea023408481351c5e0164851831b039e08dc6298aec86372cbc58a822715f5016671781a7060e0c6c58a8afb05120164571431b944a073c11b8b0315ea2c145778aed16022b4c31086bf21ce1fd405a413582a205544298109026a0c1c51281cf10a605440aa843d074e43d404683b90572) (ReplayFast.packedGroup 6 0x18f210bc6a712e5082626b84d10e0d074e7f78ff319e5071e21283f8838b3df476f8f2e82531fbc4a340d7883e369a047c02d01ae023a085c9471dba048a084c26b08c61d8a072c6bf1fa1035e50a9096818b0e0c5e240a987862efa03fcda31c4101762b08b3a80b3016403f805d060e049406b82cd01ca031431d837106ea011c1ee845511a63c14266900080f71e8c323405d821201fc02c837106e60d741ba80a9079e082416681cf00f6017441f89a110be218c14b888a80f7073c16686bd0c760cc40138447041a04f44ab887d112222544388861168e0d3c56d405d841201fc0e381d300f600ac041805901520f24183837506ba0dcc03f8109018a0f3c10482cd03a6071c0e7863b025202fc0e2860d00ba02ac1408edb0dfa10e4353810a838b04a405f83c90c26140409d80ab038a061462d89610a4e15a42618a20838b02fc30985010d4a042e0c2813a815302bc05440c1807222041f9405d8c763fac02e40a9860e02a402c8209059a01fc31d837306ba0f6c1d383a90216085c244822f0181042e09b895681530c1c02c8209059a042c261807f0a620314084863b06e20dcc099807b01520834707885f10ce218c0e28289107d07161b983751126217c44781b1050e0f1c80a81e1038a3d32106c3e707c6129a0e2c31f038a220c70740a986ba0dc409981d3038e0b3431d837306ea1224060822f07b602a4106813b030a3f6402e85450c2608d435687de835307145b281a916c507160e28b790db22dca11acc5b0a4d0836244820c845f0e9c09d820d894e14046a6410b860e016410482cd018a042403f863b06e20dcc1ae83750266020c03d84e5041a0e9c1d48235045e042c245901b027614048318feb21d108be0e981c70c7608ba11ac86f10ce089c4314217818a042402c82cd010601ec03f81d3038e18ec1b9835d06ea22d410d8217045f383c11782d901c5085e272810b091604ec762843904d9083605783da838b1b7c0e2420980fe0c1c08f8f3e80bb405402e81fc81c719b43c840c580fe03140e78216818b03142a180e2818b01641668831018907de1f184370b8a15c209ac76f1379038e07183070a7a04ca071c0c500b20dcc0718ad5026a137c586413580b20dd41b98b1b06ba2c2432b81091632185c29e8331060e07dc3fb87c9026a0a1c1ed83a9163a08e435f8674826b135402c8373161e042458c83751636185c0fb87f70f9209d43fe87570fea3c9417f835d1612195c29e807f0c760cc418382091ea2082c03681b1024a13240618b1109021fac24b853f07d6105c2b888df0b4e2ae433a81350d7e2c72104c37506e62c6c0f090f5163a1afc227901481c7031429e84d5021201641b8837306ba0dd418380e307b60ea41048b7315ca0cac1448e5484130a3472a832b07fe051e3608b7a81c70cc414383c7028e038c1138b3481c7038c1138b3281c7038c1138ad681c7038c4f5414796e62dd457283fd03ee038e30b87fd0fee1f9c3e4822716621b4c2d682090cea17d432985c90d69031629e810900b20dc41b9835d06ea0c1c0628b0116062bbc56982ff02662bb457f83fb01c61fd2099c3a5055a0f6a071c81511de0e5c0f28b050ae6132409a8af702022ada062c05906e20dd40718c7101c6042402c837118de038c02c837106ba30bc09980e300b20dc45e386570c4201641988147018a1e1c3fc81f785fe191a0a3c05906e20cc40a3823f18e5051e29e805906e20c1c09a8b9482671354084805906e20d745e18c4d18520bfc32b814718a21afc099414789aa01641ae8371185214f4198830721ea132409a81e118922e3c1cc80c502021e12099c4d500b20d741b88c290212313430b80b5028e2032071c4d5021201641b8835d01c604cc5e18c4d185227ac30b86d3216202d2099c30700b20cc41ae83710a7a038c03f862102660ea487a84c907b60784143813503ee1b4c10689eb05fe1ff43fb875704ea1f2410580b5036230ac79f80c3152508365de83d116fd07de09990f503c21884084807f00b20dc41ae8331060e2f246188c570cae12045cb80c50f0e1e243aa87b70efa204429f867b0b4e07dc79f8125036201b410641f78c76030c166849907d615c209ac3a90a3a08d435b83cb064a0492099c621021201641b8835d066204cc6188c770d820e6c80985cf0b960cda099c6d303ee203440387f90e2620544f58bcd177a195418d80c516fd038e26a810900b20dc41ae8375179631d46278c3305fe186c0718c790d8e0d0482740e380b20dd426a8371189e042463a861b05fe241c482853d060e0ea487a84c907b6078462c82871ea2191c03687f5024a137c4d480e301ae04cc622813518da15f460c45c793d60bfc7aa453180fe047c85543418e2620541a043fd8c36185c68943fb960227ac581420995de2cc459a8b3716562ccc2d68655168e082433a434180b20dd4198839b0cb203144ad897b0d3a049c28283cb173e2ed487985cb17650c6e4ad897b024e14141e541f78c420c6a0c3c237047a38220a8c4171d19042602c807f0212039406b84cf06ea0b3431d8371008e054480083dc82a311541ee4135874a07dc32f4109860e016403f8f3f2156138c26d84e1099e049403d834102aa22d41b9837506e20d74198815110521af408483fb026a2d445b18b7716ea2cc40c38b5a87f7))) (q (q (ReplayFast.packedGroup 6 0x215a162c0f30426428a15ec3831e2504262f6824b021209ac0008f0c85771cc448e42af8a821df2154c65b0c561ba434742a581961efa110c65b06f6113a096c1b70b5e187c08187fd0fee1f443e485570bfe04b210cc3a5055a225a0dfc6610d2902d627e84751de5014602880b507f9033631181b505823ff422d40b58df633fc0668aa1032e2d2c0df837319660bcc05a41bf8df633fc0668aa103222eb41d38d090dee343c0df830f07a60acc62385ad1cce234c78241bf819a2a8419882190566311c0df86f70df6343c67f8355068606445a58341197d086619880cd15420c3c1ec83d30df60e9c67f81911759046e0f490ea81fb0dcc7a040cd89c233fc0668cb3066e01645a58105031a2eb2066c4e119fe033408d8bf505e203f437b80b51a1e188c35e82f1099e136c67b8cf50902125418d83530f660cfc5a58f25197e08841a040fd81fa046c5fa82f1019a0c3c26d83d7099e33d41988cf70c523d2416140fd82362fd417884e119fe0e941d383a319262eb465f81e509b6133c07e8cf519ee1e04110411b823606fe02883fc82370334187811b01020ad441d83d282371bdc68781bf0c461af468484cf09b633dc67a8481092a1ee4407867d1df216b408d8cbe819b136c02880cd041f1bdc1fe40cd81860c3c68780cd05e22fd404082b520c9033667a80cd1696030c10782bd0362086476a8bf5054a06d41bb8c46854b1cec7174219856a0acc5fa81b5188d083e68484e119fe1b6467a862904320b042fe8811054a3be465f85ad07460d841078c46854b19e481f82c084fb0b0418f8ec284330cc41a8833f188e32fc1d1820f8566225a0f0c0c3058906fe1988351067e311c65f82af0746225a092c6db05360f1208dc35f188d01463188cb30c5e33d43158d0f0c961934028811b19a6205c198833f197e0e8c1eb411b8c6232cc0288aa105e618bc67a80cb0c56343c1a590110ee61ee415484c719fe1b7418d405189c233fc08d8bad00a2064c66940518c5e33d43188cb302362eb43158d0f0c96138467f84cf19ee185407e9045019a2d2c11087bd114a1f04285852b0c5a34041528c93073a049402882dd188e07941928bf4824b0bc415d8bf51cca0c94403411b8c9619343168d010c6232cc3178cf50c56343c30a811b024a334c1d38a8b07b60cc40df82f10af506fe0288697188e137c5a541258c5e33d408d81050c56343c3188cb30c5a3404177834b07a209f40dc80c3117e2fd208dc105099e33dc240862b1a1e192c326862d1a0218c465986150ee622942fe87b90f2620440df8a9309262d2c061812500da203408d81e10432324c15283f319a62fd4177834b041d0866406864d0c9618c4659881d04320bbc669480d8c9618c4659862b1a1e0e9c1d68cd3197e203477c4219820a1934325862d1a0218c4659862b1a1e2074669834b101a1eb433c8e2b051e08645fa481d9516137c403c361100e311a40bc6311966343c3108aa101960bcc16187730f720aa42638cff06361b6468442a98c422a4c67b40fd81fa040455084cf19ed0a9641483a5061e0ff431682a517ea0aa41ed42a59a020e9465981ff037238840eb82a507b5204e0668dce901b0c54270892719fe1b7468747f98b7a2bc21a0c34117591fbe1bf90ce8e770c3c1e98d09074a0a44649467586160abc1e940b5879e1af419886f71a12343c31180b5188e16b440987f919262d2c1b08cbf0cae19d4406873b058206c40da89a517e902d6311833106ee0d7c5a58cbf016a203439d90c70d2e031c3f748138b5a1fe45a58361100f089c65f47f9a082031c06687ef9542136c67a47ad87260f123abc1b50b6916ce181837107a516161d28379054a0f4a2bdc2b517e9116e14490c884170bdc2a081e70372189c160876b0ee226a43e887570fb615ec2ab820b0b0a164c22d829512821eb42d947eb81fe15ca3eec62f07f91f667d980a68f7f0bcc86347b790c221b40dc8886841f189c0dc820e8f4718740638dae83f307e4175478b8bbe07e42f247898a96162c1f4802a8f0f0e4c0f282f71f591e1612582671eca165c001800104563b7c8404043808628823bac4bb20c614b21f9c1ed07e51d8e01c906e8eab347468f86d719b51d0e211857f21111c4604a8076800f091400346ad85c60b7c0c24697819a0b0a342c311062613b233fc5b70b761142098c2df05c604c40c0467b870e308c7174213842603ba32fc3030616076a323c5f50b89190e1f183e90c0e15a231ec2591be5186e17a88c88c0719fc34287908c0313744ba45f58d061a2c3c845f3847a28222e7c1e90ba23afa2c2c1e5051e082a2bec45307e914c627e813889cb092c09187d90fba1cb43958efd000241ba26fc37707ad12b623384f908a112662128d84892f115477f448b80d61614208429f853e3e32244c2371b3a41da1a9c353019a0c6a227c6f91e250ff6187865087f70ea44f343f3876239b21e8c62306960b021e3c1b10b690b5e28883a105ae42d43e0881c869f18c48534341826222b216dc63106120b6a19bc0df06e618c44714325855e425218fc7d10ee1045e07f8481019612b44ce81168637188416187730bfa1ee440884950c0219da183c0ef01e60b340ac42d9882e01da13ac41500ed08fe0568076847308f407d403784e200dc11e87ec846b1cb47e5422f9dc2) (ReplayFast.packedGroup 6 0xb6616c807e86ab28ac36c89fe868b0d54432834511d90d561aa834310e125ce0e683dc923f12ec4f048f786060e8c1ae83d68ea3112422383a301c51cee39d807f0d3223dc36386c1145d1cee34c807f0e761d44269891f0cda25cc4a6899d90be0f9426384dd09c227944da885507da0bcc50788f9107223844b58a1c8cdb134c336497380fe1b043a884d3123e217c1f28945098e137427089dd135e21344b082f311f220e446c8a1712d701bc2008116923f273436089c48ea31d4436086c313e51d4651386cd13f519b62248447002a009c27086310f2219b41d1835d138203bc1a7473b8c4201fc4c986c11315188603f86210d321cea317c9cd07da283a310c96b0c4228dc03f83e907ce0f9431788f90c5a20e44708f33143a247c51382f70536079c4b684c709c20e444f2885501fe15cc3a8821109ba0d02417c9a90fb518be3108a0f10be18bc4fd84dd136a0fb426989cc8c5f188431789b509c6066c42a471783b620ba317c829141e217c014801507da2734317828303b622b2310c07f123e25ac269862100fe1b6c42f896112e5188603f86db07d20f9c1f288f90c5a20e4270873b138a23644268a17098e3ccc31082f703ce27744b380ff07220ce42b9876b0e2e20a44a249919372284c1f689d092e713744d7436b86d61fca4b5c07f07720b6239ac3b50e6925961f689ec92c3281c1f689c49287242c4cb86cd13152506315886e923f247c51386e513f5247e36d86dd13e5244e46484a68273111c013813d11a204e2442c3e907c62212485c90b0dca1b3c4ff48678052005443381dc8133244c04c89f292271b943718a22921728ac36889f28ae30fa41f1862d0ae124161f483e30ad123ee315865b0d1923de5118a2b0d7e289a478c6c91445220e36c888291d7090c11b8e3a91c723dc36f890291bf0dd478345eb874a17aa46ec5a911f5235e48388d392061b4c47f48d18a3a211a464c015004e03b426a80f4916b090c72d48ad91c2283c417894c9147281c2d78a2691270fa41f18029002a0f742b482cf03a9223e1d2827f05c20f6a38cc635094d06d638c81b5036e24fa445c99300fe0f9416c898b10721b644c389810802131c4be4341868226d2443c449086e0fa41f185c50b7e09644354881876a354a43bc87910ee238243cc8d90616262a43bc6d311b921be32d879087a30bbc1e8486b8c5a15ba433c8f903a9218e48f89210da6249242fc3e31ced191e3238a2b14461b2c4c542d985b2289c51186d71315214e40b89f713f61b4c4f9481d912a22343698890902f205c51386df145d205e36c86d514451e1e4d189b50db226ba3c0c90b11fe1b1c48146478c8e1b3c3708a328e771cec36786db146d1cee51586c5144d191e4cb86c7131d0d06037885485b30b644c986d3131d0b6637086db145d026637089f680ff0f8c744878700fe026422484371d76191c1a0407f902e0f9403f873b2182002203fc73b102e0f948608e55049602642d38781102e1c342a788ff05b21e0440b80990052360403f87b51be6376a40bc781015e1cec72a87c1015636aa3e0c2370072099c7c547b388ba1e121a0c3411caa026473583d91b051cc64df847d133515ee441847d10f1026604c857b01561cec1188f910e4a1e84247873120e5026604c87810af61cec6e987b5015635da04cc73b007208c47c887250e3a1e0400a80270132084c088905f1aee00540138099023e084a2bdc7811b5608c439d8f910e421cb401c80991f363f9c0af8e05088e15ea04cc09907c63a243c3c3e5015a01dc05790c082cb016c7c2409982ca0f6472a87811cd608c421b843f077a053c43a82d901561e1c463808508fe02647c887290ed20a741328dab1cd610fc21b847f0a66053c7c887270e9626440af87210e5a1124223805b1f0a1fc44fc8e0b13c63ada04cc5331caa39ac1f18d99013214dc741478782ca395473582310f020b64055814f07c60a443c38d991ec237ba3c3c29100723e2c6d542d987b2395473583bd029e10dc1f1843f01620b644ba847f0a661ecc39387870e96068c0378d768f67273c7c88d648f0f0ef400e843f0e521c9c3b4874b053a3ee44c842d9882a0b640ff8d8103bf273c50a81de85b30ef423e841507c6231c14889130146228c3e082d91aca00b402a8f6b139d0b6620a80391f221c9438e886b1b0105963c08e6b04621ecc72a80ad20a20ac415380af1316236448f88170f0208c47c887210e5a395416c8d3b08ba05943c3481787c636646b289cf0e421cb47f3879703263a0c29b89f28b1f07c42c7407f87ca39546c08ea100fe3aea407c92d067e2552406cfc512f1201e40388f1067624b2403c335066623a23e0c191031e26023dec33b067e241a3d9c2871cd60f641de898a8f270a5c478478187ca3a823bec449086e095c323473f93262534199896c8e770f8c744473187ca430237bc6330ad1017622b805c8d1f03fc180873f0c8919f617188d08c9b2ca4199834b166915ee013813906d604fa285c59d09bf11a42f24495804e3e5204cc45900b605ac04c8fa11321124e22a90a088b7053c731444f8f1625bc2ef43f389f641fa19bc4690f150c96192833718c61b1c630439d9af20d4e02d82ba868339ac1248e54866f1b3436f8c76864b31bc63986c918bd0c7e374892705be354a16ec2e50b16)) (q (ReplayFast.packedGroup 6 0xf8c8784105938e2382081c639041901f603e80b3886e10fc23f407d935e040c09289b300fa26e4363807f01660bec18082f512ea20dc49886f909aa01644da899b020e04144cf82d7114d02ce4d989af13721b1c03f80b312ea0ad437c830b136a185c32a86450fea1fdc40a87c911de24541d283d3066219da059c9b3135e26e4363807f07d20f9c1dc86ff0c921fd43fb880113521c4c40a88a51c3202cc09889590cc205b4445893082db04c44ac8661066226e4224843f068e23cc2f087f90bca24544d3858f0b9e26aa098c333066a24c43f788f281670e5436383c505260a6448a88f30fde178449889590c3a260c161865912f60c8434e8f8d0e8a02ca03ec9af020604944d98029002a007401383650d7a1bac37989b512ea185c17d86450fea1fdc4008713114a3864158816d05c60b7c1828311126220dc1a587bf031e031c453807d0a3a04c40c08959024e195c1c8832085630a1c15882ab11e624541a687ac82db26bc081812513660d94379897508920fa421f83e50a7202040b68f15135607b42f18915052617347294539824a26cc4d7810306ca1bcc4ba82fb0dd61af429c899b136a185c4d78449086e0fa41f186450fea1ff44d487d10dde269c31c8f1b0ade07342e246ef87ca0fa40b689ab0b52060c76189150362407229cc83712ea123c0c784eb0a72229a1b2c07f0dc225d415a889e824b04944dc86ef00a225044da412582060c4c09289b5025b1bd449341258892040c34c89af086e19bc3dc89a70b7e16a44674103935e232c08189b3024a26d402886bd0df61bbc4ba89b9053619541ca88410bee26aa092c103136626bc37a807f128226e4367820f12e9040e46589af0052005446489a7024a26d4081807f0dc21b1c4ba89b90752237c38b8930820726bc35e86eb020626e442087f5103a26aa092c9a7135e112421b866f00a21b4c4f585a90b7e200470c88cf0de625d4868812d024a24c4479895906ca1fca467c9af1372210401189ab0b963ae2464c53d135e01fc02886c7136a26e4455c63310dd228e4e489b307da282a449c8cf1191222e31b861291070d1c4764879872a0e444b84099813226044c786df13151d0e3a1890b130121de4be8509132d21c600a8027146921ae09e826090cf219c36686c713ed219e47889f290cb18d443748518d8e1b7c4ff484187d20f940118586903b26a42e587da902f112421b85bf1fc6171235dc5f9207a169c2e48bb90d751f7630e87dc8f1703d44ab473f86ee112421b85c511250bde17b873e8047112400a8023003a10fc01383e50f161e242ef480f928a288c4e282f513062404824400b8052005400e8027001616a444641318a3a04c217bc2f7101d163e1f483e50b1d1f7617a90531fad1c0622380271db204fa29cc7cf07ce0f9408684bb0a721c023e7c62100a2264a39dc0510e7628da3dcc449086e0fa41f187530c5a073487847878efa241c46e88fe8efb228c2d685ab141d1dce30386b48e7b0e4439e42f786960ce4494412585ee0e4419c81248ea70fa41f1886a8ea30ea43a847438a66250a34bc03320bd18a63148696895b0f9c256466d84ae426a2ccc45504d90cf6179833c89170d3465244278d9e34ca1f8c03907e11006237874286c30c044db435588ca430a0aac30f02a90d0e2348f04841f18ac1074043884e010a152c46f0915094e1d48fec80a319bc02842278b261f3a108c3b91f2506de22f8598822f01443108993055a01fc02889fb0c42264c40b84490052005421f83e50bc620e450780cd11c20acc48381d9036e3882066c3e907ca05b2028c07f00a2033442940fd827a255a066c47d00a2045c39d862100fe10dc1f4801507ce00741f280fd07520a944d982270cfa0f6c185830d10ee2144043806f019a24847648a1b1ad210044fc891e819b014408b807f0e7603f41d483db0606252418688510c420c2c43b82ed07b20cc4511829103ca033410888d70ea6425445282531121089e02882a5144601fc39d80fd022e112421b82ad10c60acc46985c50b5a0d0c1aa822712d10d561d48667065e0d8409c43438fe6399c1a18968854b045c03f873b00a203f41d486210c2e1b4c4d782a5050e0d541eb83310cda236417f87730266218a3b9c07f0566234c0668227128a23dc4b3466d822e0ad4152435587d20f941868879109a407c0f281e710c63b2450b42a580fe1b4c08b873b00a203f41d4862107b20f6c198830d060621e44268945138e236c46b87f706ee229440e8253818e1efa07eca330da628aa028c0fd09ba01420dac1b511aa23040dd88bc80a303f426981170e76217c1f282530cda01444c889d112a223e441c84c709c2239450f89e910b20bc44b54253822e03f41fe8607115503f608b87dd00fe0a943c38117061e1cec1aa815507520f5c3be80290ee615c412988f9105a219c316844707d20f9c0138f3301fa04f44ab888311191dce42f807f12c21b64300c965137d0a9627184d700fe0a94414893b0db22512152c2b9022e0c3c03f873b06aa0ea41eb8331002a009c07982a5137e266442042a58c461b644e2884d054a032c3b987b909962a4c4ee42d985e2033208bc62100fe045c4c086d91315045e16c862110ca24b43008621098e25f4269897910be0fb44c288f91116231c27082f1106601bc08b48659052) (ReplayFast.packedGroup 6 0xbd420a83a9003a112421b8015004e16fc2e285b301fe03cc07a873f112d03fe2a785431c25008e00e873b00461bec07bc47d05e9038e00a802701e6032c4c44023886e10fc23f801d088e1cec22486fd004610ac3258887120a03dc1ae80e281ef007439d83cf0892111c014801501fe087c07b81dc81ff00742248447005200540ed8e21036a03de1af80e28197005401389388047007439d86fd09c6007420a873b0dfa008c0ae830f0052005401380f30c62205c85189050ea20f4c15a82b301ed008e00e873b0dfa0c3c01183a7047e0f4a011c45b10ba208c0c8857a803b00a400a812d003a0bd423e80ff019618dc437816d06060dd448d810703b20acc01183d3088e0f9c1f282e7074e01643ba84e88047007417a847d019618dc437816d123604b401180ff002a00a408381d905660dd418188410d7a03ac79081bf0ca61c041e9858504c20e3c275888d111217dc44c41078196007417a847d0c6e21bc0b680230856041a065c01d05ea10ac23e812d019604e40ef886502d9077e07f8029002a0ad410f883b03ba0de433a4139803a0bd406584d90c6a04b407f847d07c600a400a83e7004e076c71081b510de05b4159834701da129a065c01d05ea008c09680ff085600a400a80cb020e076c71081b506f20acc1a387b7092a0982083c3e907ce0ad4185883b12660f4a065c01d05ea11f40b6886f019607fc096802301fe007417a842b005200543438107043e0774118801d05ea10ac1f281391cbe023c6ae4139803a0bd4215841507ca35c40ef8e8e820f007417a8415047d032e00e82f5004604b420a83e907ce24cc065823f1c8d032e07f8029002a076c71081b5088e009c143834701ea0c84130813d0bc2041c409834c8133032c3ee4023803a0bd423e807f041a196c1588099025a00a400a80ff20f60e440ee8167056a008a07fc3e907c61bda011c3651c410076107894107aa04b42248015003a10fc1f2802300fe1d0c23e84e109a6131c03e8341107223e42b885df010e06c409c80ff118e20cc4c5897d130e01bc2e58d6c81ff1b3c43c884d13ba285c07f88d88273265c4f4885911ca287c43c80ff80de0be407f81e70eee408a011c02307d20f9c499402387aa18ac0968437087e0aa409c86bd0dea11fc48284d70996138c01189ff132e066c42c40238046210415b833512be26fc4f689d513de0e6c32c84810c4a172c15788190d390cd6223843f0a4e0cd42848877033620f219aceb30b96261c0cd8848856f27cc4b38a07138a21344ee8a170cb218942a080ff0a123bba142c5ed1cd104e6349812d889210fc1f2813908fa0bd431586f507aa01fc269886f0bea04b417082df06120c3c1898341107216f42ef8335072a38bc15b80ad050904b609c847d025a0bd219ac3351316236414a88fe866b0cd447286cf118d04e626289410c0601fc2628099115617d409c44c58c06131229cc085056a088a262c07f041a131403f43d58cc20f521b2c1b106ca246c0da44eb911a21841488868898b083c3a14495888e12521eac62b0f210f161bc9050872b201c4aa888312510e4647188fe86cb0fa41f19084869b24b4460828f121d0d1e1c1825e85e70bcc3d1434180fa20344b086cf13210cd614d87928643218443a829b11190bd616b82f4824b22141f18029002a0492083c8cd12f20a3c48b410585ea0414083887a826304c4517410785ea041c1f483e30c661a242b442f5820e04141f483e300fe1cec319864705ea0ad41ec85f50ad10bd6082807f0c8e041c39d863300fa0fa41f18015003a0f942b785690b7a1e046c3837511be0b9c02c8087048242f2161c05b04963e12083c107020a10dc21f847f05860b5e21f84371bb90b0e1f1801507ce009c03f873b0c8e18d409c84a709aa0dec3c14221836a3882106c86714662144515416d81321c1403f4107820a2644451807d12c21b1c03f81070a7a1c12083c107020a2644451807d12c21b1c03f8437087e1be423f4107820a2644451807d12c21b1c43d807e820b01f4082810702da02cc31780510de6203429e862082db02cc08381050a7a01fc02887cf145e283c1d4861902da0f6c0998287056a218c47084d506821d820b6c7cf00a200a400a830b0606197c4564107820a112421b83e307ce196c15880b30dd6041c31a90470d22224c253410781661bac03f8107020a01f44b086e11145041e32d82b1020a01f40b68107127e24b41f6893504421bb4106807e844318d432d82b107c60f9c110891285630fa41f3888a841b251436f893a82db041443288a2820f196c082807d10ca258440683a90dda01fc36f86011e32041a09cc449086e41442e18692820f0ae427590571de20cc41bc82b5036a226a082c8ab02090206040908e820b041c05981050a7a1f3a098ca230b5a240a092c1d507b904161d486f300a228bc17a813112da049482883d5120e1ef408241258de601442248437066204942e286431e2e1cd445c82f508920fa4282851913ca040444d88270362273431c81f682631bcc02883e907ce199c799884711a23c6431c85051172279426289cc824b1bcc02883a905664254778867d112a04e442a818921ba22e2083c437087e041c02881250de611fa092c10700a21c1c29e8050820f253431d83e907c6041c0e8856e820f18ec224843707d2))))) (q (q (q (ReplayFast.packedGroup 6 0x128c08f80f08553004482542278b42089a14fc59f20510a2602c8788848f156c1fa423f876a435211dc3e10bc508ce05d80f2842f085c100c4730401089e27d8118844311d43e2420d85123212100c4fb0b4a04620efc1df1caa0efc71741fb87861e5209ac0bb1fa604d20fbc115048d07d61348fde83df00447f841df877a27c20eec291181d07662398f010231075609c85028013002433f41d1801207ba0e5c0090f3506d60048d4882db00247cb41498012146a09ec00906dd04e6004865c826b00247de413180123bd2096c0091f5504960048ee282330024228410780123b42082c009039500ae004802a820713f4100853081ff08ec76540f78cd60cb2075c02d0f8d038e1d486ed201503367e087d881971b545f940b384d20814119829e8133176c7a5408586fe42ea041c08317062e6c1488ba68107020c5c082931711020e147829b173901fe5218193031e062c522407d816e422c29480431086130c20e4059801207d40fd802a80a300244f390690d6d00ee0c087d88053114c2128eda804f148c4f3402388ca114c20c840f1eb2103200ec41f20b10056016889d1c4d002e07a84d901d9002642f801d00161f3c0048015010a0b5a00ac01d00161f3c16b8009003a002c3e78449087e033423e87070076178c7558009003a002c3e7847d0e0e00ec20a80cd09ae132c01384e30046014402c802903360052028c01d00a2289a02cc01d086e1124011807e80a328742e6892480770aac47a402787d2002c00e87cf0e060f9c383864b1e66008c35e89ed13e626044fd89ef0e6227544af861f0b521504240865706723eda00ac0230016262c2d489848013007400587cf0a7a007400587cf0e0e192c381801500121a8c3c84015803a10dc22480230b7e2364470835711a900261f483e50b0e002c00e87cf0e060f9c383864b1e66016403e84e30046002450b8849130e2874501896305360bf439e400983ce0054005801d0f9e1c1c32580590f22194c01383310a86373c21b8449004600742df80090efa3aa2004c03b086e1124011801d0b7e002c3e786bd1c262084312854109223aa41138009025a1e544914027801600743e787030e0e192c00a83e907ce3ccc1a780511cc50056005801d0f9e1c0c383864b00b201f426584e30412005401380c301de05043c886530d46020c02c8e13003a10dc22480230b7e3aa4312801d086e016422480230b7e00242a88117204a2772041c059104101fe2df8ea880b3007400587cf082a0b5a028c00b003a0bda011c01d00161f3c011875305ea11f438340238046007400587cf0a7a1c1a011c05109ba138c00e800b0f9e192c48284150046153c22483e9002a0f9c0138dfb0e06221c0e88f3301e60574013801501e6111c09e81491c25014600e800b0f9e0fa41f1843f05ea192c807856880470f8c1f48f1b003a002c3e7843f0412403a005c023091e032c059841500160504410400b8046032c05984d9003a0fa41f18015004e002c31c810301da21c402888171e35014622483e906e20b340fb400b803a10dc22485bf1d5200743c382b300b2002c01180cb01661364028807f0dfa0ea400a80270b6603b42a1407f89ae008a02cc0cb0046007402c8a2f09ae02ca02cc64105ea032c011801d10a6136442a83010c920074011864105ea136442a80cb13f61ff402c894d01d6065c44a40598fce007432082f5004612fc4f284d910aa0c04065885300fe1bf41d48a2713f60f8c15c861d032e225407188e10106016406184a50fba1a3c04c87910362081450786a50d75020e00e8449086e171404140e3803a032c320885305ea01fc37e83a9010a0ad418583d30662226c0d8821e8197008c26984d105e902660dc87dc80b30ddc0ae4029909a16a442240238046016406580ff003a00a400a8099050e0ad415682b30fe604943c381d91cce3884041823b0606241c47f88bd1206239c47682d5068a0bfc4f581e5072e037c3fa85c70ae6044c41540cb87520c3c37883d68133016407f80230752007445083d9112e0f4c35e80e306060c2c0ae80cb0362150c43e88911046026443640cb888e0fa41f183e7004e0f74710863f0f6e3ccc435408387c6361c1ee822080b303fc01183a9002a009c198810501960c3407b80510d7a1bc41e782f50106046402c80f506ee041c0b3821f21c222f2083c4490052005421f81b103aa203c17580cd02da045a07bc01d139a041406180ff004600540138131129a03d407b8377020e241c35e86f1079e28bc0b381b10fb904c608280cb003a111c06f835d026a2252082c023075200742238027020a1bcc02889cd01ee253447b89c1027a255c44a40f78de6014400e899d01ed041619880ff00460074224843f020e1af437883cf079a041409c837706e604c45138a2f120e253408b875711c2033429c816d83da178a098c37306ee1bc40b681311d5105b635e833102da251447485ad1d5105b61f18fd70fee22943e489830cf206c41ee8786827304e400e8543112904e601180ff020e1bc435e8543112204e40058ea882730cc41f1888507ba0f1c436412d9c8e17b475541179c8e3aac2f68ea8820f0ea400e807f10a605541fe81170ee503fe00e80ff089210dc15985c481ff008c1d4801d02aa0bd407f8449010a0c2c10f8dfb04b20f4a07fc02302aa) (q (ReplayFast.packedGroup 6 0x1a6c03b422d8c8e033c6b3805b08ba00e41ce8d4502d608b47cc46a38a6e11a4816869b882a08ea323c69b0c8e3a1234ec4151efd191e067869b015e191a34dc0cf0d123a3a347ce8d03ce3a52344c0af0f82391a11dc53708d227e421c843b04751a1e3e08e448cff057422d83d9167d08ee02d845d0e5a1e9c7f38def02be099411d41e782d63c8a067cd71019e19fc7428e351fb2079a33fc0cf0cfe39247ec803904ce41dc390872d1fea3ac233fce471fb21e142308ea2889f393482d8de4868311a422a859d05bb113c159805084af11a42ce84930682125c12b82dc889311a42ce85df10ae1f8216ec44921b20b7480540f7a05603dc08c46798c1642e233bc597048624ba323c6471c69079e0f38e7e8c6718cc458467585ae08c424b466d811618ec004451387e208c4289466988aa167424b83830b7d199e31985450add14ee03f8a390a762afa0eac1d50231199622782b32015124e23484550b3a124c1a085be8cbf113c35b83dd05ca25ba289c54f092d0276230872d0efe027428982650d32142a0d9c59d08aa19b412b81b307ba18843198fea8c5f167423482d70a5114ee088819b0c91085e29d8216850f0a1c317897e888b1ac421d846908f60ec4222465d9bf2416c7514655857e3624350464d86be2d62324ca59174a065456346478f6639ba216c42d126d1916353853b0e051086232842100c221fa321ca011c4118fe0008db88beb4394752409b88ce17d2000c46304e21fa412180030002026a11cc2391ced18ee27f850120fe3fea31ccd4d13e9146e7d1881e855f0abc71d447582a6146a156c2ad111d106629a847488231064208462f850e38c21eec44b07b9188622a900c8c3f11547b7461988aa363230bc4ff20d506d622a81b482db11540b642d788ae0b5a23ac5ef0d35033623a80cc8c1f04e43464603887211fa20dc5bf03663c4a208c46508221d3c006841a8c030ba42c490348bef32345e8829b1905178e42584eb155d083610685e2866b0abc71b411d823a0cd207fc7290e1e397c07f8e20806f00dc70f440b93b2102a2f1c5e3182517d627e81188bc73efc61c426984ce09a22ebce2902791756760819c8b9f426475442f7808a0bda2e3c2711ca5026e6f4809a8b6705847d18fca8a13142436086c718e916b60a288728b330ba47ba458f80de2fda2c2c6091e69091e22b85a11e5a091a01bc59b006d15ae334856a8ae3115c2b085708af7071471045719f060b5a2b5c66b0231146e28d84828ac713f47c7405780ae366a2aec55d1b2d09a61348da88abb0abc73940579d2241bc390872d0e521f8c3b480571d21144663785330dc61b541928c3b04a631c202bc0571d250f1e16883c6855f09ac231859b046e0abc3f6872f0a2114e66a880908a63363c7298ecb1c4105361de814c8a373f4c45d8ee48a23000477e44e586f604da04cc70701321c121e6c9330d510f26305856a874330541478c3a800f045400341e788c21e12084c3cd079210da02bc24b0bda164c135846309ca042477e85d70fe23f8484985d503ce41f402b83a10ef114363648be5041e3002284cc710d7e31ba1a8c3511a4e337a281c269046e0abc4a9423588c608d2275ce1d0d66199408c414d822a053226ec34f029e3d1a117c22f128d136654d806f17d513165f28b931809130e6908baf0a223452253cc6f0d9630ea1c8cd250722129c37186d11a5d129e1c88d2519da1b2467444a38e3213ba24accf9198e1b3c67f44919a0a342435f8d068917333436e8d068913364409d43dd8882419a167c563059d0f5e36c83dc86a31b6c1eb42d986a20b62108c6990421120629e8598853f157414f4307808a0c1a13ec62704f90cae320832a84231b2c1084451893e3de2224c6090c1a1a42106cf67041a2f7a223c2a920650b3e167868b0c7d040e0ba810287eb34741fa8d1e887f336c62f829517ed0fce27c83f2858f0c2c16343e78db20f9a21bc46f212110a64ef86c30daa3022180c42906022dcc3718b3e86031b94180442996ca2d8c3708b3c884f20a414181d6883b348468f86c519b510367cf8fe505d50fd635f8d20871f0a941c743e98a1a3ad21f3c6df0dca33ba1f2cd0b0dbe341a1f1c3e3167e2b941478b1687c70f8c149829115b10f8e56a829b16150f863aa83e11a461b8466f43e18db61b643698cdc87bb1b943668cf287af1b0436c8ce08673193458f8b2506722c821eac9df106a2fe21e7c3b500a10f1e25280f0877f05cc86a43b1876a0ec42f2439b8c6a3d0a1c8cd251e3e34743658cda86770e44611848b195e0cec65e41d39fde074c78e84270da633c21caccfd0da633ea1c8c3b9194e308a1c7ca0d1f3e20221b2c36517bd0dbe1da900a86cb2fec3628bfc86bb1b745f243578afe36421a7c16b029e0c821a6c1611f310d1e01f82f6847b08f41208e0c868b096c2e0434194220acc35b844e866b074410e42c784b20b1a190c5351c290c0636f8b4084033cf483b41d98402076217fc259059a28b217ec60f0c0e129a17cca1121be140c305856e810b02142df42f7811602ec01542f59a3a11f468242d781163f3408c42d5a14a38ba15bc63502721a4215ac3c315b10ace172896f10ad0ac67b4891c8557050408f82ab1cae047c77287d2855710a4251892b055623f40e781ee855f1c8c3ad84888557) (ReplayFast.packedGroup 6 0x2746e98dad00d236ca04ec03505762474002872702561d2c6f081e71bfd025e04280950162025c04580530052011c212845308d2010c317849d094237447248eaf132a00d40f381190e92140439186391fee024a04bc16b08c2014c01482430452024429c87270e96025c04e8d7703ce355a04ec08b08a6010c24e84a1080236444d840978d1e38fa042c053008e0254042817f02ae02140298453084a11a423f8533015e011c04b8df71b9a35bc0b08115085a16ca04bc08500a6114c212846908fe14cc0578029008e11840b58097159608a42308d431aee352c6b9816309ee1b3c04e40858116014c229842508d211fc2998029008e033c0758151010a3a920a8c05308c205ac3cb851b0e5e04543918dd11c4e167433a40eb811602bc2298469010a35ca067cea3012f169c0298453084a11a423f8533015e00a4023846102d608a46a18d77123a0aec3908727009a016c3bf874b1ace0684208857f101212a425e84c70a2a28842be821100923f1a042c59d1ef60b5c27f8501083615f2034c1e702de1d1a029c097010a014c04a8068810b05dc0a88e7502d6118404287d3045102160a88177012e02141ce87330e961cbc3918e75083e014c04a80eb1cf2120473e80cf069e395a0bbc085012a02c404a8053012e01a40bb865c819f02ec04582a508de054c06781f704e63ea40288119078e0d5c2ef417780a6025c04a80691d4605dc0278053012e0254034822f083e11840b58f85045205040a78e6304e63b6c05d808b083e11bc06781f704e605f402881850e3505de0298097012a01a41178085011635cc6b784810c3235dc28084ff09ba06cc6ad406982ee01a2117c65d012e11bc0298151012a3a8c0b5822f04a2093c731817d1c4109ce21d8439017611bc0a9848303ee1ab41c741519ae2021673b8097010a0b0a084c1090799021604b805304e6021208ec0bb011600fc08e40859fb23aa4240808502a109ce04b805304e60a9c161cfd90cb90a9e12587630e521c3c0308347034a3f72139c0af1c8d095e1f98496812f39dc139809708aa025412b85370c76435a12bc273012a02c404b846904ae403c20a871084e7025c02982731cde115421589f9054e016c234903700a639d473e816b1f3a1ccc3a5834f1e46395c04287d2854f02bc71a4273885611544fc868908d240dc746823b1d2a13740428e5c82a33a8c75684dd1cc5025e73b809702a23a3a11dce9720b637d20a8cea9048605447c8823b0e41054672382c31d4504760a98ee50239025e04b8151015e09cc390823b1ce109ce73c80eb81d635820a8c0af1d1e025403b84171ae1025e02980af02a239bc73c8273116a025c390872d1fce05ac73f42739cde39fc23480530486016c04a816b1f3a14e439787d30e4605f41d84151812a01dc0a88273054e090c19142a7833e35aa139c4171afa35e46ae825102c9054604a8077085e09cc153824302a109ce234809502fa09cc191cf910e421cb41918e96885f016c20b8d7d1af2090c7c243b1a012385a191c7971acd025e4a3809701210a9e6a790270e421cb415387151af50a9e3cb84171d3105467c887210e5a0a9c3cb8150854f35bc0b28d6683ef0c8c1d88136834f0504247879e82fb02ec0228153059a3b946ca84750016135430140698a6e107c1368409088a10e4034817d02d105de27e8537095e11cc20f84b302ee11b429390750afe26ea0c2c4690b3a142c2ef82a7092e199c31040cf82a6112c2418fd3030a22ec08683c708a2265204ec3430a6605ac04e8a30810b047c01f8469206e167422a808b0176054c772811905923e1c07683dd1b221514042849680a7014c6e180cf034e10bc24941a780a6371402981a70926014c0678e75022a00b402781f70c3e179a249c0cf08d2014c22a849313f210ac29b826d1abe167420a8f7f0e42247469f449380a635840678469206e10ac0678343015e014c0d38053019e39d471a8e7d0c8e1d1c0f34053819e014c249866508aa11a42ce853713f209b420a85130f1e3722289c7210f3a144c4a34665819e124c029842f809e115421789f88927124c6e7463b882a01dc058449380a60b3e02782bb1d45014e067849300a600e40b684550a6e27e4136842b1a823e6c69e40538926350c0298dcd20b636b2029c0cf08d240dc21580af068614cc31d859d08aa022c08c84f11b9a36cc6e98dc702d6137405b8401013a36f425e84c71b221c8416780531b6118ee067859d08aa11a404581191b9a36cc0b28231048a18ec6d8461f8a6610541a14493819e1154249853713f209b42158d6704761c8448e4493819e187c2498343019e052c48e87211d46191e396853308aa11a42ce816b1fea027413284f10a160464045895d10b5187e02d861f015e016c15d86868c3f0aec6b744938856107c6b3425788d2167412b84930cca187a067c0cf1ced08ee23986a30476112c34e442f882a3dc21cec7971ce9033e0678ea8833f105c74e40cf9b9e033c1ce806d012a02c429b84730066025403b8415082e27e4747854308da102421c8445022a24742598f9f02d23c4429387270d0a057c75685db0e9608a40cf819d0dca1b7421783b91a72248a1cecdcf1d463eec067422d812a02c2067c6471ac6191c067822d0f8235a2116c647019e35a411686471a8e24743908d59012a))) (q (q (ReplayFast.packedGroup 6 0x25413485c68047007c00083eb00a6008c02d8e9f0002007c00b802300b608f407f8f908047007c00b80430001000e00083eb00a6000c00b801f008210ac08f803f1e5607bc00d804d0046010e1f58053012a1a047c887290e421c3c39685311dfa09a46f78e9e80470174021854f00be127c25284550045017e109806101e5010e1f5804300be0b44247856f0426018607783810b81017622a859f0a9a153c021805f091e0174077405f830e030202ec38106fa1712021c0ed034e03ca020c42b044a163402f8f2a80473e0c30986830b7d007e030801721163bb41a380b70c0a07c4232800107d6014c0018fd908aa047c01f821d1f123b1c57e830521be046400f80f3097a209200bc00300020fac0298095002e01842118fd9004218143ae8281042a1084240908b012e11942c4817f0ada18f4206860d07b20cb435983b6802f005c010c00107d6014c0078dd90eb236da00bc00308aa10ac00080210eb208dc1f580530f82005c4fc8e9a80430084000803907d6014c71780231c86117402d82411f36053c00b8f991bce3dcc72740239c5e35540004021800610ac22a89f90042000408f8ee50f8208ea010c0030082096400083eb00a61f7c14f811f1dca008c31e82ff0042127c252844f08aa119c11386128047047c772890900061154000854f089e12bc233907f0f3e089c247801f060d000e01182431c92000c3ac80008047000c07d8000802f3e44390872d07d6014c0b28ff504ce390a001c003000200e41f580531d3e0804729400380020fac02980031fb210841f580531d66416c701400380020fac029800f00061d641f58053002d000e31f8dba8003003c00180230002011c2948043093a01a46da8467107e017431f4069800201a403e8047001e372402385431ec50006000808708aa10ac011800313f20cd2043c2af00450006000802380d2003c043802308aa10ac034800313f23a02011c0690006008c7408e3d1d163f643d98e72810f011c6ec4003810e141401b81290006011c0584003808e05ac13590e50e5e1c8c3ad859b0be608dc11580030126053c1558e16812f1814421908a810f021c0078db2810f011c71a4037806a00047548037008e04a201bc22d010e197422a8d71009e00d42318095006e3e140b582310452050407285430176025a072c0e50253003c6e740e59ae200d4043865d012a04ac2bd409781ca09d404b40e58886112c09a409788aa170c2e28f95088214048078f5e806f021c04b865d07be35c401a8463001e02542cd8f2f0e5e10cc2788dd508ea00da04bc087006a35547324087810e37b46b8803508c6025c1388128812f003c04a809701ca3714095c475088205f2072cd71006a071470b40978482395a043cd71006a021c11a8720810f16b46b8406b808e39da02bc001006b01a4755402380d2011c00bcdd9001f003c04b800f002e01a46ba401780d2013c48e87210e5a1d040a1805708ca030c16784b30a6e00d404380170872149c1da841f0812003423684b308ca008c854906d1232275a00bc41f081201ac00b846d15fa026c70140878a6e230c6fe403580ae107c0a584630452057c4fc843902d1003e0348eab00ae17247ec800f123a1c8439680af02c61d64722400f80ae02bc043908b0a8a1824308800f029600d409580930e421cb4072412b815e08c447584551f01039673a90e51c69021e02b841f08ca008c48e87210e5a025c030908b1d8e000405780e50082021c2648f050bea3922072c097015e003c48e87210e5a08e470f90e51c1102765c28bed03262f6a04bc09d1ae1008e7e7840e801f015c2298023001e12f4136400f80ae008c259807d0962114c232841f0296030c5109071001a003c02483551e1e0b848568f3f025613ac6b88115012e169c12385610ae2156c7bd865102ae0754329866b149a290451f8a4b14920cfc0724097822a013c02b841f144201240a580970a66179c751412b896e12c425984810a7a102a075c5e3019f01bc6024085884a033a02bc12b084a015c042812a80af03ac746816b02a2118c02b814b045205da075c15106a603ac0008ea481d70d4c02d8151025612640758e1e82a305440b0805b00d20aec753416180d23a4a0a8c1850257054473b409d84e204aa02bc151012a01a402b809d00ae05440a58f631c69015e0c2805702de016c0b082bb1c89015e034816f030a052c01a80951c7e3a3402b90e509321cbc70d87230bd10616212808482df01a40a58e4b1ec63a4a0b0c26b056105460a88161123a1c8439687b507d6014c0578fd51afd054648e87210e5a05840a883eb00a605ba0b0c16107d6014c74880011d2505de0578d6682c3058448e87210e5a3f540bb8151123a1c9438e8184834310547d241859d1a38fc29b84671e0a02bc20a82551acd05de0b0891d0e421cb40b1c2711fe905860a8891d0e421cb41f5805302c60584721816f8b8e37ba0b1c3eb00a61ed474f4161815e35d20a8c2670eb22474390872d1bde0fac0298e9e8257118c7d3880481d7118c1388efb1ef9033e0248639093a2882058c0691d0d02762ae8e3280eb09244e74031840a00c438e874d037a01d204bc425144215f427784e7001a0f24316865113b20b8c1aa84ba80d3014c2128069010b114c4fc406980a6011c2a18ea300a602140148047012e) (ReplayFast.packedGroup 6 0x2055c0ab000109d6056898c80c301840004273815a276a057c0af000103960728000817702ec000406b80d60002017c02f0001005e0448016801f02b4044800e84e31e94000426b8112183a134c0ad115103de04480f684cf02b433f42178112085a110c2210001097e2ea800084bb02242eb425b811213aa12ac0ad0689040e081800084a33d74000423f847e00020efc0ad03bd076604481d880a30224028401d803a000202cc08900b103360668000810302b40404117815a045a05ac0b50001093e056867c80130224004424d81120a22123c0ad0cf5090e3ec8000848302b4778423d811212b20aac0ad02a9074604481d0839702240e541b5836a000211dc0ad21c108e60568e2e846b02b472a422f815a38e2116cfc9000108ae86a800084531f0c000414981120522113cda700010896841800084474164000421f9f86000210ec739000105c60b88000842b12d4000410f821e0002109c8030001084649e8000827b022409e420f815a4252100d079000104e604481388263022409841fb8f9600020b9c173000107de6f18000814f029c00040a181420002032c0650001018e031800083df11dc00041e7815a394208cc0890231041e044810683c702b46db41d5815a09fa0e3c27b0001071613c8000837b02b41e941b3815a0f620d3c0ad07b506860568e46820b02240824187815a097a0bfc0ad04b505de056822282eb02b410f402b811200aa0b7c1750001027e04f80008147028c00040a5814a00020b3c471000104d6235800080cf019c000412d826a04b455986dd153504b636186d11531048e056824c81230e941d480910bd5036605682e11189022e00085a302ed00fe24b859d06f216fa014cbc517961b545e4401181120004056852908a611ac212804713ea0fe42be800d0942127409180290022183c045812d1eae055c4ab825d011202b410f8d7102ce036409f818502fe0b54488803e811702b422984250afa1284091802900220fe400689f5008e14a40b3825d00020224235860f08fe134c26a808b077e014475685091d5231cc63485a918f1022e0568d7102ae255c10f81848023000409184250afa114c1fc800d068627e40b780110115048e056842513ea14a410f812282a30cf41b3895a82470004044846b084a061c807845313f211fc043857d09a6127425089f5008e3ab42a18e21034204e478981a71f020af41bf871f02461b3c0a841a7878a3e020d0c0ad0b820d140a3837703a5061e0008089015a10942be84a113ea011c22985291ae211ac23f89f909a614f426a80870c1e061c7568543028e074c0b5909502ce3aa42848a7700de2f320c3c0ad084a27d4294821e830b2b4c579806f147905fe056838b115e0e320bec0ad04b9048e21289f50a5202b410f90e115b1007e000824b204e1c9c3a587290ed214bc39083df08be048c2f6801f036e1dec2a885530baa13cc1de81fa82f73a4c20b8e7a828f0cac1ff814716e502462d1809082ef437c055403b807600020b7c00109a24182073c00109fa05d41d780e71aa505ae248816b1a1e1b1c685416b8d821b4c6864169943200020b2c3e107ce059436e86d519d105961f38ceb0dc634b20b1c351083905860008477012e196c2d285e4815b02b4000415195d62dc40dc8b2681a3000422a850101a1053e1b184e48287173c24d413f84ba059c569413595522a9c3628a94825717c42d8412994ea29440c98a70823f375c000411d811e413434b408981120002085c24b021501fe29d807f0c92065c0cc8a5481ff0ebc1c340fb83a622dc02840ef851e2fba076c5f11cc1039e09f801912790396233817b0d56372a06cc56b065d03462d080aa817705d405a87f30ac502de29b8bf6816333a484a8b72815f022416e83dd0afe362c00e40ab811211ac08c409b8616433419d40978c561a3204ac09508fa298a04ac09514ca1b7c3728a67041e298204aca690db22992048c58b0bb9015e02b86dd0da2302a045c59d08d6022422b842500520d042df857d093a0752008c457038e115c2ce85bf092e0efc05680110092096c24b866906da1f8409b80a30a15021e235808908f613aa03ecb7519d64254638407781120bac3ec8ecf03a2177435380b880d7410c0da406987660142030c3ab065e0eb40534037806e2aba02fcc0518021afc601405da13e10fc5e2829917bd016e5488cc703222e8a02bcbeb0d862fa2029c59d0c4207342df404f9dce1c642df404d8c163ed2021c15301e101065238b4900de2b9201fc3d9056e0cea01cc019001a03b2017c1750ff500860178020806f2ab435f8aaa803f092c00f40359ae2008e055800180023682010c11501a1005e27d86630231003e007825d008a3cc2007c3870716039c06c802a800717bc7844001800201ac0944001802e000401b81a100460084007804f006a118c04a807700063792011c001006e04a4257800f005a14dc00b845508ce00d4231808b09fa026c3fd8fa51f06057c20a822903c6050408883c7026900863ac8034801f00040078d470042005c0008037012a3e9420a8077000200d43ac8d588043011c0008d6280070514001401f81223b74817401780ae3aa2000c0af0001000e01c834c8003008400f811f002e00041f580530006008c08e89bd204e1c84396803f1bde39043218e9e807f)) (q (ReplayFast.packedGroup 6 0x3f211ac6990f561b043678c3e845f3c9c25341ed83da058c36e86d11a6108163688be483e330145fb86d10a1907b60b18ced0d8633aa0f4c5f10bde3ae20f3c37b0365078e84f80a8803f164c00f41e1880616548124145828a432c84e41c1952a2a8c14d8a62837f1b4c5524183849e0ab41e580a6823704d407d81d3076a0ecc00086af042616740da82011ffd04360f68176819308e400180c91b81040612b81b481f307fc08886e6812302441d3825081c317c44fe409d861605da02dc29903260a2c5ce4007800e11ec23c805b19f233340c98bab0146025c0d0405b800e11ec23c8455087200d407080f90342025c08680a3017e027402d82070536080c1028297198e2e8c61b8cd1031a3abc59c870706d6382c1be84cf19760cc46548cc50732188c16081011dd103e6070800708f611e422a843901f21c0c0f3810d812e028c04e829b052e331c5d18c37031a041459c40f988aa11e423d80e11d5e03e40f340e1806a10e423c847b000e06842f880970146027402d82070536081414b8cc7174630dc0c68b39020a3344086836b1c1632ec198837d0cae0e64654862305821dac2fe8713102242dc76b812701c2330a086cba3198e078c669870307d104162f083831c15001e003847b014611e401a805b03da0c440bb405b820a016c52b819315390416088805b0336063c5d440f9878612543668cd281df07b40bb8034817f0adc1b4400788f611e422a8035017e33e46668c8d000e03bc14581a081df310c0cc81051691001e6668c8d072633e40778d05025a340c0d081e90516310c0be8d07199a06c40e481c119620bbc1e8876b0ae603e4089819303322a7c5d58b49000e22fa077cd07191a333432080ef0516310c0ba81b10392384465840bf88f611e422a8035000a02fc6638c83021a333c36f811b01de1c1c668828d186e3abc2d48cc9039a05f208dc47b08f202fc6638005006a11540868ccf0dbe320c08d8ccb0c6633240c18c37051a16ac2fc87090fc9060e05f8479000a00d422a847b198e04346678c830dbe046c66581f10fde32a40c38331070616d430d8b390362031c0408a90823717340f481a1051a30dc3f78ca91fae1fd44d481830af2332429f81cd21090436641812d199606842e6828d186e0434668828119a61b3408d818312e6332208dc7d710360e7c32c818706da32ea086c12d03420a3461b8ccb02fa06c40e481cd1952332431385a9023502fe23d847908aa00d411780bf1916068414c8c11021a05f414c8c1103fe06c40e481cd18f6322417786270a8206fc13e82c10bda1dac3b889a90fa215dc0478558837f0cc4199834b1902324431581be821b068414c8c11190e1b94647810d0362072463d83bd0b6904360be8c10817f11e423d822f190e1b9422a803503e204b464780bf021a02040cd8a80821b08d414c8c110362072463d8e110b6a32441988692817f08bc23c8035025a323c17d81f108f6321c37284550e0e1c140d0829918221fbc63d861d017e213c6448f030fee22940868b0d0706098c0ae81b103c104361a485b505e606c40408a80820b0e0c0c340bf806a04b40f8847b08f2001403382230426043429283b5030205d40bb81c1020a0c4417b80bf094508be14981a081df05943838234812f17dc04b80ef1999025e148829317b5004623d847908aa10ec01a80a3013e001404b8165045e04b41598011056f122c37286d919a10ace18a84cf0ca2088c30386090b16161c17286b7066d04b60f8831302ed0046002809f006a115423c847b014610ec04b822f02ca00441da86b70c0e1834458865105c2162c09686e50db209ee54c806f17d104b623d8165013e09ec09682b197ca1b74601412d88f2115401a80a3000a04b2117c16502c60ed435b86070c1a22c4141865105c20c542c5827b06d208bc157c58f154508be11782af0db6155468c42af952a01bc5ef412d825a1b9411786d919ae33941f68cd0825b122c0d0806f15060a3c54b401182c604b400883d700de122a04bc36f09be0e4404b89270c1a381a155c47d0721075653c8a710536297a036c2e105be0752025c06d009505de036817682eb01b40ba40af83de02ba100c4410cbd0426100810881f71af407d409b85be026a153c5bd0cd902461728090851307bc159425d83de09720b3c1670c010a16142823885031ba447d40e781ce1ffa13fc135201d09ee0b384c084f304d4782423b82ce42320fec06503f908ce0f785de83c7119c296401788ce005a0edc16f2035052e0338167082504fe20b8deb0f521c8c3b140ed80260b22042c14b03c501c60ed82cd030d015e2a385688093135c27182c4808f112c7bc8f828047189402a8459080a100c3bd854109ea4092010c15d02b20114119401180ae0d92003c09f020d0016023800508a610946e789f908a600442b2855f0ace008c6b8854f1d520684751824b021602143dd8eab1bf216946c880aa800b0014011823a800b068400880050aca153c4598e20800b3aa402380231ae2202c39287370e3a092c05680110a9e00b4229842501da052c08a800700e20014010848f07ee012471040ed884a008c6b880110a9e042c2298ddb1db63762056c80b1e1603b2044c0ad027d021e04483ce8003021c00040b1815a02c203bc077000101a6044806880fb02b403e40d781ae) (ReplayFast.packedGroup 6 0x29448684bf01e626f404340a59dee25bc2df8faf087a05f484f80ea810f055c0d4407d805211e435e813507520af412080a10bb204f428f802908f2049423e80310d7a13a403e894b041e26f40d4407d8052049435e81b3034200d4018843d137a06a41bb815701b603a407584a50056427c0d581d880bf019c12e8212806f11f428c82228053005c01b81a10d7a1ae401a8031055a084c01482fb213e017a014c017026a1af401b81b300520ab4053801b00321ae401882591296270c41688f706e603f40a340378d7a00a40da83fb006218841078147036609641af84551ffe001400b82f90862150a014c017087a00d40d08ea91d46001440587290ed2253c13287250f4214bc39085f10b2e3bac01480231ced00a61098e8e80470f7c3d3802d082e1ed401187d4802f00d40188017004e00a402f80a30276142c1774029802e009c018802900de11f40b54029804e1af4134830d014600dc0c28a85150e1afc5444027814a1af428e847b010d005e35e8269061a00c400b802700521af4134830301460ee403e86d90daa328465b82d918de065c058407d8d7a09a418180a300fa328c0c28d2c80fb1af40d9833107721b7c65c82f3138e01f2063c3e50db21b546824029814600a464d81851a3d00a635e8269061a009c03780a3005232640c282f480531b4c1fa86d30d7a09a4181830d004e01bc17683a7014a028c0d9833119f232d464b82d903ca317c107835f035211e466080c700a20e5c86385250ed61fac68a4027804e2a9c55286d31545009e0138ab10dbe2ab2013c6d90daa2aaa00bc0310566033c06586bd074e00c4159802704d20c3418180a5000a11e405582bd0b46167421e8029041e05f40d48051002e19340ed895701e23c6c22340cb80622fc40658bec819f1af41d3802704d20c3412781b3082a0014067816f108e1adc3b782fd09dd033e20a81810a4a13b2020c30f04d100c635e80cf008200c423d862d026a194429b82df00a100c602081e9006209ec0d083c30c5a153c0d080350d7a0b5c3288237062a1e640378a96808301040f48031006a06e40da843d04160b7466d81a10442099405182a1174e1d940c68f36844300c40f480410372082c0da843d05ba336c1398c3b02fa14d401a86bd10520b5c7478ea31f5e0aa420b87b5044233346e784d709c60c1a139c535023e3a8a105c20b006906e60f48031006a06e4105c4e103420f0c16141b9808210e47ff843d03d2033c01885c9026a1af413d8829041633ac61d8cad19c605f40c3862303720bc47d7833103da0b042ed876b105e339a105c4391ffe10f42e481350d7a082c36e8c5f1a2e32d40be81b907a23ebc3b581ed1352176c3ed8d1a841710e47ff843d18e209cc0be83311a521a6465c8faf041607b42ed8d2a84f70ac45fb41ed847e009c05340cf83d200c40f684e103da11f401a827b05a21b1468480cf155d07a602086bd057604d40484031834201040f480350d7a02343108fff036a1674118854f04fa20e411983dd1dee0fcc28b82651c42427c1a1841500621d9c1e1829c84fb09b4263801c80e710f47488e7900aa1ed401990391f223db404787990e421c9410186250f4e1c743e6840500e6101c22c8d3484733a4420b8e7883d3115409dc1a1011b17c47544041811a04ec02041858522068209dc45503090236020847b011a2fdc17f8c0302aa0d72046c04108aa11e423d843d03d2061c21c80350d7a08e467c806f15460c5426781a104fa055415d8269041e0d7c21a84c3027602345b1427d8786336a11cc04108aa11ec21e81e905ba115421e86bd047201f4675830f04d2113211cc479006a001435e86c30472001c0378a97099e088c16a81a084730c3c0aa8269041e2edc0c68b7683d306146388c5f0dba1b0c61d815518e506160f481a081d72f145e386d91795010601a81350d7a0b3c171847d052e134c0c2853709c203ac35c82ad074e0e8c0d080a7213e01045e68bc70d822f2a020c019006a1af41078239026e255c0208aeb0d822ba20c2c2cf05c60a5c0c280eb88fa00d409a86bd0a6e138412d80ea830b11f401a8005026a1af415683a70746084c05381a100320034270818513863ebc13e820f0a9e04dc4ab80410bde0b120c2c1b3051a0b341b9813712ae0612171c2cf026a1af417182ad07520e9c10980a7006a068435e83fd105218b47d7909f05f60bfe6028c030d862fda17dc035034200142f78e211d0e3db474f42e385c60bbe0d085ef1d550b8e16781350d7a07b4116825b0766084426b8019001a068427184cb105203cc114815712ae0f8a16ec3c303410b3e09a86bd05760af4167816383da0f5c0b142d7800a39da16ac50302f50b3e35e8135057a0aec01a847d0a6e1384075c1a104f60b3c16886c501d63422168caad1a0e01bc60142cf8db60a6c3678c0a84f711f401a82c3059e1364360827a859f33443608cd2858b39ec0bd8798858701e454b806f17c90af602880170d690aee18781a6846b08d43d58c410db631e214bc231087a17042e2894b0c5a1af4270843d1f0611f401a81350a6e131c2698617008e12340ab8957034200640208183052e0a6456c42b78b3a07641198545092d0ace21483d4851b0dc40d9427d89c2134c0794263808a05f212bcbe7098a1b1c5f542398032003416240fd8282)))) (q (q (q (ReplayFast.packedGroup 6 0x11ec19240178d7a00140008ff906c605040ed80e3024e03641ba83310c2a18d400b817105da0c2c186801b18ee31a4612826f1799006e00d803714e630a40a88c4a806f18a43b588a50e261fdc4ad8a6f06c230c200dcc1b184201ec4ad401780020d8c0a081db01c6049c1ba801106621af40a780190456014412082ed002e006c53681891715006e00d8a7303122e3a00dc6290ed61c4c4ad8b8d031229ba00bcb99031229f2008c035034201340028011046e0f0c15187650e46006c0028f911cf5004602680430022005c01b85ef00a60914712405384f217bc00280010786014c73d80010d161af402c8bbf179a1b1c1fe8bc880b3000435e83c50b7a095c5f084d307da2f72029cbdb06f22f02026d09f0341010e00b803708fa068484f8043083e0bea021c1f10001004609a803700021af4008847d08f209ac31582ab06f220c419240118d7a017c0028001002e00dc09a804d00d2014c113822302ce162481082e105ca036401d82430722004425e84c904d618dc021804b0a86016409783e30341014e35e800500023fe402940698d7a017c09a80010c56249c1fe826b05c20c5423d8589044e068417d909f180a081403e405b82fa10f40ea806f177e2f343678bc680a304d4028404d809a1af400280011ff2005c08f805383420bec84f814317fd0136029846700021a0c345805b001213e43098545009a019c03c814a809b000402d85bd002e00dc0d0909f00a60bec0268c05061e14dc102805c80b7000400b803700a60b8402d8309061e0c540d0909f023e14dc2c682fb00da01a41c183e314ca065c3384069a13e0f0c5e78beb17c22f5c5f18bbf0ba206ec712405b80b61154000868b00a60b84039806880f3148403680a680e7170c7c08afd0972052a034c1a1213e016c00b803700020bec2628bff178e38841ba81bb17b1016e35e8001078a016a028c6bd00a1017e00086bd0b09016e22a8037055627e2029c0010d7a249c08f804c80a309a409980a6809b00dc00b81a105f6427c6008c050d9202da01bc01700021af43ff865b1aa6220407382530422400c0338019001a068401b86090d1a11542cf81490016083418f82fb213e144402d8be4801711541bf838307c608b40058956806f000435e87ff0cb600dc0be868b08aa16e411e8612806f1af40008d530ffe084403381a10cb6400c129801705f6427c5ea8bc705162f92013c43d03c5006e7c880b31c2d005e0ba80348003005c000830b0d7a069c0148034800300040138035026a005c35e80670036074c018823f00a200dc0b2403184b6084415e401b825a035a000c0350002005c35e81a1078600c4026805300be11f426b882909c6132c0b1801b050608a428286151d9a0e240ab80c3011a335454b8d3519b1017e01a81a1078600c40268005017e333407085ef00e5013601a8001002e1af402988f9009a1702029c16508fa01e466886d3199d00c60298005006a068400b81ff006208e41e1862102f617bc3108001002e1af42e08c3b106223e40e780ff03a5014e00280350342005c0ff803104720004026c25902e900c612580ac804f00d423c801708f60594096822708aa001c0028239006a005c23d8165034207fc1e186bd11f217c46758ce30b5e02b2000c6bd004e00040ac826108f600c2000c0270d7a056413080010063077c59e8b430db22cfa000c537000210f40008087004e09840ac81350d7a00c403481a1030e0a1c576829315fd00c635e802702b2005c0e9823509a613840e480f103be009c13081590d7a099c5a186c11689000604386bd004e09840ac8135002e014c00080f703a623e426984e10b82072419c80f11cca077c0644027809a11ec02f804d002e00d4043803102be027c013817303a6029426984e10c0e18c404581a108b602c411b8187046902c60d0801703a61af447c85c104620ca471383390e4e39943a58f228063017c35e8035026a005c01881d3062604340bb82e50485029602686bd00be00d40e984d3098e185c00b812d11f2021c09a80a502323e0c0c3843d0469029622590291b21022e0ae802103860bda018c1350061021e01a8135002e1af4043805105ca0b7c0ad4087802e1af40e988f902fe0954091823480bf14dc026c0bb02c6005c35e803500360592018c05100530b9416f817680370c4c14181770c0e0b9435b4017806a005c018801b0052013460386e11805013636b86db180100a60188be717d21b4c5f2401b802e00c40b28537002e11ec01881d30d7a04d4034847d01f6009c00082510342025c037823f0036003400c86af05be0b941738847000a046c84f843d0052061c13a81d513860134144827705a62652014c6bd0052112c1ee82010b16401c09b808a805300140d080ab02d216444de83e31c4e401c394854f0a5e39dc095819e802f00c435e81b3002e00d401481a100be021c23e80b50a560acc25f909f137a051c1bb837302ae20b4266905c810f017c01480170a6e086a02fc029006a00c435e83a90482017c4fc847b010e01f405280b100de0e52058c03117f61b4c5fc40a5837e2a9a043c031018e021c36f86d9180e01bc55840878062031c16886d5180201bc555407d855e33e202fc6bd0752090412780d921ea06840148135002e00d40d9803108fa11e415e805f00fa07dc00c800d0206) (ReplayFast.packedGroup 6 0x1c1c32587030016004c22a827f0412132c02380ab1dee3d6a009c3b9034200e400b81350486004c10e817c802704d41dc853d0486002c05c800f006a068404f8039002e1c1c002848500360694009801f045a025c21d8ef71d5226f401680930e521c3c0d090c503ea3a1a00fc3b904120c1c024401b8016098c0154017826a0ee429e8243001e00d40d08707001604b42a5809f003e02e400b824d05d201144b7858d213e01ac00c801b0071007e007803503420ee429e8707025a152c3258703001612bc35386a50a46184c843854901561154021801b801605f40228070802f005c1dc853d05d604d4121800f006a0684383812d013e152c3258703001600ec17b909f003200e40be827f01a2082480286170b02184a00cc28b05322f5200bc135077214f4121800f006a0684383812d013e152c381800b0996149413f803b05ee05f4021400f8a7a002c00283b900ce120420f80d7003a047c13684b7096200d421d800d0c96193c09688b1002208ec00b87031e8a006410983b5030210f400782f72146061c01c824680330ecc0fc40178772002c29e8481083e035c08f801d09620034136843b0c9e004411d80050c9622c401a812d099e10e425b801705ca16244bb8019014601fc21e8105070206840eb81290336017200cc0d70b1225dc00583b9087a068401c837f0706111c0be401780ce002c09a83b905d607e42c1803b12660bdc0c3812300720682008c1fb086d003638287070132196c10983b5200a0e3c08490750d29002e16b80350006002c6e787b509023a3a005cdcf0a8600d400181150f6a06847548e8f077a107c731811f1d46002400f8eaa80130074258853d0211000e75680018d7a000c0ef80091d46068400186bd000204d4349845502723c4c79d8f5f006a00b43378e6308b614d40a2824900ea37e439487270f1a1ebc3a5835908320c840a681a3062e3aac0af8dcf022210c424b802102fd00260d080090006141410a80010d7a04d4349845502721a4431581b30bde3aac0da816d02b22d0418086c70a2e2d12004c003026a00240ae81590a6e00ba004c0030d7a116c0d98b3e8007000400180350cde00b475486770be20682001c00100060dd4005825900120b1c80c80508013000c35e80d9001600041ba82590d161a0c2dd85b720fe002409a8035047a0a9c0c1809d138500260da8101015d000e006800b04b2002400b801103420f0c75583f300063a8a00bc0090896002c12c84550b8500260058259001a00440d0813500021a2c35e8009084e08dc020401188aa00d409a80010d7a1ffc6a980310052272c1f98008801b002c12c80010d161a0c35e81b50b3a125c22a83f3015d002e0008035002e002c00c800d070605d40268aeb15ca1b3c56c400d8016004400d800c80330044005800d0b3a08cc22a8001000a199c01f400d8002005c0d0803502ea427c029800d07060ad2006c001002e00d40ba81a1213e014c21e80a88017005c0d0803500021af4005817d02ea427c04481e7004d002e00880170342002c35e80011e7206d428b82790146071c0b681c5006a05d4026800d03ce0e0c0ab805d1f5202541e18191170500365708ae50dca1b7c56c815515cd002e0068017000a004401a81ef00021af402781b503da0064031806500161f8416f8025070600da005c59d1dee115434581b5000a012c0b684f901a6145c28f87190a8a274c01f81750015013e00b8035000205d484f804f00a70dec044400d8342000435e800d0cf2017c1cd865b0d1a18dc02986150502030c00b8011006a07bc198804f00b20e0c0a9843d00b601840ad82ed078630746d78c3c80c3000435e867900be0e6c140806505d20b940fb81790301016e06e808101aa074202cc001060203c4769808100ca029a029c0010d7a0dec1d4824101e1013e1f18383008710f401cc05300b20e82006c017000a004401a81ef00021af40da859d1dee07b400c800d00c601940d080390cce19a201cc2c9004b0bac0ad83a907c5005e0028011006a07bc00086bd0282005c1e2837f06da010c0da859d08aa016c243804f00c200940f681a10032003404f803902ea04dc26a800a804b0044000801706da010c00281b500b6121c22a859d009e1a2c341861300c216f40a086bd1e72176c087854d043e009407640618282142c05184311379016e0088043002e00042de868b0b3a0db41bf805b00c2142c19b81c70a8605047d480f080c306d40a081ef00021af40f68f390bb605b40698957215e153202dc1410032003404f81370f15010e0be80179062005a00dc00508aa000434582b7006d005e0a080110d7a005c00d80430082016c24b859d08aa09f441c823280b70044020803503de000435e867900be1a341358161132a198400380a1038a08cc1c281a1035e04b416d81cb00b5010e00d80050022000435e865b0d1a010c01b405985360772029cbc717760a4c5df404382da26f200dc0170282004401a80010d7a181c31a86370c561a2c1c2801b0082211c138822502de006404281f70a6e071403f8081004d01061178c4118ee1b84639401b828207bc4ab80610032003407a4017937a1af400083630282001400881db006e017c00b862b0082122200bc0010022001435e83630282076c01b80e303de006c00b826a806f125c33384488037)) (q (ReplayFast.packedGroup 5 0x7c382812d005205dc0ba806505d207ac17b803b0a0a006400a828b005600940cd819518be1db45b14025804a2a8c0cc8a468057133c2718327087208b2012c10702b20e0c53c4015992e06640cd8014803306c41dd83bd0782030c14c8293005606640cd802f003200940838a6a80330a4c0d883bb077a0f0406187ef039a00c415f8019020e29fa018c0010ed61dc440a87d10d421a7c2f685cb0bfe17ec2ab8c9e805f2c740838a888057000464e8c13192a1fbc2e5865518f9007e005800701de004c0d083bd0a7a030c374801f00560a64149802f1932304c7a987ef18f900be00580c30336005c60b8a6b1ea6037c606402b8016030c00f83bd004e066c00b802b05163af45418f5301be31fa015c0c318de29e47a980df183d009e1de8d1d192e3d4c1458cb50fde317a00fc01f0fde00940138199192e0a2c62f4027962e0a2c57f402585320a4c57681991825007e1de801f052600647a98c9903322c6200fc01f1ea632d40cc8b22803f2dcc0cc8d1c803331f40cc8b06800f004c0d083b90a7a001c382800f0766006c05181990326006400580250142041c0f98fa88033028c565829b1569003e0d083bd0a7a0ee400740178706398a003c01303420ef429e83b9000e003e00b819907c6398c1c18039052a0062003c013006a003c0d083bd0a7a0ee400280a3004e007c0c7818b0382138c13f822d087a10e400390c500560a6c72c80c515c100ae62f810516c5009e0518013006a003c0d083b90a7a00140cc8193004a138c13f822d087a10e400390c5004e2e540828aca804f0ef414d8e59156a0e0c5bf40258336064c0134013806a0684009810d077214f438183b30e0e002c1e083bd003606640c9819b0142028c012802794b60a6c52740258002030c7d484db03e6072c0838ac315760c6c567401b8036007e00f829b0043028c5d7401f81462e1a00dc00b0772063c0c581c11f5201940f9810715c20a6c5b140138a7a0ee438180350342004c1da80290106064c00bc01705360a4c5e94017992e0a3c5fb4013806a068429e800b026a090c009828b052a0a6400c8c97013e05dc0cc819b03d6005658b81071505004e00b8135077214f4121800f006a06841de87070c961c0c005801302ee05d403282e903d6011417b802b00ee166405e86a50a46184c14f8015045a10ec81481cf039a3b341c38e6704c2056400d4015801605d417b81a1077a001420a847901563b3402b80151be604c4733826100370a1457f401582ea07fc1dc81c9030e0e240a0801500aa3a3a009c0170a7a0ee4383864b0e06002c00984af0d4a033430981ad03f9004e00b853d0772) (ReplayFast.packedGroup 4 0x1ca43928203040e189415c82cd0f1a1c74731845b0d2e008400c811306320c743858016800f001c12f4005800a1c62010c0071bbd00060008794803f001c716401b800e0d6200cc00706b5005e0008672802b001c1514013800e04d4088819d02be029c10c8098801f00d4007800100263b6c7564013800a389c39287a10e42105420f80131cee389c39287a10e3a41cc1f8848f0a9e000409a8ead1d1e3a8c3da8dcf023a085c16580910379004e00287a71cee3a3c83983f10f6a015401184590c4a15440f0400f9cc6001c01a8e270e521da40d0875f1d55002e7c887250f421c7401684170d2e023c3ea80f90f31001e0008ead0a7a002c06183b903420ef400381210c9e1c1c0098293002a003c1828017033632647a98c7c802f2a147a98a7e802b002c0d0801305360a6429e83b9000e193c3838121077a030c00a80190332064c00f801b1476005c0ea401b860a3d4c00d401f8146297200dc0a314a5006600a800b02420b7c1de80c300362a941828f531519005616f83bd0016030c0cd818f00360c140518bb11ea62e82009c00b000e048429e8013002a066c0c78020802b2a8c0c980a314b5004e29e83b9000e193c383800b024206841de80c3001e009c182819b151e3d4c5554007801600d40d083b90a7a04d4009800701de))) (q (q (ReplayFast.packedGroup 3 0x54037800680030f7c2d381171d56405c2c9845f036e1ec42e984f30a1e141c00f8000801f068400b880b0e4e1d2c001853d00163a3c08f80d7083e019c16b824b02160304755848f001240c422d843b0022193c00984ee80170b5c01081a1002e169c20b803d00063884751880b04961ed481c87290e4a1c346e786250f1a1c74005869705720b341658113042a398c00784ab003210e409f866f01ca3aac0de864480430b5c20b801708b2068402a880b04961ed481c87210e4a1c3431287a70f4215440f08022802f068411b8ea900060b5c2408e8f0f6a373c0d08f6d1c4200b413f84151f22023c3cc90390016) (ReplayFast.packedGroup 2 0x40049031054a398c22d843b0022193c00984ef000e16a400d8019062e0ae40c381d701360c2c0068004800f005c16b80330342202c39287a100163a3c20f80030a7a092c390872b0e5214bc3f187270e96035c2ba811f1d46003c2a98551000240c421d80110c9e019c004845b002613bc24783ef0ed2)) (q (ReplayFast.packedGroup 1 0x5c2d3800b05ae0684405824b1d1e000c39487210e4e1cac033841f01ae007408f853d0a5e1f8c3c6874b0aea12dc2588ea3001e153c84c85530aa2) (ReplayFast.packedGroup 0 0x6a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25923 : (runProg 6 (evenMask 217) (s25923,get4 s25923 0) p25923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h38 h46 h52 h70 h72 h80 h85 h104 h108 h110 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6657 u46 46) u52 52) u110 110) u116 116)
  have u89 := (R (R (R (R Z6658 u46 46) u52 52) u110 110) u116 116)
  have u59 := (R (R (R (R Z6659 u46 46) u52 52) u110 110) u116 116)
  have u123 := (R (R (R (R Z6660 u46 46) u52 52) u110 110) u116 116)
  have u6 := (R (R (R (R (R Z7023 u46 46) u52 52) u70 70) u110 110) u116 116)
  have u21 := (R (R (R (R (R Z7619 u46 46) u52 52) u85 85) u110 110) u116 116)
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s25923 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z992,Z4674,Z992,Z992⟩,⟨Z1773,(R Z5412 u120 120),Z1773,Z1773⟩,⟨(R u57 Z2924 57),(R (R Z7388 u52 52) u116 116),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u72 Z184 72),Z4162,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1197 u85 85),Z4969,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u57 Z2067 57),Z5522,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3188,Z7761,Z3188,Z3188⟩⟩,⟨⟨(R u27 Z531 27),Z4358,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1404 27),Z5099,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2322 101),Z5778,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3313⟩,⟨⟨(R Z773 u80 80),Z4528,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1545,Z5194,Z1545,Z1545⟩,⟨Z2633,(R (R Z6880 u52 52) u116 116),Z2633,Z2633⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3951,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1039 u116 116),(R Z4710 u120 120),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u104 Z1851 104),Z5440,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2952 57),(R (R (R (R Z7553 u46 46) u52 52) u110 110) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u72 Z332 72),Z4210,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1225 u8 8),Z5020,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2157 108),(R Z5581 u120 120),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R Z3236 u59 59),(R (R Z7793 u52 52) u116 116),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨(R u108 Z607 108),Z4412,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1470 u25 25),Z5116,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2421,(R Z5849 u120 120),Z2421,Z2421⟩,Z3372⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4562,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u27 Z1572 27),Z5240,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 Z2734 101),(R (R (R (R Z7159 u46 46) u52 52) u110 110) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4096,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R u6 Z1103 6) 21),Z4909,(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R u101 Z1895 101),Z5463,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z3052,(R (R Z7656 u52 52) u116 116),Z3052,Z3052⟩⟩,⟨⟨(R Z455 u89 89),Z4264,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R Z1329 u25 25),Z5063,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u108 Z2252 108),(R Z5689 u120 120),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3266⟩,⟨⟨Z671,Z4450,Z671,Z671⟩,⟨Z1508,Z5145,Z1508,Z1508⟩,⟨(R u57 Z2490 57),Z6755,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3441⟩,⟨⟨Z910,Z4598,Z910,Z910⟩,⟨(R u16 Z1623 16),Z5317,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2801 u120 120),Z7246,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4128,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4941,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u37 Z1973 37),Z5491,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z3138 121),(R (R Z7718 u46 46) u110 110),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z498,Z4308,Z498,Z498⟩,⟨(R u91 Z1380 91),Z5081,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2268 108),Z5737,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3282⟩,⟨⟨(R u16 Z726 16),Z4490,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1529,Z5172,Z1529,Z1529⟩,⟨Z2584,(R (R Z6842 u46 46) u110 110),Z2584,Z2584⟩,Z3536⟩,⟨⟨Z936,Z4640,Z936,Z936⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5367,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2854 u120 120),(R (R Z7337 u46 46) u110 110),(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1010,Z4682,Z1010,Z1010⟩,⟨Z1791,Z5416,Z1791,Z1791⟩,⟨(R u121 Z2932 121),(R (R Z7506 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4172,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1202,Z4978,Z1202,Z1202⟩,⟨(R u121 Z2100 121),Z5545,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3199,(R (R Z7765 u52 52) u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u91 Z550 91),Z4366,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1424 91),Z5103,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2388,(R Z5785 u120 120),Z2388,Z2388⟩,Z3317⟩,⟨⟨(R u16 Z778 16),(R Z4538 u120 120),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1549,(R Z5204 u120 120),Z1549,Z1549⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R Z7091 u52 52) u116 116),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4062,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4718 u120 120),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u108 Z1859 108),Z5445,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2956 57),(R (R Z7562 u52 52) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u72 Z385 72),Z4218,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1232,Z5041,Z1232,Z1232⟩,⟨Z2170,Z5598,Z2170,Z2170⟩,⟨Z3246,(R (R (R (R Z7837 u46 46) u52 52) u110 110) u116 116),Z3246,Z3246⟩⟩,⟨⟨Z621,Z4424,Z621,Z621⟩,⟨(R (R Z1495 u85 85) u89 89),Z5127,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2430,(R Z5858 u120 120),Z2430,Z2430⟩,Z3378⟩,⟨⟨(R u65 Z859 65),Z4570,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1586 91),Z5270,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2764,(R (R Z7168 u52 52) u116 116),Z2764,Z2764⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4104,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u6 Z1109 6),Z4918,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u101 Z1899 101),Z5473,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R Z7675 u46 46) u110 110),(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R (R Z3077 u44 44) u52 52) u59 59)⟩⟩,⟨⟨Z472,Z4274,Z472,Z472⟩,⟨Z1345,Z5067,Z1345,Z1345⟩,⟨(R u108 Z2256 108),Z5711,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3270⟩,⟨⟨(R u6 Z679 6),Z4460,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1512,(R Z5153 u120 120),Z1512,Z1512⟩,⟨(R u121 Z2525 121),Z6768,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3470⟩,⟨⟨Z920,Z4612,Z920,Z920⟩,⟨Z1636,Z5324,Z1636,Z1636⟩,⟨Z2806,(R (R Z7261 u52 52) u116 116),Z2806,Z2806⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4136,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1152 21),Z4950,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5498,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u121 Z3149 121),(R (R Z7728 u52 52) u116 116),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z503,Z4320,Z503,Z503⟩,⟨(R u91 Z1390 91),Z5086,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2272 108),(R Z5747 u120 120),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3291⟩,⟨⟨(R u16 Z732 16),Z4504,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1533,Z5177,Z1533,Z1533⟩,⟨(R Z2588 u116 116),(R (R Z6852 u52 52) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3550⟩,⟨⟨(R u27 Z954 27),Z4648,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5371,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2858,(R (R Z7347 u46 46) u110 110),Z2858,Z2858⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1014 u52 52),Z4690,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1814,Z5421,Z1814,Z1814⟩,⟨(R u121 Z2942 121),(R (R Z7518 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z4180,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨Z1208,Z5002,Z1208,Z1208⟩,⟨Z2126,Z5549,Z2126,Z2126⟩,⟨(R Z3207 u110 110),(R (R Z7784 u46 46) u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z565,Z4378,Z565,Z565⟩,⟨(R u91 Z1428 91),Z5107,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2401,Z5800,Z2401,Z2401⟩,Z3331⟩,⟨⟨(R u16 Z784 16),Z4546,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u27 Z1554 27),Z5214,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2700,Z7123,Z2700,Z2700⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4078,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,Z4726,Z1095,Z1095⟩,⟨(R u37 Z1885 37),Z5451,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2976 121),Z7640,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R u72 (R Z400 u70 70) 72) u80 80),Z4234,(R (R u72 (R Z400 u70 70) 72) u80 80),(R (R u72 (R Z400 u70 70) 72) u80 80)⟩,⟨(R u72 Z1239 72),Z5054,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u108 Z2198 108),(R Z5613 u120 120),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3257,(R (R Z7843 u52 52) u116 116),Z3257,Z3257⟩⟩,⟨⟨Z647,Z4432,Z647,Z647⟩,⟨Z1500,(R Z5134 u120 120),Z1500,Z1500⟩,⟨Z2434,(R Z5871 u120 120),Z2434,Z2434⟩,Z3385⟩,⟨⟨Z883,Z4578,Z883,Z883⟩,⟨(R u91 Z1596 91),Z5295,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2776 u38 38),(R (R Z7209 u46 46) u110 110),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4112,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u6 Z1115 6),Z4922,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u101 Z1904 101),Z5480,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R (R Z3100 u116 116) u123 123),(R (R Z7682 u52 52) u116 116),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨Z481,Z4286,Z481,Z481⟩,⟨Z1352,Z5072,Z1352,Z1352⟩,⟨(R u108 Z2260 108),Z5715,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3274⟩,⟨⟨(R u6 Z688 6),Z4468,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1518,(R Z5161 u120 120),Z1518,Z1518⟩,⟨Z2547,Z6776,Z2547,Z2547⟩,Z3508⟩,⟨⟨Z927,Z4620,Z927,Z927⟩,⟨Z1650,Z5330,Z1650,Z1650⟩,⟨Z2824,(R (R Z7280 u46 46) u110 110),Z2824,Z2824⟩,Z3780⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4144,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1164 21),Z4955,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1997 101),(R Z5504 u120 120),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z3173,(R (R Z7737 u52 52) u116 116),Z3173,Z3173⟩⟩,⟨⟨Z508,Z4328,Z508,Z508⟩,⟨(R u27 Z1396 27),Z5091,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2276,Z5751,Z2276,Z2276⟩,Z3297⟩,⟨⟨Z761,Z4512,Z761,Z761⟩,⟨Z1537,Z5182,Z1537,Z1537⟩,⟨Z2592,(R (R (R (R Z6870 u46 46) u52 52) u110 110) u116 116),Z2592,Z2592⟩,Z3568⟩,⟨⟨(R u91 Z971 91),(R Z4658 u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1735 u38 38),Z5379,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2874,(R (R Z7358 u52 52) u116 116),Z2874,Z2874⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1029,Z4698,Z1029,Z1029⟩,⟨(R u104 Z1845 104),Z5429,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2948 57),(R (R Z7527 u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4188,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1216,Z5010,Z1216,Z1216⟩,⟨(R Z2142 u46 46),Z5569,(R Z2142 u46 46),(R Z2142 u46 46)⟩,⟨Z3211,Z7788,Z3211,Z3211⟩⟩,⟨⟨(R u108 Z595 108),Z4390,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u21 Z1449 21),Z5112,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2414,Z5841,Z2414,Z2414⟩,Z3351⟩,⟨⟨(R u16 Z793 16),Z4554,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u27 Z1565 27),Z5221,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 Z2714 37),Z7136,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3619⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4086,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u21 Z1099 21),Z4904,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1891 101),Z5457,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2980 121),(R (R Z7648 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4248,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,Z5059,Z1307,Z1307⟩,⟨Z2207,(R Z5648 u120 120),Z2207,Z2207⟩,⟨(R Z3262 u123 123),(R (R Z7849 u52 52) u116 116),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z666,Z4442,Z666,Z666⟩,⟨Z1504,Z5138,Z1504,Z1504⟩,⟨(R u108 Z2467 108),(R (R Z6744 u52 52) u116 116),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3417⟩,⟨⟨Z898,Z4588,Z898,Z898⟩,⟨Z1606,Z5312,Z1606,Z1606⟩,⟨Z2788,Z7235,Z2788,Z2788⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4120,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1139,Z4930,Z1139,Z1139⟩,⟨(R u37 Z1969 37),Z5486,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z3118 57),(R (R Z7693 u52 52) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z491,(R Z4300 u120 120),Z491,Z491⟩,⟨(R Z1356 u89 89),Z5077,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u108 Z2264 108),(R Z5728 u120 120),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3278⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u110 110),Z4476,(R (R (R Z721 u70 70) u80 80) u110 110),(R (R (R Z721 u70 70) u80 80) u110 110)⟩,⟨Z1524,Z5165,Z1524,Z1524⟩,⟨(R Z2565 u52 52),(R (R Z6825 u52 52) u116 116),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3517⟩,⟨⟨Z932,Z4630,Z932,Z932⟩,⟨(R Z1656 u80 80),(R Z5348 u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2847,(R (R Z7288 u52 52) u116 116),Z2847,Z2847⟩,Z3810⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4152,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1193,(R Z4962 u120 120),Z1193,Z1193⟩,⟨(R u104 (R u72 Z2050 72) 104),Z5508,(R u104 (R u72 Z2050 72) 104),(R u104 (R u72 Z2050 72) 104)⟩,⟨(R Z3182 u46 46),(R (R Z7756 u46 46) u110 110),(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨Z512,Z4346,Z512,Z512⟩,⟨(R u27 Z1400 27),Z5095,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2313 101),(R Z5770 u120 120),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3306⟩,⟨⟨Z768,Z4520,Z768,Z768⟩,⟨Z1541,Z5190,Z1541,Z1541⟩,⟨(R (R Z2616 u52 52) u59 59),(R (R Z6874 u52 52) u116 116),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩,Z3574⟩,⟨⟨(R u91 Z980 91),Z4666,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1761,Z5400,Z1761,Z1761⟩,⟨(R (R Z2885 u40 40) u52 52),(R (R (R (R Z7384 u46 46) u52 52) u110 110) u116 116),(R (R Z2885 u40 40) u52 52),(R (R Z2885 u40 40) u52 52)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z995,Z4676,Z995,Z995⟩,⟨Z1787,(R Z5413 u120 120),Z1787,Z1787⟩,⟨(R u57 Z2926 57),(R (R Z7393 u52 52) u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u72 Z185 72),Z4164,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1198 u85 85),(R Z4975 u120 120),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u57 Z2070 57),Z5532,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z3193,Z7762,Z3193,Z3193⟩⟩,⟨⟨(R u91 Z541 91),Z4360,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1421 91),Z5100,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2325 u110 110),(R Z5779 u120 120),(R Z2325 u110 110),(R Z2325 u110 110)⟩,(R Z3314 u120 120)⟩,⟨⟨(R Z774 u80 80),Z4530,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1546,Z5197,Z1546,Z1546⟩,⟨Z2636,(R (R Z7049 u52 52) u116 116),Z2636,Z2636⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4052,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1040 u116 116),(R Z4712 u120 120),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u108 Z1853 108),Z5441,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2953 57),(R (R Z7554 u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u72 Z334 72),Z4212,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1227 u8 8),(R Z5038 u120 120),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2158 108),Z5584,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z3239,(R (R (R (R Z7833 u46 46) u52 52) u110 110) u116 116),Z3239,Z3239⟩⟩,⟨⟨(R u108 Z611 108),Z4414,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1476,(R Z5123 u120 120),Z1476,Z1476⟩,⟨Z2424,Z5850,Z2424,Z2424⟩,Z3373⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4564,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u91 Z1580 91),Z5258,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2738 101),(R (R Z7162 u46 46) u110 110),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4098,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 (R u6 Z1105 6) 21),Z4910,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u101 Z1896 101),(R Z5469 u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u59 59),Z7658,(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R (R Z3073 u44 44) u52 52) u59 59)⟩⟩,⟨⟨Z459,Z4266,Z459,Z459⟩,⟨(R Z1330 u25 25),Z5064,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u108 Z2253 108),Z5708,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3267⟩,⟨⟨(R u16 Z672 16),(R Z4454 u120 120),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1509,Z5146,Z1509,Z1509⟩,⟨(R u57 Z2497 57),(R (R Z6758 u46 46) u110 110),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3443⟩,⟨⟨Z911,(R Z4606 u120 120),Z911,Z911⟩,⟨(R u16 Z1626 16),Z5318,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2802 u120 120),(R (R Z7251 u46 46) u110 110),(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4130,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1147 u70 70),Z4945,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u37 Z1974 37),Z5493,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z3142 121),(R (R (R (R Z7719 u46 46) u52 52) u110 110) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z499,Z4310,Z499,Z499⟩,⟨(R u91 Z1381 91),Z5082,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2269 108),(R Z5739 u120 120),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3283⟩,⟨⟨(R u16 Z728 16),Z4496,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1530,(R Z5174 u120 120),Z1530,Z1530⟩,⟨Z2585,(R (R Z6844 u52 52) u116 116),Z2585,Z2585⟩,Z3545⟩,⟨⟨(R u27 Z938 27),Z4642,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5368,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2855 u120 120),Z7338,(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3875,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1011 u52 52),Z4684,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1799,Z5417,Z1799,Z1799⟩,⟨(R u121 Z2933 121),Z7509,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4174 u120 120),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1203,Z4980,Z1203,Z1203⟩,⟨(R u121 Z2106 121),Z5546,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3202,Z7766,Z3202,Z3202⟩⟩,⟨⟨(R u91 Z554 91),Z4368,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1425 91),Z5104,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2389,Z5786,Z2389,Z2389⟩,Z3321⟩,⟨⟨(R u16 Z780 16),(R Z4540 u120 120),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1550,Z5209,Z1550,Z1550⟩,⟨(R (R Z2644 u116 116) u123 123),Z7094,(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4064,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4720 u120 120),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5446,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u121 Z2973 121),(R (R Z7563 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4222,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u72 Z1233 72),(R Z5051 u120 120),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R (R Z2193 u44 44) u59 59),Z5599,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨Z3247,(R (R (R (R Z7838 u46 46) u52 52) u110 110) u116 116),Z3247,Z3247⟩⟩,⟨⟨(R Z640 u5 5),Z4426,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1496 u89 89),Z5129,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2431,(R Z5864 u120 120),Z2431,Z2431⟩,Z3380⟩,⟨⟨(R u65 Z866 65),Z4572,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1590 91),(R Z5273 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2766,(R (R Z7169 u52 52) u116 116),Z2766,Z2766⟩,Z3645⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4106 u120 120),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u6 Z1111 6),Z4919,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u101 Z1901 101),Z5475,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u108 Z3090 108),(R (R Z7676 u46 46) u110 110),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z475,Z4276,Z475,Z475⟩,⟨Z1347,(R Z5069 u120 120),Z1347,Z1347⟩,⟨(R u108 Z2257 108),Z5712,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3271⟩,⟨⟨(R u16 (R u6 Z682 6) 16),Z4462,(R u16 (R u6 Z682 6) 16),(R u16 (R u6 Z682 6) 16)⟩,⟨Z1513,Z5156,Z1513,Z1513⟩,⟨(R u121 Z2529 121),(R (R Z6773 u46 46) u110 110),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3472⟩,⟨⟨Z921,Z4614,Z921,Z921⟩,⟨Z1641,Z5325,Z1641,Z1641⟩,⟨Z2811,Z7263,Z2811,Z2811⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4138,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1158,Z4952,Z1158,Z1158⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5500,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u121 Z3150 121),(R (R Z7729 u52 52) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z504,Z4322,Z504,Z504⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5087,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2273 108),(R Z5748 u120 120),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3293⟩,⟨⟨(R u16 Z733 16),Z4506,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1534,(R Z5179 u120 120),Z1534,Z1534⟩,⟨(R Z2589 u116 116),Z6853,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3563⟩,⟨⟨(R u91 Z964 91),Z4650,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1712,Z5372,Z1712,Z1712⟩,⟨Z2861,Z7352,Z2861,Z2861⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1016,Z4692,Z1016,Z1016⟩,⟨Z1817,Z5424,Z1817,Z1817⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7519,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),Z4182,(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨Z1210,Z5003,Z1210,Z1210⟩,⟨(R (R Z2138 u44 44) u46 46),Z5550,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R Z3208 u110 110),(R (R Z7785 u46 46) u110 110),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u16 Z570 16),Z4380,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1429 91),Z5108,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2406,(R Z5812 u120 120),Z2406,Z2406⟩,Z3337⟩,⟨⟨(R u16 Z787 16),Z4548,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u27 Z1558 27),Z5215,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 Z2703 37),(R (R Z7124 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4080,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1096 21),Z4728,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5452,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u121 Z2977 121),Z7643,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4238 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u72 Z1241 72),Z5056,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u108 Z2201 108),Z5616,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R Z3258 u123 123),(R (R Z7844 u52 52) u116 116),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z656,Z4434,Z656,Z656⟩,⟨Z1501,Z5135,Z1501,Z1501⟩,⟨Z2435,Z5872,Z2435,Z2435⟩,Z3386⟩,⟨⟨Z887,Z4580,Z887,Z887⟩,⟨(R u91 Z1597 91),Z5305,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2777 u38 38),(R (R Z7232 u46 46) u110 110),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4114,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1132,Z4924,Z1132,Z1132⟩,⟨(R u104 (R u101 Z1932 101) 104),Z5481,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨Z3105,(R (R Z7683 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z485,Z4290,Z485,Z485⟩,⟨Z1353,Z5073,Z1353,Z1353⟩,⟨(R u108 Z2261 108),Z5716,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3275⟩,⟨⟨Z703,Z4470,Z703,Z703⟩,⟨Z1519,Z5162,Z1519,Z1519⟩,⟨Z2558,Z6796,Z2558,Z2558⟩,Z3509⟩,⟨⟨Z929,Z4622,Z929,Z929⟩,⟨(R Z1653 u80 80),Z5333,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2827,(R (R Z7282 u46 46) u110 110),Z2827,Z2827⟩,Z3784⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4146,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1167,Z4957,Z1167,Z1167⟩,⟨(R u101 Z1998 101),(R Z5505 u120 120),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z3179 u46 46),Z7739,(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨Z509,Z4332,Z509,Z509⟩,⟨(R u27 Z1397 27),Z5092,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2287 37),Z5752,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3300⟩,⟨⟨Z764,Z4514,Z764,Z764⟩,⟨Z1538,(R Z5187 u120 120),Z1538,Z1538⟩,⟨(R Z2593 u116 116),(R (R Z6871 u46 46) u110 110),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3569⟩,⟨⟨(R u91 Z973 91),(R Z4660 u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1737 u38 38),Z5380,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2880 u40 40) u52 52),Z7365,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1036,Z4700,Z1036,Z1036⟩,⟨(R u108 Z1846 108),Z5431,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2949 57),(R (R Z7533 u46 46) u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4190,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1219,Z5011,Z1219,Z1219⟩,⟨(R (R Z2143 u44 44) u46 46),Z5570,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨Z3219,Z7789,Z3219,Z3219⟩⟩,⟨⟨(R u108 Z600 108),Z4398,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u21 Z1455 21),Z5113,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2416,(R Z5843 u120 120),Z2416,Z2416⟩,Z3352⟩,⟨⟨(R u16 Z796 16),Z4556,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u27 Z1566 27),Z5224,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7139 u46 46) u110 110),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4090,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1100 21),Z4905,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1892 101),(R Z5460 u120 120),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2981 121),Z7649,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4250,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1319,Z5060,Z1319,Z1319⟩,⟨(R Z2222 u123 123),Z5653,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R Z3263 u123 123),(R (R Z7850 u52 52) u116 116),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z668,Z4444,Z668,Z668⟩,⟨Z1505,Z5139,Z1505,Z1505⟩,⟨(R u104 Z2469 104),Z6747,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3432⟩,⟨⟨Z901,Z4590,Z901,Z901⟩,⟨(R u16 Z1614 16),Z5313,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2796,Z7236,Z2796,Z2796⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4122,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1142 u70 70) u85 85),(R Z4933 u120 120),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u37 Z1970 37),Z5487,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z3132 121),Z7694,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z492,Z4302,Z492,Z492⟩,⟨(R Z1357 u89 89),Z5078,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u108 Z2265 108),(R Z5734 u120 120),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3279⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z4482,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1526,(R Z5168 u120 120),Z1526,Z1526⟩,⟨Z2573,(R (R Z6833 u46 46) u110 110),Z2573,Z2573⟩,Z3519⟩,⟨⟨Z933,(R Z4634 u120 120),Z933,Z933⟩,⟨(R Z1657 u80 80),Z5363,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2850,(R (R Z7289 u52 52) u116 116),Z2850,Z2850⟩,Z3816⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4154,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1194,Z4964,Z1194,Z1194⟩,⟨(R u104 (R u72 Z2052 72) 104),Z5511,(R u104 (R u72 Z2052 72) 104),(R u104 (R u72 Z2052 72) 104)⟩,⟨(R Z3183 u46 46),(R (R Z7757 u46 46) u110 110),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u27 Z515 27),Z4348,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1401 27),Z5096,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2316 101),Z5771,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3309⟩,⟨⟨Z770,Z4522,Z770,Z770⟩,⟨Z1542,Z5191,Z1542,Z1542⟩,⟨(R (R Z2618 u52 52) u59 59),Z6875,(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩,Z3575⟩,⟨⟨(R u91 Z982 91),Z4668,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1762,Z5401,Z1762,Z1762⟩,⟨(R u57 Z2915 57),(R (R Z7385 u46 46) u110 110),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1001,(R Z4678 u120 120),Z1001,Z1001⟩,⟨Z1788,(R Z5414 u120 120),Z1788,Z1788⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7394 u52 52) u116 116),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R u72 Z186 72),Z4166,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1200 u85 85),Z4976,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u57 Z2074 57),Z5535,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z3195,(R (R Z7763 u52 52) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u91 Z544 91),Z4362,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1422 91),Z5101,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,(R Z5783 u120 120),Z2382,Z2382⟩,(R Z3315 u120 120)⟩,⟨⟨(R Z775 u80 80),Z4532,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1547,Z5198,Z1547,Z1547⟩,⟨Z2639,Z7056,Z2639,Z2639⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4054,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1041 u116 116),(R Z4714 u120 120),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5442,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u57 Z2954 57),(R (R Z7555 u46 46) u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u72 Z335 72),Z4214,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1229,Z5039,Z1229,Z1229⟩,⟨(R u108 Z2159 108),Z5587,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3240,(R (R Z7834 u46 46) u110 110),Z3240,Z3240⟩⟩,⟨⟨(R Z612 u80 80),Z4416,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1483,Z5125,Z1483,Z1483⟩,⟨Z2427,Z5851,Z2427,Z2427⟩,Z3375⟩,⟨⟨Z830,Z4566,Z830,Z830⟩,⟨(R u91 Z1584 91),Z5261,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2740 101),(R (R Z7163 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4100,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u6 Z1107 6),Z4914,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R u101 Z1897 101),Z5471,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R Z3074 u52 52) u59 59),(R (R Z7673 u46 46) u110 110),(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩,⟨⟨Z465,Z4270,Z465,Z465⟩,⟨(R Z1331 u25 25),Z5065,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u108 Z2254 108),Z5709,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3268⟩,⟨⟨(R u16 (R u6 Z673 6) 16),(R Z4456 u120 120),(R u16 (R u6 Z673 6) 16),(R u16 (R u6 Z673 6) 16)⟩,⟨Z1510,Z5147,Z1510,Z1510⟩,⟨(R u121 Z2516 121),Z6759,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3447⟩,⟨⟨Z914,(R Z4608 u120 120),Z914,Z914⟩,⟨Z1628,Z5320,Z1628,Z1628⟩,⟨(R Z2803 u120 120),(R (R Z7253 u52 52) u116 116),(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4132,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,(R Z4948 u120 120),Z1148,Z1148⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5496,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u121 Z3143 121),(R (R Z7723 u52 52) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z501,Z4312,Z501,Z501⟩,⟨(R u91 Z1387 91),(R Z5084 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2270 108),Z5741,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3284⟩,⟨⟨(R u16 Z729 16),(R Z4498 u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1531,Z5175,Z1531,Z1531⟩,⟨Z2586,Z6847,Z2586,Z2586⟩,Z3546⟩,⟨⟨(R u27 Z941 27),Z4644,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5369 u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2856 u120 120),(R (R Z7339 u52 52) u116 116),(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1012 u52 52),Z4686,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1812,Z5418,Z1812,Z1812⟩,⟨(R u121 Z2939 121),Z7513,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R Z4176 u120 120),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨Z1205,Z4984,Z1205,Z1205⟩,⟨Z2112,(R Z5547 u120 120),Z2112,Z2112⟩,⟨(R Z3205 u110 110),(R (R Z7782 u46 46) u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u91 Z557 91),Z4370,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1426 91),Z5105,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2392,Z5787,Z2392,Z2392⟩,Z3322⟩,⟨⟨(R u16 Z781 16),Z4542,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1551,Z5210,Z1551,Z1551⟩,⟨(R (R Z2645 u116 116) u123 123),Z7113,(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩,Z3603⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4070,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4722,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1879 37),Z5448,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2974 121),Z7565,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z4226,(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨(R u72 Z1235 72),(R Z5052 u120 120),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R (R Z2194 u44 44) u59 59),(R Z5604 u120 120),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨Z3251,(R (R (R (R Z7839 u46 46) u52 52) u110 110) u116 116),Z3251,Z3251⟩⟩,⟨⟨(R Z643 u5 5),Z4428,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R (R Z1498 u85 85) u89 89),Z5131,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2432,(R Z5869 u120 120),Z2432,Z2432⟩,Z3382⟩,⟨⟨(R u65 Z872 65),(R Z4574 u120 120),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1591 91),Z5276,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2768,(R (R Z7182 u46 46) u110 110),Z2768,Z2768⟩,Z3661⟩⟩,⟨⟨⟨Z88,(R Z4108 u120 120),Z88,Z88⟩,⟨(R u6 Z1112 6),Z4920,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u101 Z1902 101),Z5478,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u108 Z3094 108),(R (R Z7678 u52 52) u116 116),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z478,Z4280,Z478,Z478⟩,⟨Z1350,Z5070,Z1350,Z1350⟩,⟨(R u108 Z2258 108),(R Z5713 u120 120),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3272⟩,⟨⟨(R u16 Z683 16),Z4464,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1515,Z5158,Z1515,Z1515⟩,⟨Z2537,Z6774,Z2537,Z2537⟩,Z3491⟩,⟨⟨Z922,Z4616,Z922,Z922⟩,⟨Z1645,Z5326,Z1645,Z1645⟩,⟨Z2813,(R (R Z7278 u46 46) u110 110),Z2813,Z2813⟩,Z3775⟩⟩,⟨⟨⟨Z141,Z4140,Z141,Z141⟩,⟨(R u21 Z1160 21),Z4953,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1995 101),Z5501,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z3155,Z7731,Z3155,Z3155⟩⟩,⟨⟨Z506,Z4324,Z506,Z506⟩,⟨Z1394,Z5088,Z1394,Z1394⟩,⟨(R u108 Z2274 108),(R Z5749 u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3294⟩,⟨⟨Z735,Z4508,Z735,Z735⟩,⟨Z1535,Z5180,Z1535,Z1535⟩,⟨(R Z2590 u116 116),Z6854,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3564⟩,⟨⟨(R u91 Z967 91),Z4652,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1726,Z5375,Z1726,Z1726⟩,⟨Z2863,(R (R Z7356 u46 46) u110 110),Z2863,Z2863⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1018,(R Z4694 u120 120),Z1018,Z1018⟩,⟨Z1818,(R Z5427 u120 120),Z1818,Z1818⟩,⟨Z2946,Z7521,Z2946,Z2946⟩⟩,⟨⟨Z300,Z4184,Z300,Z300⟩,⟨Z1212,Z5005,Z1212,Z1212⟩,⟨(R (R Z2140 u44 44) u46 46),Z5567,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R Z3209 u110 110),(R (R Z7786 u46 46) u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u16 Z576 16),Z4384,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1430 91),Z5109,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2407,(R Z5819 u120 120),Z2407,Z2407⟩,Z3339⟩,⟨⟨(R u16 Z789 16),Z4550,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u27 Z1560 27),(R Z5218 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2708 37),Z7127,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3616⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4082,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u21 Z1097 21),Z4730,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1889 101),Z5453,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2978 121),(R (R Z7646 u46 46) u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4242,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u72 Z1244 72),Z5057,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u108 Z2203 108),(R Z5634 u120 120),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R Z3259 u123 123),(R (R Z7845 u52 52) u116 116),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z660,Z4436,Z660,Z660⟩,⟨Z1502,Z5136,Z1502,Z1502⟩,⟨(R u16 Z2445 16),Z6731,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3403⟩,⟨⟨Z894,Z4584,Z894,Z894⟩,⟨(R u91 Z1598 91),(R Z5308 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2778 u38 38),Z7233,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4116,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1134,Z4926,Z1134,Z1134⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5482,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u57 Z3106 57),(R (R Z7684 u52 52) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z486,Z4292,Z486,Z486⟩,⟨(R Z1354 u89 89),Z5074,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u108 Z2262 108),(R Z5721 u120 120),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3276⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4472,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1520,Z5163,Z1520,Z1520⟩,⟨Z2560,(R (R Z6802 u52 52) u116 116),Z2560,Z2560⟩,Z3510⟩,⟨⟨Z930,Z4624,Z930,Z930⟩,⟨Z1654,(R Z5336 u120 120),Z1654,Z1654⟩,⟨Z2829,(R (R Z7283 u52 52) u116 116),Z2829,Z2829⟩,Z3786⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4148,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1173,Z4959,Z1173,Z1173⟩,⟨(R u101 Z1999 101),Z5506,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z3180,(R (R Z7754 u46 46) u110 110),Z3180,Z3180⟩⟩,⟨⟨Z510,Z4342,Z510,Z510⟩,⟨(R u27 Z1398 27),Z5093,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2290 37),Z5760,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3302⟩,⟨⟨Z765,Z4516,Z765,Z765⟩,⟨Z1539,(R Z5188 u120 120),Z1539,Z1539⟩,⟨Z2594,(R (R Z6872 u46 46) u110 110),Z2594,Z2594⟩,Z3570⟩,⟨⟨(R u91 Z977 91),Z4662,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1759,Z5381,Z1759,Z1759⟩,⟨(R Z2881 u52 52),(R (R Z7366 u52 52) u116 116),(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1037 u116 116),Z4704,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1848,Z5432,Z1848,Z1848⟩,⟨(R u57 Z2950 57),Z7536,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4194,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1222 u8 8),Z5014,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2145 108),Z5571,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R Z3233 u59 59),(R (R Z7791 u52 52) u116 116),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z605,(R Z4406 u120 120),Z605,Z605⟩,⟨(R u21 Z1456 21),Z5114,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2418,(R Z5847 u120 120),Z2418,Z2418⟩,Z3353⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4558,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u27 Z1570 27),(R Z5231 u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 Z2729 101),(R (R Z7141 u52 52) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4092,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 (R u6 Z1101 6) 21),Z4906,(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨(R u101 Z1893 101),Z5461,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2982 121),Z7650,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4256,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1324,Z5061,Z1324,Z1324⟩,⟨(R u108 Z2250 108),Z5661,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3264⟩,⟨⟨Z669,Z4446,Z669,Z669⟩,⟨Z1506,Z5141,Z1506,Z1506⟩,⟨(R u108 (R u104 Z2478 104) 108),Z6748,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,Z3433⟩,⟨⟨Z906,Z4594,Z906,Z906⟩,⟨(R u16 Z1620 16),Z5315,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2797,(R (R Z7242 u46 46) u110 110),Z2797,Z2797⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4124,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4934,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u37 Z1971 37),Z5488,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z3136 121),(R (R Z7699 u46 46) u110 110),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z496,Z4304,Z496,Z496⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5079,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u108 Z2266 108),Z5735,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3280⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u110 110),Z4486,(R (R (R Z723 u70 70) u80 80) u110 110),(R (R (R Z723 u70 70) u80 80) u110 110)⟩,⟨Z1527,Z5169,Z1527,Z1527⟩,⟨Z2574,(R (R Z6835 u52 52) u116 116),Z2574,Z2574⟩,Z3521⟩,⟨⟨Z934,(R Z4636 u120 120),Z934,Z934⟩,⟨(R Z1658 u80 80),Z5364,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2852,Z7291,Z2852,Z2852⟩,Z3817⟩⟩,⟨⟨⟨Z175,Z4156,Z175,Z175⟩,⟨(R Z1195 u85 85),Z4965,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u104 (R u72 Z2055 72) 104),Z5514,(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨(R Z3184 u46 46),(R (R Z7758 u46 46) u110 110),(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4354 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1402 27),Z5097,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2317 101),Z5772,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3311 u120 120)⟩,⟨⟨(R Z771 u80 80),Z4524,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1543,Z5192,Z1543,Z1543⟩,⟨(R (R Z2619 u52 52) u59 59),(R (R Z6878 u52 52) u116 116),(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩,Z3577⟩,⟨⟨Z985,Z4670,Z985,Z985⟩,⟨Z1763,Z5402,Z1763,Z1763⟩,⟨(R u57 Z2917 57),(R (R Z7386 u46 46) u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3873,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1006,(R Z4680 u120 120),Z1006,Z1006⟩,⟨Z1789,Z5415,Z1789,Z1789⟩,⟨(R u121 Z2931 121),Z7396,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z191,Z4168,Z191,Z191⟩,⟨Z1201,Z4977,Z1201,Z1201⟩,⟨(R u121 Z2096 121),Z5544,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z3197,(R (R Z7764 u52 52) u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u91 Z548 91),Z4364,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1423 91),Z5102,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2385,(R Z5784 u120 120),Z2385,Z2385⟩,(R Z3316 u120 120)⟩,⟨⟨Z776,Z4536,Z776,Z776⟩,⟨Z1548,Z5201,Z1548,Z1548⟩,⟨(R (R Z2641 u116 116) u123 123),Z7067,(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4058,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1044 21),(R Z4716 u120 120),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u104 Z1857 104),Z5443,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z2955 57),(R (R Z7561 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z352,Z4216,Z352,Z352⟩,⟨(R u72 Z1230 72),Z5040,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R Z2168 u110 110),Z5596,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨Z3245,(R (R Z7835 u46 46) u110 110),Z3245,Z3245⟩⟩,⟨⟨Z618,Z4418,Z618,Z618⟩,⟨(R (R Z1494 u85 85) u89 89),Z5126,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2429,Z5852,Z2429,Z2429⟩,Z3376⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4568,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1585 91),(R Z5264 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2753,(R (R Z7167 u52 52) u116 116),Z2753,Z2753⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4102,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R Z4917 u120 120),Z1108,Z1108⟩,⟨(R u101 Z1898 101),Z5472,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R (R Z7674 u46 46) u52 52) u110 110) u116 116),(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩,⟨⟨Z471,Z4272,Z471,Z471⟩,⟨Z1344,Z5066,Z1344,Z1344⟩,⟨(R u108 Z2255 108),Z5710,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3269⟩,⟨⟨(R u6 Z676 6),Z4458,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1511,Z5151,Z1511,Z1511⟩,⟨(R u121 Z2519 121),(R (R Z6760 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3469⟩,⟨⟨Z918,Z4610,Z918,Z918⟩,⟨Z1634,(R Z5323 u120 120),Z1634,Z1634⟩,⟨(R Z2805 u120 120),(R (R Z7259 u46 46) u110 110),(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4134,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1151 21),Z4949,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5497,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z3144 121),(R (R Z7727 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z502,Z4316,Z502,Z502⟩,⟨(R u91 Z1388 91),Z5085,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2271 108),(R Z5743 u120 120),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3288⟩,⟨⟨(R u16 Z731 16),(R Z4500 u120 120),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1532,Z5176,Z1532,Z1532⟩,⟨Z2587,(R (R Z6850 u46 46) u110 110),Z2587,Z2587⟩,Z3547⟩,⟨⟨(R u27 Z945 27),Z4646,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5370,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2857 u120 120),Z7341,(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1013 u52 52),Z4688,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1813,Z5420,Z1813,Z1813⟩,⟨(R u121 Z2940 121),(R (R Z7516 u46 46) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z4178,(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨Z1206,(R Z4987 u120 120),Z1206,Z1206⟩,⟨Z2117,Z5548,Z2117,Z2117⟩,⟨Z3206,(R (R (R (R Z7783 u46 46) u52 52) u110 110) u116 116),Z3206,Z3206⟩⟩,⟨⟨Z560,Z4372,Z560,Z560⟩,⟨(R u91 Z1427 91),Z5106,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2398,Z5788,Z2398,Z2398⟩,Z3326⟩,⟨⟨(R u16 Z783 16),Z4544,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1553,Z5213,Z1553,Z1553⟩,⟨(R Z2646 u123 123),(R (R Z7114 u52 52) u116 116),(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4074,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4724,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1880 37),(R Z5450 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2975 121),(R (R Z7639 u52 52) u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z4230,(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1238,(R Z5053 u120 120),Z1238,Z1238⟩,⟨(R u108 Z2197 108),Z5606,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3252,(R (R Z7841 u46 46) u110 110),Z3252,Z3252⟩⟩,⟨⟨Z645,Z4430,Z645,Z645⟩,⟨(R (R Z1499 u85 85) u89 89),Z5132,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2433,(R Z5870 u120 120),Z2433,Z2433⟩,Z3384⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R Z4576 u120 120),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u91 Z1592 91),(R Z5294 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2771,(R (R Z7184 u52 52) u116 116),Z2771,Z2771⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4110,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u6 Z1114 6),Z4921,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u101 Z1903 101),Z5479,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u108 Z3097 108),Z7680,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z480,Z4282,Z480,Z480⟩,⟨Z1351,Z5071,Z1351,Z1351⟩,⟨(R u108 Z2259 108),Z5714,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3273⟩,⟨⟨(R u16 (R u6 Z685 6) 16),Z4466,(R u16 (R u6 Z685 6) 16),(R u16 (R u6 Z685 6) 16)⟩,⟨Z1516,Z5159,Z1516,Z1516⟩,⟨Z2541,(R (R Z6775 u52 52) u116 116),Z2541,Z2541⟩,Z3495⟩,⟨⟨Z924,Z4618,Z924,Z924⟩,⟨Z1647,Z5329,Z1647,Z1647⟩,⟨Z2815,(R (R (R (R Z7279 u46 46) u52 52) u110 110) u116 116),Z2815,Z2815⟩,Z3776⟩⟩,⟨⟨⟨Z161,Z4142,Z161,Z161⟩,⟨(R u21 Z1162 21),Z4954,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1996 101),(R Z5503 u120 120),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z3158,(R (R Z7735 u46 46) u110 110),Z3158,Z3158⟩⟩,⟨⟨Z507,Z4326,Z507,Z507⟩,⟨(R u27 Z1395 27),Z5090,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2275 108),Z5750,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3296⟩,⟨⟨Z739,Z4510,Z739,Z739⟩,⟨Z1536,Z5181,Z1536,Z1536⟩,⟨(R Z2591 u116 116),(R (R Z6869 u46 46) u110 110),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3566⟩,⟨⟨(R u91 Z970 91),Z4656,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1734 u38 38),(R Z5378 u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2868,Z7357,Z2868,Z2868⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1026,(R Z4696 u120 120),Z1026,Z1026⟩,⟨Z1822,Z5428,Z1822,Z1822⟩,⟨(R u57 Z2947 57),(R (R Z7525 u46 46) u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4186,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1214,(R Z5008 u120 120),Z1214,Z1214⟩,⟨(R Z2141 u44 44),(R Z5568 u120 120),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R Z3210 u110 110),(R (R Z7787 u52 52) u116 116),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R Z589 u44 44),Z4388,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1447,(R Z5111 u120 120),Z1447,Z1447⟩,⟨Z2411,(R Z5839 u120 120),Z2411,Z2411⟩,Z3341⟩,⟨⟨(R u16 Z790 16),Z4552,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u27 Z1564 27),Z5219,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7128,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3617⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4084,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u21 (R u6 Z1098 6) 21),Z4732,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R u101 Z1890 101),Z5454,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2979 121),Z7647,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z429 u25 25),Z4246,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨(R Z1249 u120 120),Z5058,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2205 108),(R Z5647 u120 120),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R Z3260 u123 123),Z7848,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z665,Z4438,Z665,Z665⟩,⟨Z1503,Z5137,Z1503,Z1503⟩,⟨(R u108 (R u104 Z2466 104) 108),Z6737,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3415⟩,⟨⟨Z896,Z4586,Z896,Z896⟩,⟨Z1603,(R Z5309 u120 120),Z1603,Z1603⟩,⟨Z2784,(R (R Z7234 u52 52) u116 116),Z2784,Z2784⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4118,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1136,Z4927,Z1136,Z1136⟩,⟨(R u101 Z1937 101),Z5485,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z3112 57),(R (R Z7691 u46 46) u110 110),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z488,(R Z4298 u120 120),Z488,Z488⟩,⟨(R Z1355 u89 89),Z5076,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u108 Z2263 108),Z5723,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3277⟩,⟨⟨(R (R (R Z719 u70 70) u80 80) u110 110),Z4474,(R (R (R Z719 u70 70) u80 80) u110 110),(R (R (R Z719 u70 70) u80 80) u110 110)⟩,⟨Z1521,Z5164,Z1521,Z1521⟩,⟨(R Z2563 u52 52),(R (R Z6823 u46 46) u110 110),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3512⟩,⟨⟨Z931,Z4626,Z931,Z931⟩,⟨(R Z1655 u80 80),Z5341,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2830,(R (R Z7287 u52 52) u116 116),Z2830,Z2830⟩,Z3789⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4150,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1181,Z4960,Z1181,Z1181⟩,⟨(R u101 Z2000 101),Z5507,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z3181 u46 46),(R (R (R (R Z7755 u46 46) u52 52) u110 110) u116 116),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z511,Z4344,Z511,Z511⟩,⟨(R u27 Z1399 27),Z5094,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2291 37),Z5767,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3303⟩,⟨⟨Z766,Z4518,Z766,Z766⟩,⟨Z1540,(R Z5189 u120 120),Z1540,Z1540⟩,⟨(R (R Z2615 u52 52) u59 59),(R (R Z6873 u46 46) u110 110),(R (R Z2615 u52 52) u59 59),(R (R Z2615 u52 52) u59 59)⟩,Z3572⟩,⟨⟨(R u91 Z979 91),Z4664,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1760,(R Z5399 u120 120),Z1760,Z1760⟩,⟨(R (R Z2884 u40 40) u52 52),(R (R Z7383 u46 46) u110 110),(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3891,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1038 u116 116),Z4708,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5439 u120 120),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u57 Z2951 57),(R (R Z7552 u46 46) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u72 Z331 72),Z4202,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1224 u8 8),(R Z5017 u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2147 108),Z5572,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R Z3234 u59 59),(R (R Z7792 u52 52) u116 116),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4408 u120 120),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u21 Z1467 21),Z5115,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2420,(R Z5848 u120 120),Z2420,Z2420⟩,Z3359⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4560,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u27 Z1571 27),Z5233,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2732 101),(R (R Z7158 u46 46) u110 110),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4094,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1102 21),Z4908,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1894 101),Z5462,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2998,(R (R Z7654 u46 46) u110 110),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z450 65),Z4262,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1328 u25 25),Z5062,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u108 Z2251 108),Z5671,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3265⟩,⟨⟨Z670,Z4448,Z670,Z670⟩,⟨Z1507,(R Z5144 u120 120),Z1507,Z1507⟩,⟨Z2488,Z6754,Z2488,Z2488⟩,Z3437⟩,⟨⟨Z908,Z4596,Z908,Z908⟩,⟨(R u16 Z1622 16),Z5316,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R Z2800 u120 120),(R (R Z7244 u52 52) u116 116),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4126,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1145 u70 70) u85 85),Z4937,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u37 Z1972 37),(R Z5490 u120 120),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z3137 121),(R (R Z7701 u52 52) u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z497,Z4306,Z497,Z497⟩,⟨(R u91 Z1379 91),Z5080,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2267 108),Z5736,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3281⟩,⟨⟨Z724,Z4488,Z724,Z724⟩,⟨Z1528,Z5171,Z1528,Z1528⟩,⟨Z2577,Z6839,Z2577,Z2577⟩,Z3524⟩,⟨⟨Z935,Z4638,Z935,Z935⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5366,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2853 u120 120),Z7319,(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3818⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4158,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1196 u85 85),Z4966,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R u104 Z2058 104) u120 120),(R Z5517 u120 120),(R (R u104 Z2058 104) u120 120),(R (R u104 Z2058 104) u120 120)⟩,⟨Z3186,(R (R Z7759 u52 52) u116 116),Z3186,Z3186⟩⟩,⟨⟨(R u27 Z522 27),(R Z4356 u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1403 27),(R Z5098 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2320 101),Z5773,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3312 u120 120)⟩,⟨⟨(R Z772 u80 80),Z4526,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1544,Z5193,Z1544,Z1544⟩,⟨Z2632,(R (R Z6879 u52 52) u116 116),Z2632,Z2632⟩,Z3578⟩,⟨⟨Z989,Z4672,Z989,Z989⟩,⟨Z1765,(R Z5404 u120 120),Z1765,Z1765⟩,⟨(R u57 Z2923 57),(R (R Z7387 u46 46) u110 110),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25923 ok25923)
