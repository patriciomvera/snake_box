import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s17378 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150611967044938924060) (lf 57349) (lf 57349)) (node (lf 1387172460663054386) (lf 140753327095916) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 15101321437) (lf 3522871)) (node (node (lf 783713206245908614) (lf 15972884590) (lf 783713206245908614) (lf 783713206245908614)) (lf 4228243487) (lf 1135039063399416012) (lf 3391869)) (node (node (lf 51129505521677) (lf 8707863076682223829000) (lf 51129505521677) (lf 51129505521677)) (lf 1925315) (lf 2056315) (lf 900827139132686376)) (node (node (lf 15369412777) (lf 9445453619753585475598) (lf 15369412777) (lf 15369412777)) (lf 16711950489) (lf 141304358904033) (lf 1035944475614822484))) (node (node (node (lf 4630618117) (lf 1117024664285020260) (lf 4630618117) (lf 4630618117)) (node (lf 1564823) (lf 999887084515360800) (lf 1564823) (lf 1564823)) (lf 7852564549) (lf 3227975)) (node (node (lf 14161207443) (lf 1112519965682810988) (lf 14161207443) (lf 14161207443)) (lf 96718788228421268288241696) (lf 9372022478413690945710) (lf 107215269789760)) (node (node (lf 34636831121423) (lf 9395896332) (lf 34636831121423) (lf 34636831121423)) (lf 6375989263) (lf 68726792364093) (lf 878307492130979886)) (node (node (lf 1515689) (lf 10335338522) (lf 1515689) (lf 1515689)) (lf 14967070875) (lf 3162371) (lf 1135030264486920288))) (node (node (node (lf 747680011046158471) (lf 135799081844748) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 16711622837) (lf 8707854102468317904964) (lf 16711622837) (lf 16711622837)) (lf 8121016421) (lf 3408215)) (node (node (lf 1261038684137005078) (lf 8707502788712033533960) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 11953868501719538221060) (lf 2007157) (lf 963877532842246168)) (node (node (lf 8191210140627843104918) (lf 990868890009960460) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 64327672045637) (lf 1153060609204256988) (lf 1144021519816441908)) (node (node (lf 11745419407) (lf 13153894460) (lf 11745419407) (lf 11745419407)) (lf 8265136760400524181660) (lf 3326221) (lf 1144052856904466556))) (node (node (node (lf 221195) (lf 13154803780) (lf 221195) (lf 221195)) (lf 68723570860085) (lf 1941739) (lf 3482023)) (node (node (lf 102814874558611) (lf 720650711867850760) (lf 102814874558611) (lf 102814874558611)) (lf 5436416069) (lf 16443547861) (lf 131954482839580)) (node (node (lf 106113677910173) (lf 9445804899425009385484) (lf 106113677910173) (lf 106113677910173)) (lf 14967038163) (lf 70927023841345) (lf 131954483134528)) (node (node (lf 16174620817) (lf 14764703814) (lf 16174620817) (lf 16174620817)) (lf 9371954918371161194702) (lf 3359007) (lf 1135017066924834888)))) (node (node (node (node (lf 548871) (lf 1080969474288910366) (lf 548871) (lf 548871)) (node (lf 516119) (lf 990876586591354906) (lf 516119) (lf 516119)) (lf 15101321377) (lf 3350935)) (node (node (lf 927837191354310790) (lf 135802839924796) (lf 927837191354310790) (lf 927837191354310790)) (lf 12953575583) (lf 69826438291503) (lf 3383707)) (node (node (lf 88521223397517) (lf 9445795890026731372552) (lf 88521223397517) (lf 88521223397517)) (lf 15906480325) (lf 17114833147) (lf 1026927928699289640)) (node (node (lf 125356406538372) (lf 8117450176030667472910) (lf 125356406538372) (lf 125356406538372)) (lf 1117010369560772760) (lf 141304224751809) (lf 1144030866671910996))) (node (node (node (lf 1155205) (lf 630578722608611336) (lf 1155205) (lf 1155205)) (node (lf 4362543157) (lf 107756837699644) (lf 4362543157) (lf 4362543157)) (lf 134706081079493) (lf 3195211)) (node (node (lf 5838675991) (lf 7231754255613330292744) (lf 5838675991) (lf 5838675991)) (lf 12953575585) (lf 17248952557) (lf 123158389719136)) (node (node (lf 88521357615255) (lf 130851279847436) (lf 88521357615255) (lf 88521357615255)) (lf 16040714383) (lf 141304224768237) (lf 131954482987054)) (node (node (lf 1917102) (lf 129752707727386) (lf 1917102) (lf 1917102)) (lf 51133398294557) (lf 3514795) (lf 1117018065000661092))) (node (node (node (lf 9740205152082650513412) (lf 9529876494) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1531963) (lf 1062970465587003462) (lf 1531963) (lf 1531963)) (lf 8121016361) (lf 3195229)) (node (node (lf 10805780631) (lf 9127297032) (lf 10805780631) (lf 10805780631)) (lf 8412670172895966150788) (lf 8389566565) (lf 131954482806808)) (node (node (lf 18144022470681) (lf 999876089399001100) (lf 18144022470681) (lf 18144022470681)) (lf 14832804051) (lf 115457138711704186634616894) (lf 963877535123947578)) (node (node (lf 16040583343) (lf 14898937916) (lf 16040583343) (lf 16040583343)) (lf 9298167940976408625308) (lf 3260687) (lf 1116985076229275688))) (node (node (node (lf 1206988891270258698) (lf 655411) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 68723839311925) (lf 1925347) (lf 3506547)) (node (node (lf 981871590655615122) (lf 882780298453483528) (lf 981871590655615122) (lf 981871590655615122)) (lf 13490495625) (lf 1040503) (lf 878307491057238046)) (node (node (lf 123708011454623) (lf 107761669537806) (lf 123708011454623) (lf 123708011454623)) (lf 16711868629) (lf 70926889590881) (lf 954873085252239432)) (node (node (lf 131953073651856) (lf 17180917830) (lf 131953073651856) (lf 131953073651856)) (lf 9371954918370892693662) (lf 3440941) (lf 136355549151352)))) (node (node (node (node (lf 1204357) (lf 1117024660258488360) (lf 1204357) (lf 1204357)) (node (lf 93696104730989123072213014) (lf 999883785980477466) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 17248821409) (lf 3522881)) (node (node (lf 9731956873) (lf 135802840023108) (lf 9731956873) (lf 9731956873)) (lf 17114325179) (lf 140203907735783) (lf 3309953)) (node (node (lf 87971467575436) (lf 8190993956846249820172) (lf 87971467575436) (lf 87971467575436)) (lf 15906480269) (lf 17114816699) (lf 1135014319756378152)) (node (node (lf 6912548903) (lf 1152999578523009038) (lf 6912548903) (lf 6912548903)) (lf 8255168603) (lf 141303956250817) (lf 131955758227542))) (node (node (node (lf 1006706695) (lf 1112473779482869768) (lf 1006706695) (lf 1006706695)) (node (lf 4362543129) (lf 120952453644348) (lf 4362543129) (lf 4362543129)) (lf 1099008066820260036) (lf 3178833)) (node (node (lf 10671546515) (lf 8781280757807751200776) (lf 10671546515) (lf 10671546515)) (lf 565315) (lf 2056437) (lf 136352529252472)) (node (node (lf 122606352326807) (lf 693631313126834188) (lf 122606352326807) (lf 122606352326807)) (lf 184723389923400) (lf 141304224719069) (lf 878307492533633076)) (node (node (lf 164933992415277) (lf 107762877497376) (lf 164933992415277) (lf 164933992415277)) (lf 68725718556701) (lf 3211529) (lf 1117019164512288870))) (node (node (node (lf 6198790635083801870468) (lf 1062947927880466446) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16845856923) (lf 1071986461069115462) (lf 16845856923) (lf 16845856923)) (lf 6778593321) (lf 3342687)) (node (node (lf 12416393353) (lf 120955406614536) (lf 12416393353) (lf 12416393353)) (lf 98531217785703672605851654) (lf 7852433461) (lf 878288799225069596)) (node (node (lf 53328528793625) (lf 1062926485121794060) (lf 53328528793625) (lf 53328528793625)) (lf 16443482325) (lf 141304358887647) (lf 1116999922454822970)) (node (node (lf 12953444521) (lf 13153910852) (lf 12953444521) (lf 12953444521)) (lf 69825498701855) (lf 3408153) (lf 900818891184865332))) (node (node (node (lf 112159850864772) (lf 14765416540) (lf 112159850864772) (lf 112159850864772)) (lf 68723570745373) (lf 1639378441399517284) (lf 3408249)) (node (node (lf 1286173) (lf 74772159971336) (lf 1286173) (lf 1286173)) (lf 1695949) (lf 2089207) (lf 1008913529518686238)) (node (node (lf 123705863905425) (lf 122055320911886) (lf 123705863905425) (lf 123705863905425)) (lf 16711868569) (lf 14167680482238421270592) (lf 1035937878545055816)) (node (node (lf 483379) (lf 15972810832) (lf 483379) (lf 483379)) (lf 53332690051105) (lf 3391797) (lf 8264843990133075312664)))) (node (node (node (node (lf 1597587) (lf 1080990367828721736) (lf 1597587) (lf 1597587)) (node (lf 2023609) (lf 882793492593016864) (lf 2023609) (lf 2023609)) (lf 15772459235) (lf 3227973)) (node (node (lf 10805715085) (lf 140749501890630) (lf 10805715085) (lf 10805715085)) (lf 1581121) (lf 9372026984762366017710) (lf 107213659177000)) (node (node (lf 120957017759884) (lf 87970325725196) (lf 120957017759884) (lf 120957017759884)) (lf 5436465167) (lf 70926889558125) (lf 107215269134380)) (node (node (lf 15503581351) (lf 9445804900524521013262) (lf 15503581351) (lf 15503581351)) (lf 16846135515) (lf 9482770506747171569856) (lf 1026943873429831776))) (node (node (node (lf 10134560903) (lf 1071955126732570632) (lf 10134560903) (lf 10134560903)) (node (lf 8120639513) (lf 1071964470836248644) (lf 8120639513) (lf 8120639513)) (lf 1108016365720846502) (lf 3342673)) (node (node (lf 1253401) (lf 5903597689503081414664) (lf 1253401) (lf 1253401)) (lf 1859779) (lf 2056403) (lf 878294296514854936)) (node (node (lf 122606218076303) (lf 720652910220017676) (lf 122606218076303) (lf 122606218076303)) (lf 6107603027) (lf 1153060609606975724) (lf 1026927929504596020)) (node (node (lf 1433767) (lf 122056528871456) (lf 1433767) (lf 1433767)) (lf 139103322218709) (lf 3195149) (lf 138554572824700))) (node (node (node (lf 7379454317793767399558) (lf 12013748250) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 35738222026781) (lf 1153052355081388112) (lf 35738222026781) (lf 35738222026781)) (lf 8255299691) (lf 3195245)) (node (node (lf 85232590831888008332066826) (lf 140746616209416) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 40136939708425) (lf 16712114357) (lf 900827138327379996)) (node (node (lf 53330676293661) (lf 8707863078881247084556) (lf 53330676293661) (lf 53330676293661)) (lf 1761367) (lf 9445881518900173848766) (lf 963877535526600768)) (node (node (lf 16174817455) (lf 129755526299716) (lf 16174817455) (lf 16174817455)) (lf 105785658228184424664121374) (lf 3195163) (lf 1008916277358231624))) (node (node (node (lf 9961593097067773902854) (lf 15839158380) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 4362592287) (lf 139104396091621) (lf 3539321)) (node (node (lf 33537051025421) (lf 8191345235418162102280) (lf 33537051025421) (lf 33537051025421)) (lf 1695939) (lf 13872528070710259515448) (lf 1135014319085289502)) (node (node (lf 8265006124671624773784) (lf 8117261024846317568014) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 16711852233) (lf 141304359002305) (lf 1144024269602144328)) (node (node (lf 1532083) (lf 130856648556636) (lf 1532083) (lf 1532083)) (lf 53332555735073) (lf 3408183) (lf 9150341751067296202780))))) (node (node (node (node (node (lf 155653) (lf 9150620974244193681436) (lf 155653) (lf 155653)) (node (lf 134152768102578) (lf 720660606801412122) (lf 134152768102578) (lf 134152768102578)) (lf 141302345490653) (lf 3391803)) (node (node (lf 927828394321764486) (lf 98417028759584) (lf 927828394321764486) (lf 927828394321764486)) (lf 8523341871) (lf 1135037413930598604) (lf 3416479)) (node (node (lf 51131384602653) (lf 8781650052977196253192) (lf 51131384602653) (lf 51131384602653)) (lf 1925339) (lf 8523849851) (lf 954870334661230632)) (node (node (lf 12080971908) (lf 882783596854083598) (lf 12080971908) (lf 12080971908)) (lf 16711753881) (lf 141304358904001) (lf 131955624009812))) (node (node (node (lf 9463472261) (lf 1117024664419237990) (lf 9463472261) (lf 9463472261)) (node (lf 2023615) (lf 8781650066171335786528) (lf 2023615) (lf 2023615)) (lf 130307497681093) (lf 3293511)) (node (node (lf 14161240211) (lf 5239505895649074839560) (lf 14161240211) (lf 14161240211)) (lf 11806492703664705601568) (lf 141303419363565) (lf 109964250185800)) (node (node (lf 52229017165839) (lf 120955675049996) (lf 52229017165839) (lf 52229017165839)) (lf 7449731087) (lf 114852675792889672658419804) (lf 900827139535339566)) (node (node (lf 1384585) (lf 10335420442) (lf 1384585) (lf 1384585)) (lf 14698569883) (lf 3227907) (lf 1144037463741677664))) (node (node (node (lf 1122313) (lf 135799081926668) (lf 1122313) (lf 1122313)) (node (lf 12953526441) (lf 8781641078763290329156) (lf 12953526441) (lf 12953526441)) (lf 6913040457) (lf 3490135)) (node (node (lf 1261038683667218440) (lf 8781289765007005958152) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 11953940559313576148996) (lf 8389599349) (lf 1008913529116033048)) (node (node (lf 8191210140627843104910) (lf 9445615748240659480588) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 12544308438262509879364) (lf 2089087) (lf 878307492936286266)) (node (node (lf 12819226767) (lf 573500) (lf 12819226767) (lf 12819226767)) (lf 9298167940976811344028) (lf 3162383) (lf 86871082631198))) (node (node (node (lf 1155085) (lf 573491) (lf 1155085) (lf 1155085)) (lf 68723570860061) (lf 16040943843) (lf 3359091)) (node (node (lf 120409073885339) (lf 8781370829800298774536) (lf 120409073885339) (lf 120409073885339)) (lf 44535120437257) (lf 16443547829) (lf 1116999920441557020)) (node (node (lf 88521357598865) (lf 84671925010446) (lf 88521357598865) (lf 88521357598865)) (lf 14967038103) (lf 70927023808609) (lf 1116999922857476160)) (node (node (lf 16174817425) (lf 14898937926) (lf 16174817425) (lf 16174817425)) (lf 8265145767599913156766) (lf 3490079) (lf 1144024266179592264)))) (node (node (node (node (lf 548883) (lf 8486511167091189219358) (lf 548883) (lf 548883)) (node (lf 974911) (lf 8117450182627737239578) (lf 974911) (lf 974911)) (lf 141302345490593) (lf 3375425)) (node (node (lf 79724190736521) (lf 107764152582212) (lf 79724190736521) (lf 79724190736521)) (lf 17114341567) (lf 13503584176538450182222) (lf 3408255)) (node (node (lf 121506840682651) (lf 9445804897225986129928) (lf 121506840682651) (lf 121506840682651)) (lf 13758931085) (lf 16980599019) (lf 1035935127954047016)) (node (node (lf 15302295684) (lf 8707745986390446866446) (lf 15302295684) (lf 15302295684)) (lf 1117015867253129368) (lf 141304224686305) (lf 1008923977362178134))) (node (node (node (lf 13221601413) (lf 806222407751811080) (lf 13221601413) (lf 13221601413)) (node (lf 3825639449) (lf 990899676335603772) (lf 3825639449) (lf 3825639449)) (lf 16443613413) (lf 3244363)) (node (node (lf 5838725143) (lf 8117197971152999383048) (lf 5838725143) (lf 5838725143)) (lf 12953526433) (lf 140753663541484) (lf 125357412974692)) (node (node (lf 88521357615247) (lf 140746884644876) (lf 88521357615247) (lf 88521357615247)) (lf 130856783569038) (lf 141304224768221) (lf 1116999921649516590)) (node (node (lf 1917114) (lf 130852219371546) (lf 1917114) (lf 1917114)) (lf 68725987057749) (lf 3547567) (lf 1135032463510175844))) (node (node (node (lf 92919001391241) (lf 882803942785318926) (lf 92919001391241) (lf 92919001391241)) (node (lf 11585104751533025091634) (lf 1071977664975962182) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 6912811049) (lf 3277149)) (node (node (lf 10268893321) (lf 107761266884616) (lf 10268893321) (lf 10268893321)) (lf 56630687899719) (lf 8389566549) (lf 1116999920173121560)) (node (node (lf 35736342749213) (lf 1062926485121712140) (lf 35736342749213) (lf 35736342749213)) (lf 14295916741) (lf 141304358985967) (lf 1026927929907249210)) (node (node (lf 16040452239) (lf 15838576700) (lf 16040452239) (lf 16040452239)) (lf 1826911) (lf 3293455) (lf 1134999474738790440))) (node (node (node (lf 9887652997285959254020) (lf 1466448) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 35738221912093) (lf 2056427) (lf 3539315)) (node (node (lf 981886983952629915) (lf 882780299124572168) (lf 981886983952629915) (lf 981886983952629915)) (lf 13490487432) (lf 974951) (lf 900827138461597726)) (node (node (lf 106113677893777) (lf 9530032142) (lf 106113677893777) (lf 106113677893777)) (lf 15101255881) (lf 70926889590849) (lf 963880284506996808)) (node (node (lf 131954281660560) (lf 14764703824) (lf 131954281660560) (lf 131954281660560)) (lf 9371950412022486253726) (lf 3359023) (lf 138554572406908)))) (node (node (node (node (lf 1597573) (lf 1080973874617188416) (lf 1597573) (lf 1597573)) (node (lf 1515699) (lf 8707863086577828479002) (lf 1515699) (lf 1515699)) (lf 1153045214564941984) (lf 3547567)) (node (node (lf 10805715087) (lf 1112511166905303108) (lf 10805715087) (lf 10805715087)) (lf 12819226783) (lf 132507192058031) (lf 107212585435160)) (node (node (lf 990879889489084556) (lf 8781289767206029213708) (lf 990879889489084556) (lf 990879889489084556)) (lf 5436465223) (lf 9372081034554964132026) (lf 1144021519011135528)) (node (node (lf 6912598055) (lf 8781641049076476379150) (lf 6912598055) (lf 6912598055)) (lf 6376087579) (lf 141303419248833) (lf 1117010368419266646))) (node (node (node (lf 4764803079) (lf 882803942382665736) (lf 4764803079) (lf 4764803079)) (node (lf 8120705081) (lf 107757508804676) (lf 8120705081) (lf 8120705081)) (lf 1892455) (lf 3211601)) (node (node (lf 10671546503) (lf 9445363544462503018504) (lf 10671546503) (lf 10671546503)) (lf 581699) (lf 2007219) (lf 138551552508028)) (node (node (lf 105014166282383) (lf 693631313797922828) (lf 105014166282383) (lf 105014166282383)) (lf 184724396580942) (lf 141304224653533) (lf 900827139937992756)) (node (node (lf 1433647) (lf 10737991712) (lf 1433647) (lf 1433647)) (lf 12839492374438441861148) (lf 3227913) (lf 1135033563021803622))) (node (node (node (lf 7379382255801213173892) (lf 1112518859862933518) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1126004372998078618) (lf 1153051255569743942) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 8120770601) (lf 3375457)) (node (node (lf 1269787) (lf 122054918258696) (lf 1269787) (lf 1269787)) (lf 1646665) (lf 16980582645) (lf 878300893853155356)) (node (node (lf 53330676293663) (lf 1071933684510752780) (lf 53330676293663) (lf 53330676293663)) (lf 16443416773) (lf 9445881521099734106334) (lf 1144021520219095098)) (node (node (lf 11745435793) (lf 13153992772) (lf 11745435793) (lf 11745435793)) (lf 69825364451415) (lf 3490073) (lf 131953476108340))) (node (node (node (lf 112160656195725) (lf 16577691740) (lf 112160656195725) (lf 112160656195725)) (lf 1564735) (lf 1639378441399517228) (lf 3424633)) (node (node (lf 18143888236557) (lf 1152996279988043784) (lf 18143888236557) (lf 18143888236557)) (lf 1679555) (lf 2023655) (lf 1026927928028200990)) (node (node (lf 123708011454617) (lf 129751902421006) (lf 123708011454617) (lf 123708011454617)) (lf 15101239497) (lf 141304359002361) (lf 131954818703432)) (node (node (lf 417827) (lf 17180917840) (lf 417827) (lf 417827)) (lf 70925010329681) (lf 3506485) (lf 8265006119719660945432)))) (node (node (node (node (lf 106662426886276) (lf 1117024662405972040) (lf 106662426886276) (lf 106662426886276)) (node (lf 1564851) (lf 9445615759235775758368) (lf 1564851) (lf 1564851)) (lf 1876069) (lf 3342661)) (node (node (lf 10805715081) (lf 140754065293382) (lf 10805715081) (lf 10805715081)) (lf 70922862567457) (lf 8855513644349823500462) (lf 107214061830190)) (node (node (lf 1302559) (lf 9395732492) (lf 1302559) (lf 1302559)) (lf 7449731143) (lf 70926889492573) (lf 109964249595948)) (node (node (lf 1384489) (lf 87971265249306) (lf 1384489) (lf 1384489)) (lf 14832853147) (lf 9482770506746634698944) (lf 1035951072684589152))) (node (node (node (lf 11208302727) (lf 806222408020246540) (lf 11208302727) (lf 11208302727)) (node (lf 12953526453) (lf 1153029265336877124) (lf 12953526453) (lf 12953526453)) (lf 135255434215590) (lf 3391829)) (node (node (lf 31338296188937) (lf 639585917903945736) (lf 31338296188937) (lf 31338296188937)) (lf 1613893) (lf 2056371) (lf 878307490654584856)) (node (node (lf 122606218043535) (lf 8117288045344570212364) (lf 122606218043535) (lf 122606218043535)) (lf 8043744303020015894674) (lf 1153060609606975708) (lf 1035935128759353396)) (node (node (lf 1564847) (lf 129753110380576) (lf 1564847) (lf 1564847)) (lf 139103322218653) (lf 3244301) (lf 139654084452478))) (node (node (node (lf 7379454317793767399556) (lf 12013797408) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 68723839311931) (lf 8781713149551467921500) (lf 68723839311931) (lf 68723839311931)) (lf 16040960235) (lf 3309933)) (node (node (lf 85232590957989897477251082) (lf 8191047997842755108872) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 5436416071) (lf 16980549861) (lf 954870333855924252)) (node (node (lf 53330676293657) (lf 8781650055176219508748) (lf 53330676293657) (lf 53330676293657)) (lf 12618104422856248672278) (lf 2105473) (lf 1008913531800387648)) (node (node (lf 16174669969) (lf 130855037943876) (lf 16174669969) (lf 16174669969)) (lf 140202833862871) (lf 3277083) (lf 1035937875122503752))) (node (node (node (lf 9961593105863866925062) (lf 15838666860) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 8523358271) (lf 9298240007368016167116) (lf 3187075)) (node (node (lf 51129237069837) (lf 8707854069482969071624) (lf 51129237069837) (lf 51129237069837)) (lf 1794255) (lf 17249018101) (lf 1144021518340046878)) (node (node (lf 8265006124671624773776) (lf 720654009731645454) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 16711852185) (lf 141304358969585) (lf 963886881576763476)) (node (node (lf 1466515) (lf 140752253354076) (lf 1466515) (lf 1466515)) (lf 70925010313249) (lf 3424567) (lf 8265006121918684200988))))) (node (node (node (node (node (lf 90119) (lf 131951998894110) (lf 90119) (lf 90119)) (node (lf 516153) (lf 8117288053041151606810) (lf 516153) (lf 516153)) (lf 123710025212065) (lf 3440955)) (node (node (lf 927837190414786694) (lf 1112511164489383968) (lf 927837190414786694) (lf 927837190414786694)) (lf 8523341855) (lf 1135039063399366860) (lf 3539325)) (node (node (lf 51131384569869) (lf 9445732839631948070920) (lf 51131384569869) (lf 51131384569869)) (lf 1053962173398220994) (lf 8389615675) (lf 963877533915988008)) (node (node (lf 15302295720) (lf 1071934784022216718) (lf 15302295720) (lf 15302295720)) (lf 1117015867253227720) (lf 141304224751857) (lf 1117009268907638868))) (node (node (node (lf 1122437) (lf 630578718045208584) (lf 1122437) (lf 1122437)) (node (lf 2023591) (lf 9445732852826087604256) (lf 2023591) (lf 2023591)) (lf 15906676963) (lf 3342663)) (node (node (lf 945853788618670227) (lf 76974940848136) (lf 945853788618670227) (lf 945853788618670227)) (lf 11806492703664705568800) (lf 16175194349) (lf 116561319952468)) (node (node (lf 52228882915343) (lf 122055186694156) (lf 52228882915343) (lf 52228882915343)) (lf 16040845519) (lf 114852675792889672658419772) (lf 1008913530592428078)) (node (node (lf 12416524425) (lf 120956614574106) (lf 12416524425) (lf 12416524425)) (lf 16846119067) (lf 3252619) (lf 1035953271707844708))) (node (node (node (lf 40134926082057) (lf 1071955127001006092) (lf 40134926082057) (lf 40134926082057)) (node (lf 16711688377) (lf 129749620490310) (lf 16711688377) (lf 16711688377)) (lf 6913040425) (lf 3539287)) (node (node (lf 10330428900450345598984) (lf 9445372551661757775880) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 7822338331541218279556) (lf 8121131093) (lf 1026927927625547800)) (node (node (lf 8191210140627843072142) (lf 76971183226892) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1531287651155091538) (lf 70927023726687) (lf 900827140340645946)) (node (node (lf 16040452239) (lf 655420) (lf 16040452239) (lf 16040452239)) (lf 9298167940976811278492) (lf 3211535) (lf 810734804009386014))) (node (node (node (lf 1206980094170578948) (lf 1466438) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 35738221977645) (lf 16846282987) (lf 3391859)) (node (node (lf 102815008776339) (lf 9445453616455050592264) (lf 102815008776339) (lf 102815008776339)) (lf 4899512329) (lf 16443416757) (lf 1135014318951071772)) (node (node (lf 106113677910161) (lf 87970459942926) (lf 106113677910161) (lf 106113677910161)) (lf 1108007568553951382) (lf 70927023808577) (lf 1135014321366990912)) (node (node (lf 105564794585232) (lf 15838576710) (lf 105564794585232) (lf 105564794585232)) (lf 9371954918371161194654) (lf 3326241) (lf 1035951069262037088)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080973873006575656) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 974887) (lf 8191237158922709663770) (lf 974887) (lf 974887)) (lf 17248821469) (lf 3408193)) (node (node (lf 9731956877) (lf 135802839941188) (lf 9731956877) (lf 9731956877)) (lf 12819325103) (lf 13503516619794991923246) (lf 3441023)) (node (node (lf 121506572230797) (lf 78074720927756) (lf 121506572230797) (lf 121506572230797)) (lf 15906611405) (lf 16980599003) (lf 131954482937896)) (node (node (lf 1368103) (lf 1071934784022298638) (lf 1368103) (lf 1368103)) (lf 6376104027) (lf 141304224686273) (lf 1026938375871692886))) (node (node (node (lf 1613957) (lf 1112467182413004808) (lf 1613957) (lf 1613957)) (node (lf 8120639541) (lf 1071964470836232252) (lf 8120639541) (lf 8120639541)) (lf 15906676933) (lf 3293515)) (node (node (lf 10671562903) (lf 8190984947447971807240) (lf 10671562903) (lf 10671562903)) (lf 17248559265) (lf 1007733) (lf 126456924602470)) (node (node (lf 122606352326811) (lf 5903651734897633214476) (lf 122606352326811) (lf 122606352326811)) (lf 1513262256791076936) (lf 139105067180253) (lf 1135014320159031342)) (node (node (lf 15704998062) (lf 140747824168986) (lf 15704998062) (lf 15704998062)) (lf 53332555767837) (lf 3383707) (lf 1144039662764933220))) (node (node (node (lf 110511187435657) (lf 990890333842407438) (lf 110511187435657) (lf 110511187435657)) (node (lf 94905178124558541550665754) (lf 1153042459476590662) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8121000009) (lf 3162463)) (node (node (lf 10805780617) (lf 9127378952) (lf 10805780617) (lf 10805780617)) (lf 98531217821735768226848834) (lf 8389566517) (lf 1135014318682636312)) (node (node (lf 53328528793629) (lf 1071933684510670860) (lf 53328528793629) (lf 53328528793629)) (lf 121510330785989) (lf 141304358985951) (lf 1035935129162006586)) (node (node (lf 131403384938639) (lf 15972810812) (lf 131403384938639) (lf 131403384938639)) (lf 69825498701911) (lf 3326223) (lf 1144006673993547816))) (node (node (node (lf 85771571798148) (lf 2023504) (lf 85771571798148) (lf 85771571798148)) (lf 68723839311917) (lf 1941613) (lf 3252619)) (node (node (lf 981886983818403986) (lf 8707745983091911983112) (lf 981886983818403986) (lf 981886983818403986)) (lf 876635) (lf 974935) (lf 954870333990141982)) (node (node (lf 123705863938193) (lf 9530114062) (lf 123705863938193) (lf 123705863938193)) (lf 16711950551) (lf 70926889394241) (lf 1008916280780783688)) (node (node (lf 131954281611408) (lf 14898937936) (lf 131954281611408) (lf 131954281611408)) (lf 1843297) (lf 3457327) (lf 139654084034686)))) (node (node (node (node (lf 1204359) (lf 1080987069293789256) (lf 1204359) (lf 1204359)) (node (lf 1515687) (lf 882793492458733600) (lf 1515687) (lf 1515687)) (lf 6913040483) (lf 3178821)) (node (node (lf 88520417976457) (lf 1112519962998456388) (lf 88520417976457) (lf 88520417976457)) (lf 17114325167) (lf 140203907735727) (lf 107212853870620)) (node (node (lf 120957017759898) (lf 9445372553860781031436) (lf 120957017759898) (lf 120957017759898)) (lf 6376005711) (lf 2072701) (lf 107214463729708)) (node (node (lf 11745435815) (lf 8781650056275731136526) (lf 11745435815) (lf 11745435815)) (lf 14967087323) (lf 9482770506747171700960) (lf 1135024766928781398))) (node (node (node (lf 4764852231) (lf 98415418064904) (lf 4764852231) (lf 4764852231)) (node (lf 3825541145) (lf 990899676335620164) (lf 3825541145) (lf 3825541145)) (lf 7449927751) (lf 3244369)) (node (node (lf 14429708439) (lf 78074452492296) (lf 14429708439) (lf 14429708439)) (lf 1614019) (lf 2056439) (lf 139651064135806)) (node (node (lf 122606352326799) (lf 8117261023746805940236) (lf 122606352326799) (lf 122606352326799)) (lf 184724396580936) (lf 139104664527069) (lf 954870335466537012)) (node (node (lf 1360121175480778766) (lf 10738073632) (lf 1360121175480778766) (lf 1360121175480778766)) (lf 12839492374438441811996) (lf 3326217) (lf 1144040762276560998))) (node (node (node (lf 7379454313395251101828) (lf 1071955127135223822) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 35738222026805) (lf 1153052355081388102) (lf 35738222026805) (lf 35738222026805)) (lf 1925227) (lf 3514795)) (node (node (lf 32437673631771) (lf 129751499767816) (lf 32437673631771) (lf 32437673631771)) (lf 44535120453701) (lf 16712114405) (lf 878304192388087836)) (node (node (lf 35736342732825) (lf 1152998479011381260) (lf 35736342732825) (lf 35736342732825)) (lf 134705007206597) (lf 9445881521099734106302) (lf 900827140743299136)) (node (node (lf 16174669993) (lf 120959433146436) (lf 16174669993) (lf 16174669993)) (lf 69825364418591) (lf 3522841) (lf 900825488254632000))) (node (node (node (lf 112160656171140) (lf 14899634270) (lf 112160656171140) (lf 112160656171140)) (lf 4362592315) (lf 13429788191944845590572) (lf 3449251)) (node (node (lf 33537319477275) (lf 1062924286098538504) (lf 33537319477275) (lf 33537319477275)) (lf 1794253) (lf 2023639) (lf 1035935127282958366)) (node (node (lf 123708011454609) (lf 130851414065166) (lf 123708011454609) (lf 123708011454609)) (lf 16711950549) (lf 141304359002353) (lf 1117002671837872200)) (node (node (lf 417811) (lf 122060555403356) (lf 417811) (lf 417811)) (lf 53332689952801) (lf 3522869) (lf 8412471988117571960860)))) (node (node (node (node (lf 872488965) (lf 1135039060915486792) (lf 872488965) (lf 872488965)) (node (lf 1466535) (lf 999887084515278880) (lf 1466535) (lf 1466535)) (lf 6778806341) (lf 3162439)) (node (node (lf 720655664502898824) (lf 1112511168515915868) (lf 720655664502898824) (lf 720655664502898824)) (lf 11806208975238779568160) (lf 9372026984762365821102) (lf 107214464483380)) (node (node (lf 18144022454287) (lf 107761535320076) (lf 18144022454287) (lf 18144022454287)) (lf 5302181903) (lf 70926889492541) (lf 126456924258348)) (node (node (lf 1384615) (lf 10335256602) (lf 1384615) (lf 1384615)) (lf 14967070931) (lf 9482770504547611443392) (lf 131956429316192))) (node (node (node (lf 10134610055) (lf 12013633548) (lf 10134610055) (lf 10134610055)) (node (lf 12416622761) (lf 1071964470836330564) (lf 12416622761) (lf 12416622761)) (lf 135255904018598) (lf 3490133)) (node (node (lf 10330428900450345598984) (lf 8117206978352254140424) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 55531042054213) (lf 1859763) (lf 900827138058944536)) (node (node (lf 7010483411371519295630) (lf 8781370831999322030092) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1744981) (lf 1153060609606910172) (lf 1116999922052169780)) (node (node (lf 1433743) (lf 130852622024736) (lf 1433743) (lf 1433743)) (lf 139103053717661) (lf 3260685) (lf 1135043458626453624))) (node (node (node (lf 106507) (lf 1466428) (lf 106507) (lf 106507)) (node (lf 33539064504365) (lf 9445795936206219739228) (lf 33539064504365) (lf 33539064504365)) (lf 15906726115) (lf 3285391)) (node (node (lf 85232590957989897410068490) (lf 8781343808202534502408) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 44535120453641) (lf 16980549845) (lf 963877533110681628)) (node (node (lf 10625756967207516209176) (lf 9445732841830971326476) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 12618104419007622332438) (lf 70927023841401) (lf 1026927930309902400)) (node (node (lf 12953395345) (lf 140750642741316) (lf 12953395345) (lf 12953395345)) (lf 140202833862815) (lf 3326235) (lf 131954818285640))) (node (node (node (lf 9961593105864873598986) (lf 16577822828) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 4228341791) (lf 1135039063399416036) (lf 3219847)) (node (node (lf 51131384569883) (lf 8781641045777941495816) (lf 51131384569883) (lf 51131384569883)) (lf 1925327) (lf 17249018041) (lf 107213658357800)) (node (node (lf 8265006124671624741008) (lf 8191075022739054264334) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 16711950537) (lf 141304358969569) (lf 1008922877850550356)) (node (node (lf 1482805) (lf 129757271130206) (lf 1482805) (lf 1482805)) (lf 70925010214945) (lf 3473719) (lf 1080973872201269276))))) (node (node (node (node (node (lf 155655) (lf 1080962877219045406) (lf 155655) (lf 155655)) (node (lf 466967) (lf 882790193923850266) (lf 466967) (lf 466967)) (lf 17248821471) (lf 3506491)) (node (node (lf 927837191354318991) (lf 107764152565820) (lf 927837191354318991) (lf 927837191354318991)) (lf 12953575611) (lf 1957999) (lf 3359103)) (node (node (lf 10478164998020239958042) (lf 8781713103371979554824) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 14832738501) (lf 8523833403) (lf 1008913530189774888)) (node (node (lf 15302197380) (lf 882783596988366862) (lf 15302197380) (lf 15302197380)) (lf 1117015867253227672) (lf 141304224751841) (lf 1135023667417153620))) (node (node (node (lf 13221568645) (lf 806221308240166920) (lf 13221568645) (lf 13221568645)) (node (lf 9076653869361316282518) (lf 9445804910420125663264) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 15369789637) (lf 3162443)) (node (node (lf 2080579607) (lf 5682227753418909384712) (lf 2080579607) (lf 2080579607)) (lf 11806492703664571351072) (lf 17248952559) (lf 117660831580246)) (node (node (lf 86441664369572614550798358) (lf 129751768203276) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 14966972559) (lf 114852675792889672658288700) (lf 1026927929101942830)) (node (node (lf 1523886) (lf 122056126218266) (lf 1523886) (lf 1523886)) (lf 1810525) (lf 3416479) (lf 131956697751652))) (node (node (node (lf 9740205143286557491204) (lf 1112519959240359948) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16711622825) (lf 140746078945350) (lf 16711622825) (lf 16711622825)) (lf 8121016393) (lf 3178845)) (node (node (lf 1261038684137005064) (lf 84671522357256) (lf 1261038684137005064) (lf 1261038684137005064)) (lf 8412634141899923931268) (lf 8121131061) (lf 1035935126880305176)) (node (node (lf 1318945) (lf 990868890010042380) (lf 1318945) (lf 1318945)) (lf 1531287650685304900) (lf 115457138711704186634747966) (lf 954870335869190202)) (node (node (lf 16040452263) (lf 14764703804) (lf 16040452263) (lf 16040452263)) (lf 9298154428528259072156) (lf 3244303) (lf 837756401773658142))) (node (node (node (lf 1206988890263601156) (lf 2023494) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 35738221977629) (lf 1958123) (lf 3424627)) (node (node (lf 837756402579759250) (lf 882780298319200264) (lf 837756402579759250) (lf 837756402579759250)) (lf 5436416009) (lf 991351) (lf 1144021518205829148)) (node (node (lf 123705863954577) (lf 9529950222) (lf 123705863954577) (lf 123705863954577)) (lf 14430150857) (lf 70927023611969) (lf 1144021520621748288)) (node (node (lf 131954281660584) (lf 15972810822) (lf 131954281660584) (lf 131954281660584)) (lf 9371954918371161129118) (lf 3375405) (lf 131956831551590)))) (node (node (node (node (lf 1106053) (lf 1080990365681238056) (lf 1106053) (lf 1106053)) (node (lf 974871) (lf 84667764621338) (lf 974871) (lf 974871)) (lf 15101304993) (lf 3440961)) (node (node (lf 88520417992841) (lf 107764152664132) (lf 88520417992841) (lf 88520417992841)) (lf 12819325087) (lf 13503584176538181550126) (lf 3539327)) (node (node (lf 121506840682637) (lf 639588117598289932) (lf 121506840682637) (lf 121506840682637)) (lf 14832738445) (lf 16980598971) (lf 1116999921246863400)) (node (node (lf 3154452519) (lf 1152999578522927118) (lf 3154452519) (lf 3154452519)) (lf 6241869851) (lf 141303956250849) (lf 1035945575126450262))) (node (node (node (lf 1105927) (lf 12013600776) (lf 1105927) (lf 1105927)) (node (lf 4362543145) (lf 1153029265336860732) (lf 4362543145) (lf 4362543145)) (lf 16443547845) (lf 3342667)) (node (node (lf 14429659287) (lf 8707493781512778776584) (lf 14429659287) (lf 14429659287)) (lf 1153027620231119008) (lf 111830139851395718072385586) (lf 16107724944)) (node (node (lf 88521357582479) (lf 693631312455745548) (lf 88521357582479) (lf 88521357582479)) (lf 1513262256791076936) (lf 141304224719085) (lf 878304193998700596)) (node (node (lf 59927477723149) (lf 10737909792) (lf 59927477723149) (lf 59927477723149)) (lf 68725987057693) (lf 3178761) (lf 131956831969382))) (node (node (node (lf 110512261177481) (lf 999897533097164814) (lf 110512261177481) (lf 110512261177481)) (node (lf 12819325083) (lf 1153043558988234822) (lf 12819325083) (lf 12819325083)) (lf 8120999977) (lf 3318163)) (node (node (lf 12416458905) (lf 9127460872) (lf 12416458905) (lf 12416458905)) (lf 98530627489893313900199942) (lf 7852564565) (lf 1144021517937393688)) (node (node (lf 35736342749209) (lf 1152998479011299340) (lf 35736342749209) (lf 35736342749209)) (lf 14832804037) (lf 141304358985919) (lf 131954483085370)) (node (node (lf 131404458745999) (lf 17180917820) (lf 131404458745999) (lf 131404458745999)) (lf 53332690001951) (lf 3375385) (lf 16107307052))) (node (node (node (lf 918820095555379332) (lf 14764703795) (lf 918820095555379332) (lf 918820095555379332)) (lf 68723839311901) (lf 68726792429613) (lf 3375481)) (node (node (lf 981886983952621714) (lf 9445615746041636225032) (lf 981886983952621714) (lf 981886983952621714)) (lf 12175328519692063621130) (lf 2040055) (lf 963877533244899358)) (node (node (lf 123708011454621) (lf 120955809267726) (lf 123708011454621) (lf 123708011454621)) (lf 16711868617) (lf 70926620958785) (lf 1026930679290298440)) (node (node (lf 434227) (lf 15838576720) (lf 434227) (lf 434227)) (lf 53332690051153) (lf 3375413) (lf 7084252369413516525592)))) (node (node (node (node (lf 1597575) (lf 1080989268317077576) (lf 1597575) (lf 1597575)) (node (lf 1515671) (lf 990879885126238240) (lf 1515671) (lf 1515671)) (lf 15504023779) (lf 3195205)) (node (node (lf 9731940489) (lf 16576544838) (lf 9731940489) (lf 9731940489)) (lf 17114325151) (lf 9372026984762366017742) (lf 107212988088350)) (node (node (lf 990879889489084556) (lf 84671790792716) (lf 990879889489084556) (lf 990879889489084556)) (lf 7449747535) (lf 70926889607277) (lf 107214866432044)) (node (node (lf 15503532199) (lf 9445795893325266255886) (lf 15503532199) (lf 15503532199)) (lf 14832853203) (lf 9482770506747171700928) (lf 1144031966183538774))) (node (node (node (lf 9597689991) (lf 1062947927477813256) (lf 9597689991) (lf 9597689991)) (node (lf 8120639529) (lf 999906875724578884) (lf 8120639529) (lf 8120639529)) (lf 135255904018658) (lf 3293521)) (node (node (lf 7895918115861830975622) (lf 5682236760618164142088) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1728707) (lf 2056419) (lf 878287699444989976)) (node (node (lf 122608365609119) (lf 8781343810401557757964) (lf 122608365609119) (lf 122608365609119)) (lf 5839167571) (lf 9445872513900345131228) (lf 1008913530995081268)) (node (node (lf 1360147564766552102) (lf 120957017227296) (lf 1360147564766552102) (lf 1360147564766552102)) (lf 139103053766813) (lf 3178765) (lf 136355549569144))) (node (node (node (lf 7379454317793297612932) (lf 1153019920428040206) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 35738222026797) (lf 1153051255569743952) (lf 35738222026797) (lf 35738222026797)) (lf 7449976939) (lf 3178861)) (node (node (lf 85231410240267290920763402) (lf 130851011411976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 4899528773) (lf 16712114389) (lf 878307490923020316)) (node (node (lf 53328528777241) (lf 9445723834631716569100) (lf 53328528777241) (lf 53328528777241)) (lf 1098999269653364932) (lf 9445881521099733975230) (lf 954870336271843392)) (node (node (lf 12953444497) (lf 122058944790596) (lf 12953444497) (lf 12953444497)) (lf 105785658228184424664186958) (lf 3162395) (lf 131954281414720))) (node (node (node (lf 1171471) (lf 15838576691) (lf 1171471) (lf 1171471)) (lf 4362592303) (lf 139104396091627) (lf 3506553)) (node (node (lf 51129505521691) (lf 1152996279988125704) (lf 51129505521691) (lf 51129505521691)) (lf 1925325) (lf 2039929) (lf 131954482855966)) (node (node (lf 8264866511433774596240) (lf 140747018862606) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 15101239449) (lf 141304359002337) (lf 1135017070347386952)) (node (node (lf 1482931) (lf 129757136912476) (lf 1482931) (lf 1482931)) (lf 70925010313297) (lf 3359031) (lf 8486258964412544385052)))) (node (node (node (node (lf 4630585349) (lf 1080990369707769956) (lf 4630585349) (lf 4630585349)) (node (lf 1466519) (lf 1153009474127577120) (lf 1466519) (lf 1466519)) (lf 7315693637) (lf 3211591)) (node (node (lf 10403111059) (lf 1112518865097424988) (lf 10403111059) (lf 10403111059)) (lf 11806492703664705601592) (lf 9372026984762097385646) (lf 107214867136570)) (node (node (lf 18144022421519) (lf 9395814412) (lf 18144022421519) (lf 18144022421519)) (lf 7449862223) (lf 70926889361469) (lf 136352529055788)) (node (node (lf 11342766217) (lf 107762474844186) (lf 11342766217) (lf 11342766217)) (lf 16846151899) (lf 9482761497348356702400) (lf 1117015865977405536))) (node (node (node (lf 11208351879) (lf 98415686500364) (lf 11208351879) (lf 11208351879)) (node (lf 12416622745) (lf 1153029265336959044) (lf 12416622745) (lf 12416622745)) (lf 1108016365720846502) (lf 3359063)) (node (node (lf 1261025489527685128) (lf 8190993954647226564616) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 11953940565910847266882) (lf 9224480056518695862450) (lf 954870333587488792)) (node (node (lf 8191075032088930599054) (lf 76970512056332) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 51132995625029) (lf 1139548161054703836) (lf 1135014320561684532)) (node (node (lf 1958063) (lf 140748226822176) (lf 1958063) (lf 1958063)) (lf 9298167940976811344076) (lf 3293453) (lf 1144050657881211000))) (node (node (node (lf 122891) (lf 2023484) (lf 122891) (lf 122891)) (lf 33539064504349) (lf 16846266603) (lf 3309935)) (node (node (lf 102815008792731) (lf 9445426594857286320136) (lf 102815008792731) (lf 102815008792731)) (lf 4899528713) (lf 16980549813) (lf 1008913529384468508)) (node (node (lf 88521357631633) (lf 9445795892225754628108) (lf 88521357631633) (lf 88521357631633)) (lf 12618104422856248573974) (lf 70927023841377) (lf 1035935129564659776)) (node (node (lf 16174817449) (lf 655430) (lf 16174817449) (lf 16174817449)) (lf 140202699579551) (lf 3490077) (lf 1117002668415320136))) (node (node (node (lf 96217938927759) (lf 15973376110) (lf 96217938927759) (lf 96217938927759)) (lf 8523341883) (lf 1080994218402152652) (lf 3375485)) (node (node (lf 33537319477261) (lf 9445723832432693313544) (lf 33537319477261) (lf 33537319477261)) (lf 1794243) (lf 1153058410315284664) (lf 878307491728326696)) (node (node (lf 8265006124671490523280) (lf 8781370833098833657870) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 15101141145) (lf 141304358969537) (lf 1026937276360065108)) (node (node (lf 11363716799950966136882) (lf 130857722298476) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 12987084341976450695200) (lf 3506487) (lf 8486529180390187106332))))))
set_option maxRecDepth 524288 in
private def p17378 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35e03080d681b7018406d42cd85660b32168c2b305a119562208a6081b3018406c407d80be01f2100c1ef040101e602f8078859f0acc167462984ea297a032c05d00c901a602e806880d701740354613864e24ea201c3250805175630985d48c1319d431445f98cea17e22eec6090bb9173630485cc8c4f19f431346438caa190a31ec6550c79177e32a85de8c9f1a0c34046038d06180a2f5c6890bd5178634485e08c5b193c348400d8cda0032310c66d0c4117f633d85fc8b4319ec2d044af8cd612ba315c669095d18a633384ae85df18ac17746278c520bba2ffc62d05dd17f631382ee842317fc10845fb8bfa08422fcc5fb0421168e2fc8210801b168c00645a18b42003253ac31d00be29d20cbc4f3032d2a4e2788a92950b13cc5424a8185ca2a022aac4f10aa90cee15b833a858b0ad4162455989e21562052c1fb0149080e0fb8202887713cc21d443f89e610fa21bc4f3086d10e62798438887b13cc21e42c9856a0b221b2c4f506c90d5615a8354839b0ca40e64b358b0a2a8a532c2b514c92cce04981bd0256021c598c2fd03512cbe19e83c0965b185c2d84b2b8306138c5584355805a0c1c1aa842f05912ca62078aee94070e645014aef860e2bba593c2f105f60f02592c093025615040bd8015013e0aa415580810382089a32fc64f0cbd2c8e18382b5069e0b22590c1bd034e06a417e846b04a6021a56bc327072a101456b4ad986522b6258fc027060e0ad41a782e905892c761558b149637143c0d54b1980be16c42e2804700f202e408d8176962b00e458a410f81320c3c0878072962f00940d18186962701745894b158076089a547c30701322a3a587c2d500422c3c1984b13803a2c4a2dac6090b692c4e587805a9623042c2a04b0f8c6616e40324b0d85b60cc202dc2dd0661016602c800f00b52c2e15a8307069e00b41624a7188ce29c250bc52107652826019865c8ccb084425786650bf1073601f81cd0109280e1cb84be8c03084430986008bb319f42ec493b874204e449d492f940624e449780f71281280e50180f302022822501ca1701f6280a2dcc67d0b712c2615b8304858f0ad401682c6945f28ac28d8a2e94d307e45344a058eb61d9c2b18762927703a400a8082926b106c0c4425383f20a3c129492d925a03fc07a8103126924b649d810501fa24b249dc93b01f22812232c4b708ca10ec2504b0783f2094a582c0cd02f92c0e00a80ee8bc719542f145a58042107c2d24b018c9218ca57fc355069a118a57ec46b08d212fa57dc037011602122f2c6090bc9118e2328463097d2b860968ae081d70e840754af98da2059436b4af7805201d257ac2b9097d2bce18181ac95e300a40c14aef869e0f020e5c1cb15c5192633e864895db119c1824403872a154420183e695d7119c0d44ae9806e022c0414ae782060eca572c037011e020a571c46703592b861d080e895bf13d427883e08cbb007402445db8cba176a538c1bf035111ce29081af020a11cc538806895bb07ec00d4adb94e211ca56cc1cb01092b5e09a83e294ff0c3453f412f825e04cc113465b87f20cd21f4c64f0cb50f961f482fb07c92a8627882911541155e278855695ab07dc11f82028c5f18bc1774ad38c2e18ca55ec32f0b83170430486388b6719b42d94687957a1a1a32cc67d0cb109360f880d504992b460f8824c959f1a2434344ff89de091c27f4acd8726049406c46178cfa185a565c5c10c12186a564c6210cda171a326c64d0cf618c2308c6110c261a12563c0fb133d065e0cb843a8be326c448e80f3133d169e2d385f103fd088627883db0aae08841b24ac589de13fa561c0cd00a52a762778a9c95830d2425f453789b611e429b4aa389de091c54e463f89b62a8a2facabd0c7d16ae2d585f483ff07bc0ff455389e214242a9463b8d0618ea55acab501852afe0fb823b09be080a552c4f315492af6344866e9577183c339c6750ce52ae626d853a956f031455ac5a90ced2ace2848538956307dc11d8202933b03cc4ce4aa388f214e20a1caa30ce104fe09f822102852abe4ce80fb138d2ab626f853a955716ac308466389de136412084fe8b5b16b433184ae95532a542e74aa795461742552c41708752a8e34185f0954314442ab45f78b5a17dc1084045808a232c16b88cc953f030453bc21114ee173a54ec4d309fd2a6e25d82269533142425f429d8c160a722e9c2d5106916a62d485d2952f07e42788511097d2a56344863e952714242aa4a9188c206a22a0c39b01d114f62a084b10a792a3e0878a8d805601ba545c4e108612a261888a87805201c230cc66d0c310d7e276835e94cb00ac532466180560c2c03845ed8cc217b2542c197087929e616f8a78950706fc24d4a818562107c00f82c28b4b019c2dd85a50c320b0a325c65d0c9529fe230830494fb0e841824a7b8a4211d2033c05d00cd29e6019804880f7017c03d46658d06199230ec67b0c3917be10885ef14ef1a242fb4a75806a01ea2bbc2970a1215da2e1c67b0b85175e33d85d694e7176433e85c494e3196c32785be94df081c10482a094db0eac2658526849709d40f8825704950d6e19b835a8aef13c41ee85770aad29ae2798197044d29a6148851104a5299e194808894cb0c2c1634a6384f2054c152443f833210fa530c4431035297e1148255053d) (ReplayFast.packedGroup 6 0x46c05c8178970307345c04c25801e061a20bc417086d2e2618c803106622e240244b7385ce0cc45c4865c94130b7402d8b89141129e601982df16e629e2094c09f025203a2611c1a3013607b2610c42b084a12fa5fbc31506652e8e17a8ba280d7148422b806a8c0307c413e860097db007c31986310c6a185c30e85b316fe0b0a5edc31d059d2cc61708bed17ed117e01a85c30c3a117c03d4423811a06f42118071001e2cc40424423837a108a06cc38f01ee036258ec02306162c7250bc10307e20e3450b4afb803e0b8c1604ae995f62ba45ed4be180420b02167c61d0b8600d4167807906b22f8223bc30d060611dc1e34c1f80660b4260ccc1913e12cbe0788b2e983b17bc5e54c1b81460cea60cc31313cd081e11580c0818f02ac1ad40bf818e081c05f4c17845a13e2162c30b05892f060188319008e16cc5e042c980560b22067c0cf008d305619b83448ccb075c0d44415882a1992609c2e3065d050e0a1820098230c1c1644c0f863a0b3a606c2e10661302e18c832e981304943404c07898a13e2602c3dd052e15622fcc4e70472029c2fc4c03885e00b41644b13803e2c4c600c2e3003e011a5ffc31900f5072617082e71065071e0e381c9044d2ff6318833097f716e45fcc63306612fde20f82e105852b2e0108aca8b5706fc57144af8b5612ba5fac3cd06b52fce567865297e318cc33448eb85c20b5c4ef48e991d22fc447582d711e12fc617282df146523a617082db05ce23a25f7c31906612fb656983308d0b16ac3424beb86260cc25f4c4f309e2125a5f3c031009129ce1738031177d199e539866697cb004400780b697c7115c18b85fc8bb700c42ed85b697c3046c1f143c9806a0b421e1c3c305ea0f225efc24f04a215525eec50f04a52e660108b9897b7014c02a819501a11436011850c87b315141ec4adb802201ba035cadb00d50b3e01a82ce97b311840d54bd78b820cca5eac2d517152f4e01982ce97a32b4c1604b6581f6151e01080648a1b0c445b244858cc6060a23ec47d05ee1212249c493087d142e05381510189058e285850d060905160b1807f0289073e14185468267073c0998086979f0b541974bcd8a06151a5e5c4cb04622f2613481fe978f15d414a849515250a362878b07051a2a42150c56104f60a825e2c4910ab1193605380c084a7037c12943d7862a0cb432683d6978715ac11984f915760a825e0c63506612efe18c8331172201ea5dec45b09012eee284855697730e541928304976323245d889c289371294194849a976f0c5c1984b7785662dda5dacb9114e92ec61698bb113892ece1f7832c976329c44e68b3380662ebc52f4b2196662c825d7c61d0c62016a5d6c30307360e645d5c1a9166e06aa5d4c515077d2e9e22a851509012e96049813502f92c960858b2497470c0c23f4ba182160e6c1e04b9f86060f025cecb9b0b822e2a5cdc01d1733040403240cf97120cba064c0cf0192089a5cbc5db0b5d2e5600685ba81070c9c09a808282f704b40bd4b938bb618c25c8c5cd0c712e3e2fe8630971b047403c4b8b87f20cba5bbca5f08ae2dda5c4c5b50c712dfe5bf82d0970f188431a4b858b820192033c5c100cd2e0e1c786269703024c33d81c5025e0aac0d081e496ff111453c43a1874205125bec09700d92dee1888070827704ec041442385ee06a21cfc39f073a108a5bcc035063a01e25bbc62105dd2ba6574829315f52dd60118b648853146c1fd83b48523144414885548847108c21484be8cfb023433e4b738b5e187452f45cb8cbe172a5b8c11d0d012dbe1858af696db00ac1858b65812e01c2068c0d10196089a53ec5b10b721a0a206c40d077d18ae1848b648bdb18f431545c9871e04742e480d888c7118c53e40bb8176180432241b78bda06da5b5c11b00f12da6190812300f10d861b0833a96cf116c53e4b65885a2d1a5b1c031008d2b2e565806495930b44564807896c3106c1644b5f86222bda572c135064e2b925aec31b086a0b32565cacb05852d6e0c181870856080a59ec4a90a66120222fc2d1036610cc24d445d88be117459e4b59856a0c2418243a5874a09440764b5786421842163c309058d2d561918b09967201ea163c42d058d14d659c8a748a5b14d42968a03161212fa5a9c02d085a2c8a5a8c311004602540384b4f805a10b41644b4d80660b6452fc31b14bd2d2e17882fd08fd2d26041803d044d2d1e22d84a508fd2d160d18b43819a01425a0c1bd15212cb6016842d08c22cb40c58187167f08f41014b3d86960d4c25f4ac385a62b0a59dc61d0c292ce60d98a90966f0a345834b2d861210a424184dd0591176e2e180788b93176c2e4807894fb0c9453e4b1d85d20b12589cb2d05852c36066805880db00a40364b0581321982546c30b15192b360d981a894c30bb41d9442f884e10bc25f45d78bae0e3c06c800b0bf9297e21a82d08c47197c311493b804a068c028469181362c12344c2a916391a0e00e80648d0300c403c467d838a021a33dc093038a0ca40434611806201ea293c6110a4d19d600380788cdb067c0d2822688cb12d4232466b86262c4a334c3131619016e189805a8b4b0ac42d2466780c22b32160c2b105810afe15882be85870ac4161435b89da0d6a27cc4e709f10d76276835c8a9313a42a4454789d2151a06ec06101b9)) (q (ReplayFast.packedGroup 6 0xd261a4833a8253012404d81291596106c0668cc082530684024812f13de068c012809b025e32fc094802f127616ee58b854195aa060a024c12f13de04bc0d0804911aa32cc4dd4049825e15040248c9711e90126010854100ca16ec2d985b70b860ac402e803100922e540108b63028e04bc43d8a7113fe0c8c54f4541825e23546158031025e32fc094c31901e2008443e8879139603e44d48a71175a19d44ff8129033a316c62b841b0c6226742e18b6b0a8130ae09789ee834304bc4b9419d834206741134675837630aa06cc11d0cea0362659c021196533060d18c25127511de20d833d08ed2f3e1898bce997f272c08289f696372c6c5d54a9f846a00c43088079031e2a7a25dc4bb11f20fcc47f45d58baa030265ec317132932ee0ea81a8953f029c1408a9e972f047406c43d9829a055c5cb41e78366066c0f3439386460e4c09283d89973106c58b4cb782462de2645c433191532d607f896694cf299c4e24a8383ee060a233c4671505325e0108c5300c92e6662085c18b822e622d2c1f7192d04be60c812f0b4930665388021083e2cc462d8c18996732bc5f74cb18c3a16da657c3190c6618c431a85b90b8616cc341868102922d8a581c2e1160532b617282d711e532a624d8ca8825f06bc4e240c98126021c0e18409026a0f94041803f064e032409782ab1749115622a81bd035132ae3318188995332a41698b0d195a32ac4674cad85c232a2655c2e51953169465581af195132ae0d789c5004206bc20f8a7118b62612654c021083e0b0c30c863517de2712653c45708e12e5e0188b9693f704144fd4ca594e225d2651cb3b07912c3604d81a31619328627784f10b3931760108c5c97a32f441984c9f821605fa035c10500d52cbe5668610958316e430b8b2e86a30d445604c9d89d213ac2454c9b862e019a64cc2b900350e4622c83910bf92f960cc843c86c70d8c5f24bf38a922fcc1ff446b88d606a264bc23b044d32060108c80992b212420d8186866b0ff419a4c9381e626ea571c615150111965718a6908c90f9627a84f107c9324621a87ae96ff00cc00f8b7e952715e4549438b89de0e2a572cae51249323e22b831b0bf932361458558991706cc24c4c878836321a072c06101c917b619b85ed1829322620d8c84990f066c642c029030d320e00f8c8186262cc263fc01f1661319e00f8bed862e2cc23f3c06118cd016e5f6805a81cb0e3c5f1409f813e006a058c7e908921f9a042c08505f20bf4193801b035a020405880e498fb11a462a4c7b87be1662619c30f021a2bda301c30f1865168e30185a297ef01845fb4c798862138c0c140e5851e03940a04b0385ae0b944784ae9806e022c0118ae894cf03fc4da499d8022061a09dc0ff133900f601e813a827304e45818a6698ef13c427a813507d531d617586a298e70bd4181848088ef0c3423e8477090531c607f89c6935f26dc08289ae89770fbc1fb89048167024c0e280870266116c19484a5093a02cc0f584bb055a155a637c02100cf019c1984c6d87ba0f7c1c34c6385e2318a635c317065931a60198bec90d321a46224c67862a2fde1c985fc94970c5c1898a4a94230e3c1c68a1097af07ec0fc80ec96930b545f54ad589c62b52146c28d09052b661fa8bf694d70fd418a8bd685272f5c0324087864e04d404341e98026060a097c12f169102ce0e2832908b60a4c56c849d03d207ac04380b3052e090c5354c3d89ea02d4113428984760a22424c0210cd20b54434400d801a2d044244ad385862b4c5d94c378b820cca035c1af00d5172607b85c88baf01842eb4bd5899230f2599c31317a92c4e1718b128c9b08ac3264b2185ce2cca239c05d08e5126e0498b208527071424d414585260512263c22d098d141e13d8c3687930c741e4439d84fe141a099c32902650d861ce83608cfb0ca433e42c580560b12164c30b0591319626f8ad498c70bf42404c618836316a62fc869066121de16b8a5e90d32b4c1614535881e0f02006c86300420ac402f81f503e600d400685c70a6a21dc010886918bb0c645984c5b85c20b0c5698bb698b311842404b5580622d5262bc2e1176d31562718430972b07d40f98021172a151a629c5b918a52cbe5f08b2f0a8d30060198c00983f0c4c16e8c1e98a718cc5f74c51952206cc5da4c4f886a1f9a58cc0311631313618683c097670c545d94af5856e2bd2625c08d15b131261ee855696ef0b7c5bb4c478736042c5944c4587ea0cd25a7c309169d310e015834f0589310618c8b8a960f0b6c52f449f85be297a232c465160d126624f82fd093124be04c8a8887c70d8c1f1492d925a24ba61fc4e515a930f6136846f0a4930ee11c8c06898f131c0ff4c17898e305a61cc2950ab130de2b08bc38a0615222edc5db0d0529f62618bc28a0f141c2a44049803a00c453e8048977b12945de428985120aba120c2410405117e18e845e986b1aa400d4bf189aa13fa328c5cd0ca1035e034807d8b722fc2001c11d01e601f42e285b90bb2019400180d6976b2ed43344c33821a01d2618c1b315d52ff62e18bfc98130c846044c2f86320b9c198433387f20cca616c09b161930ae12781a6985300d452f4b0196020eca613c30100352e3e5c7832c972f2e5c02341798062007419886330c6218d42dc85c30b661a0c03c804701e2) (ReplayFast.packedGroup 6 0x20bc30a44e585b619a45c38c0e884b03ec15143e9806a2c1a1cbc857072d0e8e01a82db10aa2c1a1c5c46117b211fc240842b084a2c6c2878af5097e0e8c18240238046022c03843638632185430c85c30c3a18d45bc8c0f079e0cba0d2c9c5034a0d8c1c584e511ce00dc4c1803517de18c430e8b0707d1139659083e994e228b21f2c5ff171e17f41f4861508e20eac15f438b938a0694097891a86c728a4097893e834b0b6c1708a28833f00b40d4846b05ee11a409bc42f180612fc272818a80a7033461681a5033e014c09b8131187a0e2c3364053985a033404d83e502fa1a24154805306c619b2432c2f7173d036618c80d918810a8e18982a290bb2de45c88bce90b7116c1928b5890af00045984855970e2fba428c10915ed033e01980ce909f011c56085b0854f0c64151c05d161d08161538205054521362bd87c6909731145c88b68872f2da45c88ad8869304044e340f3951203ca100c4d104010c9e1cb8348828b0c9c63b40ad815a0512422c079110520fe17280489073170c2de4837823a20ca41ac11b162120ce18c80311726304a190c32100be170c2fe800916d120be1598c8e90570c64584480985d20b1a06cc63301b218c2403c5b90c6630ba402c31918fd1fee15681e48fe72c6c24140cf86260b7406747ef85b2117a311c2d918d112366148623063710d422b831b09191f1e24a82950aa90b2620d82c88cfb024c21340d98bb2170c06c464b95fe19f22dfc01f16fe0b0a2dec11d16f111d603485bf0b7a0fa43258a6108e91f160ff81070bbe17ca100c22b04011f0e07c896280b700cc18982e300b519f615a8307177108f60128187047a19b458a809e8c2301e44474403975e307a0a0c141172a0b4c58680788283086c20181110281100e5f786310b860c6403c821b1952100c2d581110366184441944038806196e0d985ab83f2069a201c02d056a2fbc31885c3063207ec5a6807a87b30c64308421f82162c8a10dc139043a086c109821f14890cd61898b0e839701c417b81aa829b05340a881490ff505363f9814d0fdd07262e186310cd103ce25e84b303ee00a43308431031501e6079885b0272044403c8851028220ec415821b043e0b9c0e4884b003e2a0420f861910d2316c31a884f10aa0cd432d8857109a100c5bb813c8393050441d81f903ee00ac18581a700e2074c0c14141828220aa0e2c01d05ce019a0a0caaf10960ad40fb81c5005a060c42a8add03360c5c0178b7281cf0b54024407990ca01e40738141022220da0a0c111043a087c0fd8041028220cc01682b50035039e18c801d05ba32bc629832f07b21a0a03cc11103960c640738079006220ba03cc5c303f207ec03c807b023606cc57980ee81cf07242d5811501ce21620e5c5ab0395174e08a8a8c8b5720f40e48b7710b10e861878b74839718c443883190665072610d821f01a604f408e81c903f207dc0d381d703b62174402880904ca201a0e4c1f903ee1f1c3e2885d04ba1f0a0e2c1f90b55039e10d821f03f207ec07383a117ad04e60fc8bd88223068c47a40f390b603cc21181c902220b9c0e5411190ca211441e8313084e07e45ce887510fe21c40e28307069e10041ca83c1027204420e4c423039221845a08879025e20f20e4c0370391050655785d3025d03ce10d821f07962af40a0867d10b203cc0e5c83503f2072a079c1f9107e03cc5358682906b00dc41c8427106919f633e887f084e219255ec037157a21c45d48bb30c6616e45cd84231079211601b882e907f20fc21381cb10892e6e5cd882e975300dc5ca4abd806e2c8c078810d157a2e56173882e957b0fd418a882f107a2af43414b77821a2c8a5a6c02f00352c8e1cd8bd695ab00140048be2955f0b8c097408582060212452c427006e233421388a5155e247c18b8b3d15aa115c59189e0967b30dc5cd4b2390ce21941ca834f08022bbc07886830b7e0fa459d4ad593c62b6431985b90d0603fc4e14aaf884e277a452c037155e2b5446580371832229256acaaf062e2b5448e801d05ce019c0d789c095ab319c557c037119e24844e982e5025d0396072863091f72d0447d4a9b950a105c0c34a0395aa0192213c4231536109c490434981460d22213ca9b155e2a6c2138b4d0c3e16e45338546884f007454d8b3d10da274c435830706aa2d4c591849f13de106c213861f08ae280c2dc865908e2019428a80f1069e0f1a591c02d16452cf654d89b513d6127c6588b9a953700dc59e803716422d0454d4b2b89522caa59ecb2111490d86051836096770c1c1aa802d1822106c213847114062ea254dc8d5153606bc4644b2b8a6611f256ac5b70c3a127e019849e955f00dc46743b580660c6c5bb4091806621dc59d8a80810b14841da40378936009401b8091037a021217ec2fd05e22cf254dc2db062e019c0008a5f97d62e1c52f4a4590fa21e4113499d85c20b5c522403d864e00f247ac025150521ee55780f9020a269240dc0f3135111de01085b90c2e019416182c101e211da2e0c5c1166520360808c70896b12d454d446790362064224880c859f30a44ff41a1834600945958b16825310cc23340498092068409482cf19722b2a33ac0ff13950b3e0978c93137626a408089f713de0e6c097802106322c5c20d82c310d2316c30a89fd13fe0c9420082cf13c9))) (q (q (ReplayFast.packedGroup 6 0xcd44a782b5147600dc4c7808114a63174523408184ba0cd44a782b5147614d450f82f905e6226415c830111361c642968a4d006e263c0408a468e3309744a782b51476008418082f309062ef420d8a5518b6291a19ac25d12560ad44ee8719139e03fc02e833513e51c6629a89be8cab004c00b80191869186e22486b08b7f2454378815b0dd116d60cb86fe85c30b8451d425d84ba27ca1b1c73104c21d0a12ec2b513ba004c12e8b7b011a25dc12e850d00262dec0468363195a0c6432a88f3003e16fc30a861b0c32170c2da86350d022d8c0a88c128cab0974286801316f602341b186550b7e007c46c4655995a00d442582ff05f2185430d8619138e170c2da8635120a2de45e78151180116fe12e850d00262dec656830105e60ae415a82c308362d1c23f81e1086e0bac38085af888a1dc21b1ccad0a6a0bcc50f88e512ca007c01883630586106c5a38a5f144d0d8e29a8a1f05fe0be41b189c71449097615a89dd05e62a1c04b88f70b5e32b432a825d12ee310431986310c6a185c2d989e90b7e236232ac2f3150e025c57b88f70b5e043432a8997131e320c46246558caa23cc46f8715823a072232accad05720ad400987150836062c0c3824103c2065c17586548e2b007c1618615135a20e44f4425d94ba293464188fe84af095c38c825d0e61095e12b82550e2924560a8814f0eb523de17988788b5f14d400b8a1f0b5e26046258427144d16be29a8a1f006a16bc18088ef83521fbe0d98bbe8b5f14d415a8a1f05aa286a29ac535156e23bc17980990136024c4aa894f195a22cc48a8ac3003e0b0c20d8035083e297c4af8b4712c114d655b88ef0602264404d8cad0b5e0c6429a88f317fa2cba29ac5350b5f0ad4477809b13222adc65682eb00420c0417c8a4711ee26645f38a790e0216bc52c81e10fdd26660108013033607a40c3866308361dd41618449194514d64c88ab705fe0bcc153899901e20cf44e7853513f5266616a831d00422f424c8c8ef1332024c4c8499991de026c0498a71118a263c590899891df0ad455a8a3f11de31d4009801716892ad60098017168a2ad2561c94f05fe0be41b189c712b923be15a8ac3195a28ec16e88ee9587004c00b8ac2958f0ad455ec8e918e92ade15a89dc956b0ad46568c749553253c45989610122257a553c4db08612a5636b874304c61d92232c0a904722ad427c41bf837e1192075c12d01d52a365f8848483f707ec0518c2094fb04144e04941923a0d2656389d4820725041a480ff0206248a2a4c96b093e25d21c2c4ef070912b62568548935f142426985730a7108261e68acf152a2f0c1048bf4928326bc48c453f8a1e14fa49cc4d508611cae396856b0e5520062618a7d09f2082455b434992720d244008940927326bc49c409f8072027a541c0a704f217da537c4c30ad213e22c4c5890a4d04f605484d88227044c574813c87870d3c1e1406997f601a248dc4d70a4d216e27682110c860d7a2a0c0d50a8112763398c168333125c0cc849c9003040c48d4399993210ea0b1c39902c60f1a3e2c3ad0f890e7e1cf885a86130c2464245e38a5214bc57a42ed85da11c22dfc3190c3a16fa057c0af06c9150613e8ad1024e178c30343b38c92189c5d383b287cb0ac41f2405385d210240294059834620042a0805894d703a440f4a5f85b6297a17ec2fd14fd298658d8480839307245bc4a4588c20c4418245558afe1552333c6671811290612881aa938f0b5430a861917b618d41f68bce922f137c1014309967e062a146c46106122f64216828c91eb025c2e948e785c62ff2470c1ef04f217bc3064285875605442af8284904315cc5dd45f5898a20842fa84f88c9b08cc262814f0c9a2a9c0ff4527848a2b121d7c159075e149c150460d899a2f221a3c337068d13661008aa7040d031605480c4817b08c42e8860d14de02f2120c4d90481030e05480c286bb02a419b835d1552030a43dc2e7176d21e60468a8685930cf41644861970e0b3241dc319062e244a413c14110c2196e32d821a8c5f115c191862e8cb721ac43d80791952044443c883b104e00c4171865b177d21fe43f883d85d22c320a0c87b107a0504435487f80f221aa41ec86b00f22c1441e487b837a16aa25ec139097a12cc0fc81f710fe10c443d818490ff07e443f4883811a198243fc02d150621ee0ea81a690f301e4079c09901e521de1718b8890eb1ad4438c5650d6112e622387a887bf0f7c14b80b50aae12e41b2486985c62f0242bc51315e91f362ae87cc900700d443b48018346009461280548fff076454847f785e60c0424147f585c631ba142c50307a20a145f9424d84fa093236cc3d1050a2f0a344c6d900351a1e343868910011a1e34387f508821fda343c449089e1ffa1cec6870739195632a8802839700a40e5485585e20bd41f3482f8372309c0d6481f90f6207c48d4823884e2382410c3d5018d203e4078a2f1395203e28f851d14811fe615a843088cf1fe4233844708a6203a40cc2b5102311e421845a589e20a2c2d247f988ce208c22588108cab19543fc88188bff17fc3db481f90f6245c07e8922902f27ec4954803902e207c22388208ff311344114689900611143fc45ff889e1c3223ac3b1075e1df20e0c1af0a4211d2040c2e1173100fe01f81c1010111ce22b84728bfb) (ReplayFast.packedGroup 6 0x3b409482b5002e1cf42b287530f7609644ec899112721bec200840f034a12ac625813e9323006404480f105fe0ce407682b5137e250239ec08906720d0e3a88259056a270219cc0890252020415a8991068626b419c829b0e7a14de13389c086870204332899102521d8c3b087670aba1d9428783390e62097c29b83428a33146450249918cca020415c82b7152e27ec505898f0ec626443b24a0b811203c409482ff05e613741e0853c93f7022407889fb14d105263a180f105fe0bcc15a80d5049a282c30383c70bbe041c0a4837786ee1aea4fdc2ff003203b451380e8935b26b42b585650f8126fe0788a3e935f199404081f709be242c3b385630eb6006404480f105fe04a419c80ed0be115de2788509097a2bd212fc0810cca02241a880f105e60ad412f87670ac61d6c4e0840f136203fc57b891c86a312f43b0425f8a1213c407882ff05e60ad400c8af509ba0f042bb89c101d2097c53487428537020415c82b5056e15bc2b2829b09ba0d5c1dc85190f3a13c428484bd06a10a6e3fc808901e2020417f82f3056a0f044e0829b04ce09644d887410e5e1014550493984b227ea3cfc6f701aa1d3a19cc4df0a1e14e2044c9af06721994094808106020ae415a8089086212c426d87190f3e26b43e381a88f3f04a415a8081135e022415c843109b60ce42b589be81130224009818a8da30ae415a8c548113295409482b5010226bc04486d106721e7c4ec8181137e15ac3d4846f0e3d24ae15c82b512711e7e04083bb09be2acc28c451d8f3a15bc3db45198a321e8c2b2879e8a3315bc2b387be898f1eec2b3879c86871d7415c80130312065c1a14339856a020433283390eca04a44ec851d13810ce619c86d1011219941dd875b0ec219943ae8013098e24ac3b144c78cca02042b1876712c20d0e220875e86731b4409482b9056a2a9c332812901020ae415a833912721c6219cc665025202043b282b513b2146428e83a705fe0bcc15c84311516138c26a8757077e1cc43b183ed0aba131c3b385f312c218f4200875f068627244e2844706720cdc1eb46d194ae199436887f90ec9295e15a80810252203c3fc89af137f02043de85650f82199438c8301137d29560948a1585720ad40098a0798f2061a4dfc1a906021f1c28881aa935f004c296866303151fe6094853c82e30ae43fc4089811204a40b880890da304a404082b50c9b2764308c51b13a905c629e86e48113199436b808105fe0ad400b82f90032295430886e30ade159436f86e70dc20ee42788bc70aee142425e86db011203a43688af514d2137c36a86d304aa281c4c1864d023a1adc34a81711429184633286d714aa04a404086110dbe159c4d786e68c23199436b8a5509a613bc15a840f0c222bd4120850f0da626fc36a4a5581020bfc17983c50dca0f1c2b583750dc5294e3db87bb0aba1ee251fc2f3002601d2516c3010351136605384d8944f0f7455045f1856a250420785f08ccb19940ecc30103b206a24b0c2b912c1289630d86ac8ccb1abc18086648bff1c443bb84510f55090e2ff87a6842b0ae410a8243087612ca50fcb431579286e26e835689270ae424949fb81aa281a4e3c9c70f82159c3d049c78ada15843d1498f931e1ef42b787a0937f09544e049ad8f7e15843de499981021d943b1855d0ad21d9c602875a932f1c341218760932315a43ad498f8ad615b43cf49778ee2065c3804961892210da2dac2b90b6a1d7a4afc45108a61ea24aac2b90f4a065c384492b9546061a123c2470f6d2456222870c921713c42848af491ff1d8c47bc4410eb91836114860c918b110435844b9918a12e43b748c58886231244ac76908861dfa3ffc013030d1cae224844b0ee91c861d586de8dfb0ad402782ea890b1dd43bb855d0ef1120e15a888d086a22521c5c72b0e4104a61c588f711fe0e2c2418479057204a421b8081090a1ffc46c86fd1212112448548d991b21c42485c7bd04da1d8a30dc61b0d31242615a8a29086a28b247fc38b090611e415c8129086e23fc548490585d60dfc02844858026121247fc081002607540ec84850e39120e1c582b9025210dc040830109061e943fb8b1b035206ac5ef81d503b21ed4385875f0ace1594228879b0f620df43b848f783aa2a42241c30105e6120c1c58081060206a40ed81d503b22f1c47b87090eba1eb4224844b0ace1ea43b7837d0f3123de15a8013002e110c22084450e021c3c479c2eb11cb0e0c02848c588821dd21c5c82705e604a446282f90715231615c8437056a223464888948a5b004c54644b38f6e1ebc123c4490e1904a609484a50cc612cc12381e889670c041798a9d158a135423d4213842612cc562412985f21294094882705f20c042528be905e60ae43d78197087617fc0cc87a7177a0c0417982b905f214b42848ab88e3b23143d946fd8e3e1c7422486fc91bf1dd4224877091b31bfc2b5870e918b1ec42b5875e91371ecc225871091331d543ba856b0eed20e63dd87b70aca1d8238cc7b90f6e15ac3b045358f3a1ee42b487b6866b0c040d5425d8f7615843dc4081956e097419a8081195a1dca12ec335010232b412e89e9057214d425284370ee210d452c805b121514d652b805b12110976040825d156e32b40974335856a0204175425d94e20ad412e8943010211b4554408184ba)) (q (ReplayFast.packedGroup 6 0x12c438e843111ed035607a8129010215a43ad80d5008a03d43b38409154103560a380d502da1a8206ac0f50dd21d0c28280810ad21d6c36b8a95049a035430286070bbe041c1d8875706ee09f40f8804501ea1d9c0408719031a17e20b9c0810ad2088c078814705fe00640b4817502e603a434b86b50d2608ec534869e8477029c14586af03e21414131827d049a150430283cb0bf232345e284950d5a064c34d4223844605bc0ba86948447004c00b80190dbe05ac61a412981ea1d8c040822304ba14d2022c0f50102150c0228a530252157411d876284bb05d4358423b81021574111c1e30d61081e11d8287055d080618082ff04460a1c42b4129808a03d43b280810a86294c0f186b2808b150c04082ff05e60be4022812907060df41bc86cd06de1e843318787077e1e541f0873f079a02a4115835b13ea19141fd85d4825314b402281290eed011629680810abe08043cc8241070214b439c837d06ea1dfc362822b0ede02241b6878d008a255416582e506b9011615a8013002e066c02b80448403140c040855f09d20224264820707060df41bc86c306de198c3be878b04021cda103c0810abe081c12e8279052a246c3be429586ea0ae42288703032e110c3c042798eda0dd43b4425d8a0602042af84e901120af43b68089057a13241c0866306da1af4399876b04030cdc0f7841d095e0802103c54301ea022404084c706ea1d5c0eac52d06fa1d7415e875481eb0224040829901ea150c2b084c7135a0df41ba852d0eee1e1c15e87aa81eb03d40ea87bd01020a64103889904ba114c46c42778e3206440c7871d09260e2a12ec7bd0102226415c819704b3111c38e420781ea07543de808105321c643e089610e3a112446c86fd0d65075629680f5011202043d581d5040e09620eac0f50f5602240ea87a1040f0df43bb82bd06ea1e1a0eac0f50f8225843d984eb0cc61cfc0f7822902521ddc0ea84ff06de0e0c25887950d9a2134054815b0e5a081c13b819314ed07563d584450e2104a63d5808905a60af43c384d709fe17fa07ac0810ada075409480f5138e09643e384b109fe0a7207ac12903aa02241ba852d01ea0df4249833506da0a5424a87c7180a156425885010a220f2c1c084ff04ba0a5c13c83390e061e0435f877b05361d1a19cc2bd0e121e94362878d0e960a6e117819101520b2c0f8885a84bb1c043b4876f0d7a1dac3a28771045e064426580a909da0cdc0f88275082903d6296808901ea0a6a094c1d5011204a412e837506720d441be852d06690d460448c0506fa14b41a887730e021dbc24885ae86a303d42488351057a1c2422587a486a322543c0433981122fc41be8335029212c427f43358ef21eb415e878884bb02042b680890572271c39283df04ee1e2c276825d17e2198c27f81970f321cdc26b879b03de08a43be8193057a1db41c186c30152307212ec08104b20a744e3412983aa02042b68129138e096439286f104ba0a7614e852d0f310a763838961088a1e6a12ec277010215b404482b917e2198c27f81970f321cdc26b879b03de08a43be84eb03260af43b68383066a1b0a094c1d501120ae412e837d025214b43fb8375053a198c0cb8381067211bc4ce87230dd61dc439986bd09d6064c11480a711c10ce63bf87270de61e9439c86c504ee13ac0c981ef04520cd65e580a70bdd0a7612e81d50a5a0df40448013002e0e04331837500ae0a7458187790e0225842d7429d8efe1bcc3628739029e136212ec1d501020ae415b825d0e521bdc1ba836d04ee1e0c3c884ed066a1e9c5f884d50e1a0e0454b822f031e1b243a7814f03e2096c541829c866b022415e829b86fa1dca094c1d506fa02241ba871b02522fc40f086a5057a1aaa094c37d0026005c09482b511d10a5e37982bd0dd9097e15c897683ab02042b582990e3226b40ea87510a221f1c51641d584920cd20c6c18d0922125438e8193071506360c680810e320ae421c871d032606441c581d511b1052614b8c4882530e0402b40f58f4e0af43c1408981020ad4094808901e2052419c80f506a2276412f86110f81097e04080f50a2e0ad4044825f0ac20a6a28bc08901e2052407a83510cca04a404082b50c9a1d92263c9c70ece1d942af875a81eb097c19c81490cca04a4040801301ea0f1459a892b03110f16263876081eb0f140a484d3011203c409482ff056a006429c850f01da27044cf80f513610f1620787f8868727044cf80f912390ce6332834306721d940a4808901e204a404082b506a2203a1a1c14909a6084e109890a86730ce404480f102920d4409482b5068627621a8c2ff05e60f141ba83c68687022413782b5145d0ce6044825f056a0a6e29b873e84bf198c0a442598f7215b43ce41498292022419c83430292096412f829b03ee137c485425f8292020400c808901e20bfc19c80ed131e1cf42f8414984b2006404480f105fe0ce407686650252020415c82b50ec6097c38c8765152a27644b085170a3615a438e875b02921ba414b83dd0aae12c421888fe84bf19943b1825906a2242c26d875d089e11042da42598032022407882ff067203b415a873d1282199412c87530e621d8c04087670aba097c3b247538102199412c873d0ec61d9c2ae89af0ec91cf64df808884b3020433285190032022407882ff0672) (ReplayFast.packedGroup 6 0x14c413e4209815e015417f82f30d2a0f0426e8209010214ac0d5869d04ce09f616582a8849b099438b41ab80aa02bc295853105720adc0fb84bf0432245a0a1c7850f0211043bf40af80260bcc03880ae81a714fc0d540af8d5e09f4040814301a6015415c85850aea0ce414d819706ae02ba0bec289182e13e42628734815f04f402a82ff056e0be41268bdd02fa0f9c14480af0d621ad434b86a506a21a9a126c013002e006461a86b10d6a1a7c126869d073a305a1abc1810d621aac22086ac86a308cc2fa429b8286004c15a8017143d09f609e827d0d420a6c354431f8a3a1d8213ec05509a6082615786a882870464069c13d00aa034c0bf831f0ab6082426084d309be040c37181430da5082618f813d01a608240bf884500aa0bfc17c890b0d521a5435a827d049a2b7c442427d85720adc13e84be863f1aa4040813d01a605fc1048055067215bc1a8828b0ace211402a890b0dce0c7c3c443518102015426e82ae867304f4350431f875a26da165c4bd0d5d0abe09e86a100aa159c357829d8aee1ad214dc56f0d61034e09e805505fe004c00b80190536034c5eb83a50d421a5461a8159053a1a7411482670552130426e87c50d490aa600c8013002e30d402a82ff05720adc17c890b097e1ad456f824d13910a7600c8013002e30d402a82ff05720adc17c8c3f09be1a9448584bf075a1ad456f824d11390a6e40f8694852b1d641e6876684b3207c36d413d80aa096409e427d85fe0064287852b01da24b209ec0550112196c09e84dd12161ad413e82950d510a5e269890a852b015415a82b7027a0ee450d413d827a1a92144c4dd056a0adc1de835684f30ae415b84b3048613cc0ef84db1531077e15c8199086d04f60ef805504f204f414486ae8517134c358428980aa1424278819b05720adc25e8491097e1ab4269861a84f31ad4357805505720ad413c84db102109e619e827904fa1aa404481df03360ad40098017120a041a143c0890a5a0df4083427d810201542b181690d6109e602a82598b1a1aba126c2590499077e34c81df0d5d09de3dd84890f5d0896112821d0bc509d63d484490f49098e38384450f3109861e583d1079a1be405a879484bb1c3c220870884b30f2c1e680b50d4d09361e8869683330c04009801705f200640cc8399092d07f60fe8362848b13bc2788596847b1edc3c884650d9108b615c843a828708b40a18c16816b0adc05a8364847308e427c423b847208c43b1422b808a156c3ad87570756063432983fe843f130c232421594720b6c51e4211897225543b8844d0f61073e24481ce8413004c00b80190d4230d40ad8692840f03d415b80b506ca101c63d40f581ea01143b2405580aa1abc100c3011975015610086b1158e004c00b805484031acc02286af09ee0ae4253843714490156472805483ff0f3c3cb41fd84d2096c39741ef84ea096c14f41d5851608020c6c55f041105d611581fe82e70084161416f8abe1b620b0c161051105a62698588827b0a2c54940458a2a0112098c1f7047904a60a388a481ab0c7c1c840ab843e2c92037c2b9032d0116055808101aa011429a81e30026005c00c86b10ad230d2022c13106fe04c402280ab056a004c00b81df03c604a2022c0450f7602ac037828b055e035410a80aa8263035409887b7026202ac03780450f760a2c07a8773055e114c4cb41318156077c06a813112c204f43878701088e1c2a09ec96111be2584229844b0f6104c606a804501021efc24284530e25041e35586a3057a1a9206ac06f0156091402280d5020e1eea06ac0ab01aa077c0f186a303c60ad4009801711e504a602882ea81ab02ac12282d301aa04a429684bd09de02ac037804501120c0417f83350e82135c1038856825302ac037810785160aba06ac0ab03fa14b400981df031102ae02280f50ece02ac3b0852d12c21d743af844301ea02ac04080d50eb604a409882ff05e61d541bc8757077e0eac08383fd13d5035605580f506ea1d5c0ea8088815703d43b1808100de01143b381310e62133438c822d0ad21d6c0558aa10e86098409e80d511310526092899a827b0dac2098759074e0dcc3ab81ff182a18f42f940ab81ea02043b185690eb604c4398822d099a07bc022876707960f6c1ee87590dd202ac09e874304c2052444c816f06b605a20b7c0f50ec608b42d3864082d30dcc3ab414981ea1d8c0f7822d027a1d0c05584e701020524322860104ee111c2da41498156022416b835e827b02ac07a876309ce020438c80450ece0ae415b8511152e0a443e3849107161c7414081930422190c220835b0eba13843ab41318cc603d404080450ece1c643b189610e3a23fc0c0844911b103564b0825880df035433180f501aa01bc0948147020d04a6296875d01120dec3ab82bd07061d52083c7310a5a1d7404486bb020e1d5c15e875506de04f43ac41078a5a1d7426b837909fe1d5422886fe80df035417f82f3020e0dd40b783c702de006400982f302ea01bc17f816901d20fb440f8222820f041c02281d90f760aa406a82450026005c00c8a710aaa1564094882f096904a617f82f902620f8a083c04503b21eec538829081ab020406a8107025215a402281730ca9041e0f181750a69035604081290ad2011407a82b9056a1c643b3875b01aa26640a48491094a)))) (q (q (q (ReplayFast.packedGroup 6 0x14415a82eb009a06ac0f040c383e2014415a82eb009a034c0d580c303c31b2c362844f0d71030e0f8805501a606ac06181718e2205c43de40c383e20dcc06981ab01861dfc3c2844f0e05030e332823b03e20ad4175804300aa03d42c0836b0356156c0f087630f521efc3c980c30a0617443278bd50e3d07860f880d306d606ac0f08705089e1e320f0c1f1056a0bac26580550cca03d4021855b08c9073e00f8868835b18c45a441ab80aa199407a81ff03e2015402886fd06020bcc24081ee8313015433280f50ab6130c11c84f904661aea0bac37903e105c622787aa82cb034c0f44161952e06b205ac38718da02d20aac1550f0e1b941d687a082ab11d439086da827b077c2594081809a0baa03fc29900a20bfc00c809502d60594074881f04b2088c57c86b70dce0a14372407585720ad455340558026015403a866500fe020428c83c5166a14b4655407f8cca01d403f8ca1027a11b410d85e2827b01d402a866500fe06ac0f880510206013c269801302e2061a076c275089e11143d8407f839e07c406987fe80f31b7c36181550eb501d60f8837d03e2015403c807f02c200640098abf05e601d426f82ff107202041018219027a143c29580ed103e1b820b0c01309be08240c380d38dfa014203fc07f0b0e162c03c84df07760c0406981f706020bcc23f818104f101fe03c83bb00a205b40f8805505fe004c17c8081082614f41be836b07d6058441c84790dfa061a03cc2b503e20bac0288079077605b404b811880f307c41bf866500f201fc28783730db61b4c36b86b709a2084c11481750be616a4081804301860dac36e4103856a0baa03fc07900fe0bcc0098103010214ac03a881e820707c4332805503c20df441c407980fe01440818189097a092c435885900f2059c3cf424b897a1b820c4c1f1056a0bac0f88051009e199402a82370496020441c863f0311092e02a858b0332040c0098017003220bc125824d856a0bac0f8424b857210e42c5823703e20934028410380fe2cdc516407f85fe2f5c00c80ed0a1e08dc02880e902ce0c0417982b9002601d4125807f15ea136c29881a914e2040c0e9843f0d0d01fe02882ff003203a40b3824b0b160bcc009807517ae03b4287823703e213cc03f809d049b013c259407f8602014417f801900fe03a2125c2ff17ae0064076850f046e199402a80811072078602881e103d108de27784d315e9088612b8743049a1cba0c4c0130311084e13382550da901561808055178e06a202ac1f100a21bf4109822100aa090a110c013002e006410e84bd073212ca109c4d30ae6084a108c2ff05f215341f04205899a1834342852483ff01440f084a903dd07c6475804483df1b440f441d982b21eda0e7c4db041106ae18f859d0101066e15c895f097208444aa8197089a1c3a0bec17d0f4607fc37d417d82fa1bc41e686ee82fb0f441ea878a827b0ae415b813c82b30ae422984470e1a065c3d7405589b6242a022c0450eda19943aa877300aa1dd42b78233010202bc2ba877702b205f4307867314dd05f60098017003207bc1028a630e8a09bc375851104a61a220acc7770eaa1dd4119856f0026005c00c815902a61a243758a6f0cf22aac0f7874502df1444129407f80fe06a2057c7550eda01543ba856f010208cc009801700321664057815902a6056c34486eb0d7a31945ee873302fa1d1455d8628815f1de413d876d0eea15bc0408233097a014415c82b5054a183c3398c070ed2137405784f50bc6078421881ce815f182c567860f0ce61dd43b583cd095a13e202ac755020e1de42b38055010216140578776820f12f42bd829701e901562b380810b0a1ddc02a868f15561a2c327850314da1da40b782a102b6041a0b7c231020f0dec35e40558a0e05bc1e583cd0dd602d43b540458ee6066c38081ab0eea08dc022855b0b26162c2c087550eee1de413d84c309f219e45558106808b066c0d58775008a1ddc02a81cf8eea1c04227876e83571c0402884bd05720adc277858f07020db402286bd0ed61ddc11a80a909da134c48584bf0ef21404287874503e209fc0ec875503b61c8c38d818f0b46092a0cdc19b0eea163c59a80450eed066e0cd825f09ee06ac022877700aa12e20d5c19b04be01442ad85930b1616043aa87770ef208cc261850309f219bc56781cf03a61c8a083c29f015f09b438d405580a212f42c584db0102242c3bc856503c61d52028c1ab015e041c02886a50d5e12f402a84dd12160ce40d588750101041e1ba828680a30cf40d5808900a202bc11083810516041a110c051015e09f41b6822105160cf419c81ab011202043558335057a15943ba4221835602bc02a82b70a120882145c3390356020443886af00aa136c14e427d80a20cf40d580af050e0e22028c0af06fa0dfc02a805104fa136c355427d86721abc0d5808100aa0ae415a827d0aca20443d4427d8d5e12f402a890b04fa1eb2028c2b9056a004c00b82eb00a2065c46286ac85131d8c47f875d089e16d213ec6af00aa082615c8818835702bc02a858b0d5d04f60fb84df097d02be09e86a10026005c00c8c35015e0154157856f051502be057805504120ef435282b9056e0204298852b03561a74114827d04aa1a7c0fc8bdd152e12fc34b86b509ea13bc35385f50d6109f602a80af0a56) (ReplayFast.packedGroup 6 0x114044855b00a20ad43d887b30ebe130c119806f0f360bac27c8043009a19dc36385a902b6142c06286f5040e1e3a037c0170f62012c3af8233008a02242ad80190f66130c009836b0f1e13e4338863b068e0dcc3c0404f8272015a00cc04b00ae005c00c804f0ebe01bc0fb81f90e7609543a6406f802e013c037879b00ae0114044852f05fe0ad417c85e3121613d456f87b50f1e0f34449406f802e013c02280890b161eba027c057008a0224112822c8097015c022808900961634112804f00de2a94121404f808a0224025858d002e1eba025c057008a022418082f30096160c240404b8026014415a80810096015c00b8013008a02242ad82b9056a0bac021837306ce165425184370f621ecc363821f0f1d012e02b801700260114044830105e60ae4025847b01a6128c21b80ed0e15012e025804500260224028804f00fe164c09e407f80ae005c022808905fe0bcc15a8595077e128c03f89d513a6105c4d883f90f3501d62498a2c80af004c0698a148097040c0094017802e10cc00980ed01a6097200cc04501120ad444388890bc5005e0228089002e07fc022808906020bcc15c82b5056e0be4123848109b6060400c8be90332178c2bc8a970442221a00cc0450112014424189090bc607e40ee8220802f004c02886fd03dd004e00c8201017e004c00b82db056a01144e8401780320114044855b0e021dd4395844f0ee21dbc2498961082e1c8c3bc848709460a0c03a86d10eee1ccc5e6849d0d19004e00c804501121644083858f015e011404480190b1e1644083858509de02fc25e830105fe0bcc15a8013002e0be447482db00ae13ec06680cb06f60dc457a840d07c2144c51a8a3702aa05f406f828f022500663b981d900321dcc022808900a20ad40098017070215f447481df033203d200cc0b7008a022408b813f0096050c27d8af50032153c0ea859a80330ae405b8117027e0114044814309f62bd405e84370ee6022c18082b7003205840614019816e045c09f804b008a022400c859b03ae014200cc0b7022e04fc15a877311d201440098017003203440e9805680330bcc09f80b7022e0114044814309f62bd42a682b9056e2a5c2bf804b017a10dc15a877311d20bfc20680510026005c00c819500ae226c06680ad01de090402282b503fa04540aa8a2a828707643b9413f8ee6011415a888b05b6223a08bc4f50709012e3b9804b15ea08dc26d819a8097011404482b90bc61dcc02882b50026005c258850911d210c40cc81df009603d602b808b03a6030e13b87288117011415a821480970ad447480510096022a05bc773008a0ad407a888b016e0ae4009801702b204fc08b88e914321edc06684d700ae2bd40cb80c30f5e2a2c22187a6827f011415a80f5111602dc15c83750336138454580c315e9045e02282b501ea056444580b7011228cc3db84d706d22bd41088a3707ea1e7207ac2db017d030e022808906020bcc2948480817b011405e8088817f0ad402289d2817b152c0cc40b7808a0ad4446877305b62242022c051008a093402781f0816b0fbc42e407986262f3c02acb8705a101160d5807911d6011402a837d0485015602a866501ea01e412281ab0572167c2cd84fb011610ec21b821d0a962bd2045c7a7122a1eba03cc0b502ea030c33280b5020e13bc25e81ab00aa03d42ad84fb15ea14040458079016e1e243bf87030f0e1d5c36d84c9045e04fa05bc665017e022c03c80bd00aa03d405a858f02aa12f427781f109f62bd428082ff020e0be41b783e105e60efc2ad8117099602dc3ac87970dba08c409fc26f075d045e3e0826113e902f60ab815b0dad02de03c808b097a02d427780550cca03d40f882b509f62bd428082eb00860dbc05f858f020e156c05b8767052a08aa05bc231018a173c2e8818d0c9e1b9c1378a6c80f3015433280f5016a163c0458155056a07c4175804306de02fc05c855b0eb61df403c87a10f161b7c265833704de0d1431d80bc8117015433280f5057202d4083858f017e0bfc17983bf056a07c417582f906de0f8418084bd09de13ec57a8513011602dc08b84a7086d045e37a87b30f6a1e04142879a816f014415a805503e20bac08b8019002e02d41b780bf0172199407a858f05fe0bcc1df810705f20f8418084bd09de13ec57a8513011602dc0be809b0866015433280f5016a163c17f810705f207c41b783e109fa13bc25e8301143a10d451181c70941022e028815f0115045e02a830105fe199405a8107097a13bc07a81f1056a13ec57a85130b1e0be41b783e105d60bcc1df80bf00a2051c2df808b81be04fc04581168187034c0f840bf80aa199407a80b50b1e041c0d5855b03e20e0c1b783790d9a1b0c36786c50d821afc26583ab031a140c33f841f0a4502d60d58051056a07c406982eb009a078433281ab051207c406980c30cca015407a859912c206ac05a815b04c61e6a05ac0b503e206ac05f8367028502fe332823b03e20ad4175804300a2013405f805501ea16640b8818902de19dc3c585a9018905c60d5820282df015433280f50ab60624400867704b609bc2d480c50a161d2436e816f0ddd02fe0d5805502e102d60f88051056a0bac026866500aa03d42cc833d016a010c0d5855b03d216fc05f86771876080e076870e817f16a405f41e983e2)) (q (ReplayFast.packedGroup 6 0x187431b865f05b60c4c21a845714be2d7424583d315a901e61a780b900a203042078b290b9e0f0c4328b27070e0e542fb816904e605fc410849703b61282038c0ed13250186049806080db039c06f40618cf604cc0e68329025606fa01dc3f902020a4a011c2db004630cc030402385b6008c0368143007501b633486310c3a008c614814a8077008c53880d880730264084806c804700a4189807900862df404b850d00e203c417882f705b600ec011810900a20fe45c586310c3a04fc614803913fd008e03c8097005201c417b82f116fa03c401b8023062600ec084805107f22e2c31986490cb201fc20f8b3101a600044b38a5f0072273203fc313171618cc32c864907f200dc03f80bb130501fe0d1850d006a053c5df407980460c4c03f808b00a20fe416d832f007618c42e1861d011a040c3118311027e32dc61488d3018a01e2046c08d13b203cc4b4408d85b60c4c1fc832f0c6218742e18cb7185201e44ec808d13ad022e497809900da042407a808a80ff008c189807f018e31fc0a6407f8cd218c430e85c305b601fc0288313006a01ec61481b315d601e203fc46d013201b4084813c804701fc0a9809505b6014401d8137165a086c185802310a60ba458e83530696299457e8a41085d04de59682db06260fe419786310c3a303c1ac85c3006a01ec0d98c2904360c2c0148af715d606a423581a711420c0c23480e1026e0d2c19d415380fe220c16d8313160a01441fc832f0c6218745388b2d059e054a08fcb2113fd01fe1858b750616055402882db0cd218cc31886490cb2170c30e811f11062bdc5d8896701e20b1465b8c29067a272421489cf11922734253807e82ab0c2c16d88510075050e01b896e811b0c44062406180c20c3c046814310f2258a0a1c08d006a055452f814314e5055601a808d00c20c3c543809714e2297c46e408d811a01841878b750cd218c430e842302a9053e0d98c8515e231f40d4408d811a1c54028408d821e0186045805100c200ec33486310b8602344b785bd134903664688b2113f1022e58280618076022c4ea403b80c2053c02888f5011a03641898b8b0c62170c4638b2114e200ea06cc061029e02341898051171618c430e88f501b205565388152811b02342e9414f960a0186045806100a2267c06c80c680c3018409ec099150e0bdc089c029175612c425b843106110186045831300c2267c582888300a22e2c31885c30c3a04f40198b2112c600ec4258112827b2c14028888308da086c2868311116e20c401a884b07d204f446e839f168d0186286831106260acc030838f029e2c144418b6f00a203c41fc8b8b01b218cc31883b30c3a12940a9c5491169053e188808b125e21e402880d912d102b61fc8050812b0254330408b815a022c0288313134a016c60688d10c6200dc2e185bd12dd02b6045805106260fe45c586330c46192432c80ad027e107c069814d006e259a0a6c423116904fe09f80370a1a25ca09fc8b511aa03ce1888878815b0c4c5c586310c3a170c1fc802900ee00d442580d907d200ec4d388c7064a025c5be8a8701e20bdc01c408b811602b40a6813f01e60acc0a78457176e18c43f3896f019227d20a7c09901e621cc4b78b8113f1053601a8099150e0bdc477414b94e227e2056c08b062602b40a58c7f118d052e04c8a8705ee00dc4b1803511dd050e61889aa815b022c1898c7f01160acc05a8029013202b40a180371949050e0d18035168630940c184e315621fbc0f240ad94e2235a045c05b011627dc5a888d08117016c04c8a8705ea0bc403680f1125e272c46a89a9006e0e3c4b980ad011628044fe840b17b606b209fc42312f104f646d850d142504e623087f282630424570412194e2264a08fc3f90109045e5388a428227116c252862b08be0c945064107883e034a081c31300a22e2c31188d4807725d42de89aa8073068c31886390b86179453a81b303ca0a640ae80b9127600e401d8c2503062a942d284a081eb0b5416e88ec817732e4069408581a60b24042407993b60fe401a805f05aa2ccc03c885d109618cc31884eb023e048430b85c30c3a29d460781930176235a077cc8901a503b601b88fc81a7148417680d281bf037c47640e5884e22d206fc0371315034e2908ae6819f13ac27682cc818f108c4b440bf9182109c48340bb8566007c0678afb009e02ec063405780c22e0a028c9b300a202fc5388056817f00dc4b2409f864a02fa009c013013d034600981628197004c52240c580262d9a061c013026102fe0098aec817b004c23140b7802629fa057c0130609006e009801a80df06840f2405194e201bc02880af11c502d60728bb6815f0e8c45c4057806a015a056c51f07ee2c04605408b824a02d2044c46114c101fe2a8807e810325f41f9898080df29c4037407f8066170c30e8bff1916307a03ac0d50bd901be4d9803300af297c4de40558b7218cc43d4051806e208c471404f83e607d42d0404d80260bf2025c14d02a6053c0a587f0808b0e6c626401986260154334401784d20812009c0130482005a009c1650025005e009804d0032012c022808900a2165c1b582b5002e0bcc180805708f6013c27984170a962bd4260837f05d6010c2ad823c80a301d400b404d802e006402580450112167c4b08598802f006402580170026) (ReplayFast.packedGroup 6 0x198c5f880750022308c47482eb009e02540b6816714d61ff204ac815102615b440e406986223162027c069009d023e00e884e80b3009402c408d80be18ba045c5ab033d01fe00f887680fb0b8452340178fc21f443f187d50a06158400b407985a60b1c474405b80b61f8203ac52717e207b2038c02115a5013e02789f2802300440c1406f84ca1f4a036c7d70fd215943f64069902e273a033c7cb0f9a1f2202dc7df0aba1f8a027c04f15962772027c95d1286255c459801f15a5011e08289c28067047409189a6804f1f0c4b340238246052200cc0f913450056013842d051a2f64127808c800b0064189800505ba0054538801d00ce06bc00c8b211399005600c806d0066016c0118b5300d2005406c403380d2001400c801d00660b74011805d06260acc504866b0662100c3188635086613ac0c8861d009e16cc5e9804706b208d4054862b01e2086c01689f712e621f41838329069e01e460880d110360c9c217406980320b74189806914e2001400c831305ba2e7402883310c62187424d854880b7047c00cc2db14e2006400a83a311ad0066011802d002a050400c806f14e2016c41688c308ae2edc31986370cb2197c18d807f14be06cc45f802f033e006c05180a10116039202dca710936016a037c015116a29c400c806f00e219f42138015037a021c03f88f880df29c402d80930032005415988d7016a01fc06a88c711a603c4309405b802a109c46b4019802a008c00c8b53118229c424d80be8033005446a8023028200b400a862b00b601c445e84270cfa2a6c21a8c4f003203243f284a90975016e011862b058e00540028bb1020a035446b4023804601f4036806f00b6126c4b4406f800a008c02d80b70d0501b616e831300d30cc4002801d00660b7402e8313056618c431a85c30c3a013c2d98a7516f2033c32e8047031e029c14082350bf62c840db405b80b6008e0348005004601dc0738c510047001416a8015004604bc53880bf120e0014073809305aa005421a82eb0fba1f6c2558be5150a1fea011c023000a005403682d500420c4c1518bd101e20cf403780ff01f20144463839b008a10145a0808e80df2d0445d406d800a0c345a3841b1091008e011806d00de016c53883a31485008e002806f0046016c53e406f80de01b400a88cb00ee005400282d5054e109407888c700ea04bc073809511ae18741e484330b862de408d8a750366116c252845f09320bec5a58c6309e214240fd80e880eb0b5400286150c622f841d68bce80db00140368075017a2624060866b018619ec095834881872c8452140c180da02f44c48427022d02f60028075004601b453e40b38936014203ac06900db209c00282d5025e01b403a80230166039c05e8093113e2c845c08a5a817b0b5409780c700a102ce03a806d16822c84090407580da0b54002812f002a23ec45e406d80b6001416a812f002a01d403688d480eb005445a406d800a0b54036801501f6231c2e08051012604ac05982eb007e10f43ed8435002a235a036c0050b82014416a812f104e00542a385b90c662ecc03a806d0192240203ac0050a8e0b542dc863317661704028801501aa22d405980c9120501be00a88d080d3005446540238cd6001200ac069006a008c00a81110346001416d83a309ca2ed41ac81b300ea014404d806e80eb03fc406813b1096031442f8355017a2722034c015000a00dc0118cb5107a0142011c02300ea001418982db074601a40d78a711399008e01b80d51949005600280751902068c012802301ae030c060809b168606941a18015020a275441a81c881830304061c00500ea008c06181a481af001403a8c81006e25a2061c1af01ad03060608005016f014407f89c080eb00dc03a80c3074625ca047c32b016d01d6061803700ea03045a983a312d101d640480dd0186001402e831305660b6c52f8bb7074600bc00086330c62185c30e8b5d019e203402880df12de2754437808f01062f440b989f5099e107403a40df800a04144e08095800a041418982db176e18c430e80cf0c66185c52f800100ce0174159800d17a205cc04a83a9067e107431384590b5a179c0d840dd8186035600282db14be2edc0008b84818f04044fb40c3818629c44ff40c39012030a062c0ff1399030e53889db0183068c0128c95000902f61ca8307017a192c60d4005800a00d40118a7114be24a2002c00500462c8405dca71125100160028147004602ec4518a71084e22c205dc023006e2432052c4e909da0f5a04ac42106820afa046c0c3031500661638373169d001653880231252001400c80508117101459d834d0149006600c80370cfa008c52f8b21005e22bc041807f11590016011800501163144489408b800a014400ccb210032033404d893b005e297a00cc0230746228a002c00500462c84494400580a20064002803705b6008c18988b116a622b421a88a915ae315c1ac8860800b006401b83a705b6008c1598829104a22c45a988a918ae297c31986310002001430b861d01aa316c1608b5d099e10742f6401980a2008c00c8ae5004622c44568a5f005e19f4041401980a200dc16d8023062622c4455843507de0e345d980190c6618dc31880070bb2197c30e8b5d15222f640d98be50492123c2a283d51166037420888a70256202a03fc6690c62))) (q (q (ReplayFast.packedGroup 6 0x68c0128015162e281c25b8419175500ae0d180250b750056538800d163e02f4015800d000a0052015c0b100562db4006402b800a01c44e1847313c9009e2e5807a801f0c4409c400d80aa0034211800d168200ac016800d001e009c1718031124e27f462286330b7219d42a34031814e2abc492402780ea01445578027062a00c420780610562211c22a8a81015618545fb893680632abc207803101560244420403188ae2abc04882b112621f9c5714027955e2524048806112b5003e006802b001e00144f28005155e04a4538894c801f0034016802b104e003c53889bb003e2abc5f6893c801f0e540498135080a05140138083007a00fc0e1800f005e067411382ab174a02e411f89351625009e0498086801b00b40068027061e00a454386031522076c04440278056009c052805d0019009e051802b005a0034013810f072a1004028830f003e0b8c0268031021a0114039833d15222bec0eb81db0c2e01e2018c005134227a41fe8836804f00ac016800d004e0e54187809f0161009e6338074801b00b401582e30062011c0248a71015200340598027009e25fc62286330b72151c07f8984809f0b8c024802714e202a400f8c5b18ae106c31986370fea16e43168547165601fc65a898112f61514027407f87ea0202013ca7112fa265462b86330b72151c07f89c8801b0b8c0248a7101520c3400f800d06622f44319833d0b72151c2078ba1004d0036171804914e202a40a3800d11ce103c03f830d003e0b8c62d8c57083618cc23b8ac1076e02145d14067861a022a018c02d00560b8c0238049000a29c4018898d05c60c341ca8c570c661004560403185c60124186839505760c6401888e70d02019c04e8401011e014417581510fb1019e171831900920c341ca840515822fe2023c0a100ce00ac0188319008d019e033802b155e0304538891280cf319c015402d805a108c03340a5803e25c418a80a481832014015406780ce028a05fc10902f50296598897280bb01740154067805600b402ec31900cd00b6538805d005a2d0403a405d80560174052897505c6012418c80b391ce02fa03fc31900fe073c4408a9e814b24a402ec317005a00ac00f82e3056202cc02e8049001a315c62d841d084218cc31b87f517a216e432f854701822e745b28105067e0eb41d4862708b206c42f485e70c1217842f584e909d6082c106820f014a049c2478833036903061718c570c62170c024896f017f2ce41ec40b3805600b448683170062011e023892680f300c42d885c517ce079c5ff40479672239c03d402d805600b45578005008e2532016caaf107631fa015c05514e201e42118079005a01f405e8a8f00a200144b5800518860b4c4f38319000a00ac5db86310b86180c5b889a080f329c403c408b8a6612a462c407980f201f2042c031062e00745db8bc102f218c405c81e30b862dac0bb4079805a01e405e849b16a6014400289e7000a04a44f24079805a209c04280790146001404580b3017e2d4c52840bf872a100457780f1018102ce0028b531295022e045839508022bbc07888070d05022e002894d1082115c539887b036618cc0458659069a100459d4079817e292c03c4085805a021403880b3000a279c00e8b0b05a6326c0d78bb0816702140028b5313c9021605480bf00f300145968a49038a06bc518402d805a015600288cc805b01f4016805a807706cc045402d805a108c413802d008e108c02a803b16820b7421380c307de03244ac4055884600ec48f4047825202ca01dc31709362cf4028402d808e00ec02a800512d60c5c02883330c6619643248005015a00b404289c280ab001402a8b05005b001422b8841127e00b4290887b14e618cc0d981a90116196417b834b16c211c202acb05121d00ee18b801d0076011c002896b000a007422b831705ce21ec5c48bc10c6e18c432f85c3193a218c54f4047904e011c02a8075014601440188079188218c42e1882a80ab001402a8b05121e2104018887b0c62170c5a78bff08ba2b3202acb051295011e0028055008e1a0a063c005130d03161c683208187127c5c38c6a81830154341401397b20094128801303f619b40c340bf800a251a054c315015102f600289e0816f0c6418a8910816b107c22b83e4816300144f340af800a270a00ac867002902a618c8cbc814f0c5463f40a3800a25aa050c005121d019e00f806705c6321c5c44095862a0e5a03ec00513a101d600289e480e3001448f406d80da27b2037c005129101b600289e280d30c8c5b84067803e0b8c62f405b800a29c44f3404f84e209ac2b84017981219441c9401180220c345388461175a0cac05740118022005c4e78bd91522143c5568ab9030a07440e987cf00de1f5a00bca710022154c5ec8a910a1e005c0e88aad1572061200bcbd90a1e2a44556853b1572134c0c281d300d90046008830d18b100460088017151205ac5af401794e20044646847d085a10ac20b8527002e29c423e8417085a106c027805b148e313c52c405b800a29344a78a3b149e01f4038404f94e211f420b842d009e068c0588066809f01e4175805a802f077404d82eb08cd0046034847d085a29c42368c2311d20bac00881ed03d6060461c8016802311f42168c2305d60044538841708ce074c548401188fa10ac216841b18e6) (ReplayFast.packedGroup 5 0x29c4037807d05be00ec246401594e201440008b0500c2008424f86250b9a2d52009c05300a9004604c82ad017d000e0848adb026100060128003009a00042e38621093e00c2000c003009a00045aa8024800300440018077009a000441f80548003000c026801d000210041ca802515de00c40788a028023013c001804d00b6009400e8022800729c40288013005a013c01f8101162e106c01683230222010c0318031005601c408c81a1002217145bc80030096016c1f681c0802316e432c8547002a004402a4013907a004a016cb1f0027015401882d71006004c30f40119012016a000c06d002201340128323007a04942ed800100e10046036802d002201340128323007e048c039401187360134012832300ee311c085840f00aa00bc18682e500222b0402c402f9952016a016c04f00e201340128105003a01942db85c316ae06cc0358a9100b500965388050802b115c0d78a7a8027185c65c817280072a445ec81b30376092403d8a75000600bc0168015006e0094009801a80fb0d2c1b04053809a21fc029407380e6176a03cc0f70079019e18e8035159100ce50b8070803300cc00c405780ae17145c640119522019c0ed801080b3007458c402380d601c200cc02300b10006000801880eb000450840738002299a038c001138901be000895280c300044a8405d800224ca02dc00113dd01660008a2080ab00044e94051800227c2027c00113d5013600088ce809300044904047800227ca022c00110d900fe00089b4807b00044d140378002283a018c00113bd00b600088f0804300044a240158002225a006c001108500164b6800180b6003401b8001000a0084630802c800b0034002850d00e1000600a896900b6000401f402d962e0032000cc570c62170c18c8005001a2a4458b81b3083601ec0008c5a800b01d40028c19007d0016002803f005a00f40068037006200345ba830f012e011c1f7804500a1011e4db809512dd00c60068b75061e25c44dc89f507f200c2016c02d000a00fc0068037124a246404a890c805b00b4023800d161a0b4c01f8037000a02dc491890d071a017c05a80ba805b0034066840f001a026c0d08c9f0059011e002806e807f005403e403d807200b2002c03d00e2001405e800d012e00fc02880ad008b00c4006803700b20b4c4b3896b083e0c4c19686330c9219640694031801a025c006805905a6310405786330c921964083400580e200f4002803f00620144056800d0346025c01b801500b20b4c0638c410c66192432c80ee800b001400a8a34807f1024006802d034204b4348403d801a0e840384031802a0014514402d801a)) (q (ReplayFast.packedGroup 4 0xc012803f007a001c00a400980060094191805f00ea00fc036803d00f20fc4004804d00d2199c00380170b8a002c02d80470622006a004c003007e01e401e806d00320094191850d00b6115c2eb86470065000e012800d001e000c022805b00fa002401840038006003e0068071007e0094007805b08ae004c036400f94e201dc0088b6e801b01c4006800f00e2003402d8a7100ee2d7c008cbd901c60cac065400d8a42009402a841f194e195c30e88030061002601d800c800f001c00483230022001a00dc4a90765001e1c784570646015c04680070bba2e5a00ac00f00d9004e50b80c50c8d004600585c8801f016c001c00100060e9c03b8b5f022a2a24014846103522f6428681b903a603845ad801b042e0102006c0350646009c18d4003800600060008048800710245388003007a01c41c7840901320094191800d0562017c07e800f125e016c22b808d05de177430c801102361a44540804c8023036c12481ca801f0ab41c78099004a003453883a7008e147c007804d0a1a14f425587ea801f29c4204800301320044018801f00be003c54482c30bfa016a007c41b001e024402d401185b200c2001c099025a042400880eb00060a4442a400d80aa004c582800100420054538806f00be003402e838f076900360008021001a) (ReplayFast.packedGroup 2 0x849b14e2000c0028001007e016c0948050800b2d040004003884600060028003000200a41d08603004a00c421a800100060024026803d023a001a004c10f007d000e001804e800f0b7c03340038002001c4978002800f016c0018099160a00e454382f708da044a001c0090796)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17378 : (runProg 6 (evenMask 217) (s17378,get4 s17378 0) p17378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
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
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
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
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h52 h56 h74 h82 h85 h88 h94 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u86 := (R u88 (R u85 (R u82 Z1122 82) 85) 88)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s17378 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5180,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1331 u10 10) u18 18),(R (R Z7291 u10 10) u74 74),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,(R u108 Z2462 108),Z3579⟩,⟨⟨(R Z347 u69 69),(R (R Z6227 u10 10) u74 74),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u27 Z1570 27),(R Z2803 u86 86),Z3874⟩,⟨⟨Z686,Z6875,Z686,Z686⟩,(R u101 Z1899 101),Z3105,Z4276⟩,⟨⟨(R u82 Z924 82),Z7081,(R u82 Z924 82),(R u82 Z924 82)⟩,(R u108 Z2268 108),Z3298,Z4604⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5857 u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1388 91),(R Z7463 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u52 Z2555 52),Z3645⟩,⟨⟨(R u65 Z447 65),Z6704,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1629,Z2858,(R Z4008 u8 8)⟩,⟨⟨Z732,(R (R (R Z6909 u10 10) u74 74) u104 104),Z732,Z732⟩,(R u37 Z1973 37),Z3178,Z4380⟩,⟨⟨(R u88 (R u82 Z1026 82) 88),(R (R (R Z7179 u10 10) u74 74) u99 99),(R u88 (R u82 Z1026 82) 88),(R u88 (R u82 Z1026 82) 88)⟩,(R u101 Z2317 101),Z3317,Z4668⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z6068 u99 99),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u91 Z1424 91),Z7756,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u52 Z2649 52),Z3718⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z6745,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,(R Z1734 u38 38),Z2946,Z4092⟩,⟨⟨Z773,(R Z6986 u94 94),Z773,Z773⟩,Z2134,(R Z3210 u94 94),Z4468⟩,⟨⟨(R u88 Z1180 88),(R (R (R Z7238 u10 10) u74 74) u94 94),(R u88 Z1180 88),(R u88 Z1180 88)⟩,Z2377,Z3380,Z4732⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z6194 u10 10) u74 74),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1507,(R u101 (R u85 Z2736 85) 101),Z3830⟩,⟨⟨Z650,(R Z6784 u99 99),Z650,Z650⟩,(R u52 Z1830 52),(R u121 Z2980 121),(R Z4176 u56 56)⟩,⟨⟨Z806,Z7036,Z806,Z806⟩,(R u108 Z2197 108),Z3268,(R Z4540 u56 56)⟩,⟨⟨(R u88 Z1246 88),(R (R (R Z7259 u10 10) u74 74) u99 99),(R u88 Z1246 88),(R u88 Z1246 88)⟩,Z2429,Z3460,(R Z4866 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5264 u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z1372 27),(R Z7347 u94 94),(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u108 Z2468 108),Z3613⟩,⟨⟨(R Z352 u69 69),(R Z6496 u94 94),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u91 Z1585 91),Z2824,Z3881⟩,⟨⟨Z699,Z6882,Z699,Z699⟩,(R u101 Z1937 101),(R u121 Z3132 121),Z4292⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z7131,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,(R u108 Z2273 108),Z3303,Z4620⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5955,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u27 Z1395 27),(R (R Z7688 u94 94) u99 99),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2584,Z3663⟩,⟨⟨(R u27 Z522 27),Z6721,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u88 Z1640 88),(R u88 Z2900 88),(R Z4024 u8 8)⟩,⟨⟨Z751,(R (R Z6915 u10 10) u74 74),Z751,Z751⟩,(R u101 Z2000 101),Z3186,(R Z4408 u56 56)⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R (R Z7185 u10 10) u74 74),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86)⟩,Z2336,Z3337,Z4684⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z6101 u10 10) u74 74),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1447,(R Z7784 u99 99),Z1447,Z1447⟩,(R u52 Z2656 52),Z3743⟩,⟨⟨(R u108 Z598 108),(R (R (R Z6753 u10 10) u74 74) u94 94),(R u108 Z598 108),(R u108 Z598 108)⟩,Z1763,(R u57 Z2951 57),(R Z4108 u56 56)⟩,⟨⟨Z778,(R Z7004 u99 99),Z778,Z778⟩,(R u108 Z2144 108),Z3234,Z4484⟩,⟨⟨(R u85 Z1189 85),(R (R (R Z7243 u10 10) u74 74) u94 94),(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2381,Z3386,(R Z4796 u8 8)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R (R Z6201 u10 10) u74 74) u104 104),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,Z1513,(R u101 (R u85 Z2745 85) 101),Z3840⟩,⟨⟨(R Z666 u69 69),(R Z6839 u99 99),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u108 Z1859 108),(R u57 (R u27 Z3012 27) 57),Z4212⟩,⟨⟨Z813,(R (R Z7043 u10 10) u74 74),Z813,Z813⟩,(R u108 Z2252 108),Z3276,Z4556⟩,⟨⟨(R u88 (R Z1250 u86 86) 88),(R (R (R Z7264 u10 10) u74 74) u99 99),(R u88 (R Z1250 u86 86) 88),(R u88 (R Z1250 u86 86) 88)⟩,Z2433,Z3530,(R (R Z4898 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5412 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z1377 27),(R Z7372 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u108 Z2480 108),Z3619⟩,⟨⟨(R u88 Z385 88),(R Z6540 u104 104),(R u88 Z385 88),(R u88 Z385 88)⟩,(R u91 Z1592 91),Z2837,Z3891⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z6896,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,(R u101 Z1941 101),(R u121 Z3144 121),Z4308⟩,⟨⟨(R u27 Z945 27),(R Z7151 u104 104),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u37 Z2290 37),Z3308,(R Z4636 u56 56)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5968,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1400 27),(R (R Z7699 u94 94) u99 99),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2588 u116 116),Z3689⟩,⟨⟨(R u91 Z550 91),Z6729,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2931 121),(R Z4040 u8 8)⟩,⟨⟨Z757,(R Z6923 u99 99),Z757,Z757⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),Z3196,Z4428⟩,⟨⟨(R (R (R Z1117 u18 18) u21 21) u24 24),(R (R Z7192 u10 10) u74 74),(R (R (R Z1117 u18 18) u21 21) u24 24),(R (R (R Z1117 u18 18) u21 21) u24 24)⟩,Z2348,Z3352,Z4700⟩⟩,⟨⟨⟨Z188,Z6158,Z188,Z188⟩,⟨(R u85 Z1493 85),(R Z7794 u99 99),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u52 Z2663 52),Z3757⟩,⟨⟨(R u108 Z611 108),(R (R Z6758 u10 10) u74 74),(R u108 Z611 108),(R u108 Z611 108)⟩,Z1788,(R u57 Z2956 57),Z4124⟩,⟨⟨Z784,(R Z7013 u104 104),Z784,Z784⟩,(R u108 Z2155 108),Z3245,Z4504⟩,⟨⟨(R u88 Z1232 88),(R (R (R Z7248 u10 10) u74 74) u99 99),(R u88 Z1232 88),(R u88 Z1232 88)⟩,Z2392,Z3433,(R Z4828 u8 8)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),(R (R Z6210 u10 10) u74 74),(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,Z1520,(R (R Z2774 u38 38) u56 56),Z3859⟩,⟨⟨Z671,(R (R Z6848 u99 99) u104 104),Z671,Z671⟩,(R u101 Z1889 101),(R u121 (R u91 Z3038 91) 121),Z4228⟩,⟨⟨Z821,(R (R Z7048 u10 10) u74 74),Z821,Z821⟩,(R u108 Z2259 108),(R Z3288 u56 56),Z4572⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z7270 u10 10) u74 74) u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2439,Z3564,Z4914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5779 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1382 91),(R Z7444 u99 99),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u121 Z2519 121),Z3635⟩,⟨⟨(R u88 Z393 88),(R Z6598 u99 99),(R u88 Z393 88),(R u88 Z393 88)⟩,Z1606,Z2854,(R Z3988 u8 8)⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R Z6902 u10 10) u74 74),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,(R u37 Z1962 37),Z3169,(R Z4328 u86 86)⟩,⟨⟨(R u91 Z980 91),Z7172,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z2310 101),Z3313,Z4652⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6022,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1404 27),(R Z7739 u99 99),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2642 u116 116),Z3696⟩,⟨⟨Z565,Z6733,Z565,Z565⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2940 121),Z4060⟩,⟨⟨Z765,(R Z6935 u94 94),Z765,Z765⟩,(R u57 Z2070 57),(R Z3206 u94 94),Z4448⟩,⟨⟨(R u88 (R u85 Z1175 85) 88),(R (R Z7197 u10 10) u74 74),(R u88 (R u85 Z1175 85) 88),(R u88 (R u85 Z1175 85) 88)⟩,Z2367,Z3373,(R Z4716 u56 56)⟩⟩,⟨⟨⟨Z192,(R (R Z6170 u10 10) u74 74),Z192,Z192⟩,⟨Z1503,(R Z7817 u104 104),Z1503,Z1503⟩,(R u37 Z2714 37),Z3811⟩,⟨⟨Z640,(R (R Z6763 u10 10) u74 74),Z640,Z640⟩,Z1822,(R u121 Z2976 121),Z4152⟩,⟨⟨Z793,Z7028,Z793,Z793⟩,Z2170,Z3262,Z4524⟩,⟨⟨(R u88 Z1236 88),(R (R Z7254 u10 10) u74 74),(R u88 Z1236 88),(R u88 Z1236 88)⟩,Z2406,Z3443,(R Z4861 u8 8)⟩⟩,⟨⟨⟨(R Z322 u8 8),(R (R Z6222 u10 10) u74 74),(R Z322 u8 8),(R Z322 u8 8)⟩,(R u27 Z1559 27),Z2790,Z3864⟩,⟨⟨Z679,Z6869,Z679,Z679⟩,(R u101 Z1894 101),(R Z3075 u44 44),Z4248⟩,⟨⟨Z826,Z7062,Z826,Z826⟩,(R u108 Z2263 108),Z3294,Z4588⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7281 u10 10) u74 74),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2450,Z3574,Z5085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5184,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1356 u74 74) u94 94),(R Z7296 u94 94),(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,Z2464,Z3591⟩,⟨⟨(R Z348 u69 69),(R Z6318 u104 104),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u27 Z1571 27),(R Z2804 u86 86),Z3875⟩,⟨⟨Z687,Z6876,Z687,Z687⟩,(R u101 Z1901 101),(R u57 Z3106 57),Z4280⟩,⟨⟨(R (R u82 (R Z930 u81 81) 82) u86 86),(R Z7118 u94 94),(R (R u82 (R Z930 u81 81) 82) u86 86),(R (R u82 (R Z930 u81 81) 82) u86 86)⟩,(R u108 Z2269 108),Z3299,(R Z4608 u56 56)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5863 u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1389 91),Z7481,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2573,Z3649⟩,⟨⟨(R u65 Z450 65),Z6713,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1630 u24 24),Z2887,(R Z4012 u8 8)⟩,⟨⟨Z733,(R (R Z6911 u10 10) u74 74),Z733,Z733⟩,(R u37 Z1974 37),Z3179,Z4384⟩,⟨⟨(R u88 (R u82 Z1027 82) 88),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u88 (R u82 Z1027 82) 88),(R u88 (R u82 Z1027 82) 88)⟩,(R u101 Z2320 101),Z3321,Z4672⟩⟩,⟨⟨⟨Z141,(R Z6072 u104 104),Z141,Z141⟩,⟨(R u91 Z1425 91),Z7757,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u52 Z2650 52),Z3722⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z6746,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,(R Z1735 u38 38),(R u57 Z2947 57),Z4096⟩,⟨⟨Z774,Z7000,Z774,Z774⟩,(R Z2138 u44 44),Z3211,Z4472⟩,⟨⟨(R u88 Z1182 88),(R (R (R (R Z7239 u10 10) u74 74) u94 94) u99 99),(R u88 Z1182 88),(R u88 Z1182 88)⟩,Z2378,Z3382,(R (R Z4769 u8 8) u86 86)⟩⟩,⟨⟨⟨Z247,(R (R (R Z6197 u10 10) u74 74) u99 99),Z247,Z247⟩,Z1510,(R u101 Z2738 101),Z3833⟩,⟨⟨Z654,Z6791,Z654,Z654⟩,Z1831,(R u121 Z2981 121),Z4180⟩,⟨⟨Z808,(R (R Z7037 u10 10) u74 74),Z808,Z808⟩,(R u108 Z2203 108),Z3270,Z4544⟩,⟨⟨(R u88 Z1247 88),(R (R (R Z7260 u10 10) u74 74) u99 99),(R u88 Z1247 88),(R u88 Z1247 88)⟩,Z2430,Z3465,(R Z4867 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5293,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z1373 27),Z7356,(R u27 Z1373 27),(R u27 Z1373 27)⟩,Z2471,Z3614⟩,⟨⟨Z380,(R Z6534 u99 99),Z380,Z380⟩,(R u91 Z1586 91),(R Z2827 u56 56),Z3882⟩,⟨⟨Z701,Z6883,Z701,Z701⟩,(R u101 Z1938 101),(R u121 Z3136 121),Z4296⟩,⟨⟨(R (R u82 (R Z934 u81 81) 82) u86 86),Z7134,(R (R u82 (R Z934 u81 81) 82) u86 86),(R (R u82 (R Z934 u81 81) 82) u86 86)⟩,(R u108 Z2274 108),Z3304,Z4624⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5958,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 Z1397 27),(R Z7691 u94 94),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u82 Z2585 82),Z3665⟩,⟨⟨(R u27 Z531 27),Z6725,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u88 Z1649 88),(R (R Z2906 u104 104) u116 116),(R Z4028 u8 8)⟩,⟨⟨Z752,(R (R Z6916 u10 10) u74 74),Z752,Z752⟩,(R (R Z2009 u99 99) u104 104),Z3187,Z4412⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),(R (R Z7186 u10 10) u74 74),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86)⟩,Z2341,Z3339,Z4688⟩⟩,⟨⟨⟨Z184,Z6130,Z184,Z184⟩,⟨(R Z1469 u21 21),(R Z7785 u99 99),(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u52 Z2657 52),Z3746⟩,⟨⟨(R u108 Z600 108),(R (R Z6754 u10 10) u74 74),(R u108 Z600 108),(R u108 Z600 108)⟩,Z1773,(R u57 Z2952 57),Z4112⟩,⟨⟨Z780,(R Z7006 u99 99),Z780,Z780⟩,(R u108 Z2145 108),Z3239,Z4492⟩,⟨⟨(R u85 Z1190 85),(R (R (R Z7245 u10 10) u74 74) u94 94),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2382,Z3388,(R Z4797 u8 8)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R (R Z6202 u10 10) u74 74) u104 104),(R Z272 u38 38),(R Z272 u38 38)⟩,Z1514,(R u101 (R u85 Z2746 85) 101),Z3841⟩,⟨⟨(R Z668 u69 69),(R Z6840 u104 104),(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R (R Z1867 u99 99) u104 104) u116 116),(R u57 (R u27 Z3014 27) 57),Z4216⟩,⟨⟨Z817,(R (R (R Z7044 u10 10) u74 74) u99 99),Z817,Z817⟩,(R u108 Z2254 108),Z3277,Z4560⟩,⟨⟨(R u88 (R Z1251 u86 86) 88),(R (R (R Z7266 u10 10) u74 74) u104 104),(R u88 (R Z1251 u86 86) 88),(R u88 (R Z1251 u86 86) 88)⟩,Z2434,Z3536,(R (R Z4899 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5713 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z1378 91),Z7389,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2485 u104 104),Z3620⟩,⟨⟨(R u88 Z387 88),Z6552,(R u88 Z387 88),(R u88 Z387 88)⟩,(R u91 Z1596 91),Z2839,(R Z3976 u8 8)⟩,⟨⟨(R Z719 u74 74),Z6899,(R Z719 u74 74),(R Z719 u74 74)⟩,(R u37 Z1959 37),Z3155,Z4312⟩,⟨⟨(R u27 Z954 27),Z7161,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u37 Z2291 37),Z3310,Z4640⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5990,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1401 27),(R (R Z7733 u99 99) u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2594,Z3690⟩,⟨⟨(R u91 Z555 91),Z6730,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2934 121),(R Z4044 u8 8)⟩,⟨⟨Z758,(R Z6924 u104 104),Z758,Z758⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3198,Z4432⟩,⟨⟨Z1148,(R (R (R Z7193 u10 10) u74 74) u99 99),Z1148,Z1148⟩,(R Z2353 u38 38),Z3353,Z4704⟩⟩,⟨⟨⟨Z189,Z6160,Z189,Z189⟩,⟨(R Z1496 u94 94),(R Z7795 u99 99),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u52 Z2667 52),Z3758⟩,⟨⟨Z618,(R (R Z6759 u10 10) u74 74),Z618,Z618⟩,Z1818,(R u121 Z2973 121),Z4140⟩,⟨⟨Z787,(R Z7014 u104 104),Z787,Z787⟩,(R u108 Z2157 108),Z3258,Z4512⟩,⟨⟨(R u88 Z1233 88),(R (R (R Z7249 u10 10) u74 74) u104 104),(R u88 Z1233 88),(R u88 Z1233 88)⟩,Z2394,Z3437,(R (R Z4834 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u86 86),(R (R Z6212 u10 10) u74 74),(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,Z1553,(R (R Z2777 u38 38) u56 56),Z3860⟩,⟨⟨Z673,(R Z6855 u99 99),Z673,Z673⟩,(R u101 Z1890 101),(R u121 (R u91 Z3040 91) 121),Z4232⟩,⟨⟨Z822,(R (R Z7050 u10 10) u74 74),Z822,Z822⟩,(R u108 Z2260 108),Z3291,(R Z4576 u56 56)⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z7271 u10 10) u74 74) u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2443,Z3569,Z5005⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z5783 u56 56),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u91 Z1383 91),Z7452,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2541,Z3641⟩,⟨⟨(R u88 Z396 88),(R Z6600 u99 99),(R u88 Z396 88),(R u88 Z396 88)⟩,Z1622,Z2855,(R Z3996 u8 8)⟩,⟨⟨Z724,(R (R (R Z6906 u10 10) u74 74) u94 94),Z724,Z724⟩,(R u37 Z1970 37),Z3172,(R Z4332 u86 86)⟩,⟨⟨Z989,(R (R Z7173 u10 10) u74 74),Z989,Z989⟩,(R u101 Z2311 101),Z3314,Z4656⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6030,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1421 91),(R Z7740 u99 99),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R Z2644 u99 99) u116 116),Z3708⟩,⟨⟨Z582,(R Z6737 u94 94),Z582,Z582⟩,Z1712,(R u121 Z2941 121),Z4080⟩,⟨⟨Z768,Z6940,Z768,Z768⟩,Z2112,(R Z3207 u94 94),Z4452⟩,⟨⟨(R u88 (R u85 Z1176 85) 88),(R (R Z7199 u10 10) u74 74),(R u88 (R u85 Z1176 85) 88),(R u88 (R u85 Z1176 85) 88)⟩,Z2371,Z3375,(R Z4720 u56 56)⟩⟩,⟨⟨⟨Z193,(R (R Z6174 u10 10) u74 74),Z193,Z193⟩,⟨Z1504,Z7840,Z1504,Z1504⟩,(R u101 Z2729 101),Z3816⟩,⟨⟨Z642,Z6774,Z642,Z642⟩,(R u52 Z1824 52),(R u121 Z2977 121),Z4156⟩,⟨⟨Z796,Z7029,Z796,Z796⟩,(R Z2193 u44 44),Z3264,Z4528⟩,⟨⟨(R u88 Z1237 88),(R (R Z7255 u10 10) u74 74),(R u88 Z1237 88),(R u88 Z1237 88)⟩,Z2414,Z3446,(R Z4863 u8 8)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z6223 u10 10) u74 74),(R Z323 u8 8),(R Z323 u8 8)⟩,(R u27 Z1560 27),Z2800,Z3866⟩,⟨⟨Z680,Z6871,Z680,Z680⟩,(R u101 Z1895 101),(R u108 Z3090 108),Z4252⟩,⟨⟨Z827,(R Z7071 u94 94),Z827,Z827⟩,(R u108 Z2265 108),Z3295,Z4592⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7282 u10 10) u74 74),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2451,Z3575,Z5141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5218 u56 56) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u27 Z1363 27),Z7301,(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2465,Z3593⟩,⟨⟨(R Z349 u69 69),Z6332,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u27 Z1572 27),(R Z2805 u86 86),Z3879⟩,⟨⟨Z691,Z6877,Z691,Z691⟩,(R u101 (R Z1904 u69 69) 101),(R u57 Z3112 57),Z4284⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u86 86),(R Z7126 u94 94),(R (R u82 (R Z931 u81 81) 82) u86 86),(R (R u82 (R Z931 u81 81) 82) u86 86)⟩,(R u108 Z2270 108),Z3301,Z4612⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5953,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u91 Z1391 91),Z7482,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u82 Z2574 82),Z3651⟩,⟨⟨(R Z455 u74 74),(R (R Z6714 u10 10) u74 74),(R Z455 u74 74),(R Z455 u74 74)⟩,(R Z1631 u24 24),(R u88 Z2889 88),(R Z4016 u8 8)⟩,⟨⟨Z739,(R (R Z6912 u10 10) u74 74),Z739,Z739⟩,(R u101 Z1998 101),Z3180,Z4396⟩,⟨⟨(R u88 Z1032 88),(R (R Z7182 u10 10) u74 74),(R u88 Z1032 88),(R u88 Z1032 88)⟩,(R u101 Z2322 101),Z3322,Z4676⟩⟩,⟨⟨⟨Z161,Z6094,Z161,Z161⟩,⟨(R u91 Z1427 91),(R (R Z7773 u99 99) u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u52 Z2651 52),Z3724⟩,⟨⟨(R Z590 u44 44),Z6747,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1760,(R u57 Z2949 57),Z4100⟩,⟨⟨Z775,(R (R Z7001 u99 99) u104 104),Z775,Z775⟩,(R (R Z2140 u10 10) u44 44),Z3219,Z4476⟩,⟨⟨(R u88 Z1184 88),(R (R (R (R Z7240 u10 10) u74 74) u94 94) u104 104),(R u88 Z1184 88),(R u88 Z1184 88)⟩,Z2379,Z3384,(R Z4771 u8 8)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R (R Z6198 u10 10) u74 74) u99 99),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,Z1511,(R u101 Z2740 101),Z3835⟩,⟨⟨Z656,Z6792,Z656,Z656⟩,(R u52 Z1834 52),(R u121 Z2982 121),Z4184⟩,⟨⟨Z811,(R (R Z7038 u10 10) u74 74),Z811,Z811⟩,(R Z2222 u99 99),Z3271,Z4548⟩,⟨⟨(R u88 (R Z1248 u86 86) 88),(R (R (R Z7262 u10 10) u74 74) u99 99),(R u88 (R Z1248 u86 86) 88),(R u88 (R Z1248 u86 86) 88)⟩,Z2431,Z3475,(R Z4884 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5378 u56 56),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z1375 27),Z7357,(R u27 Z1375 27),(R u27 Z1375 27)⟩,(R u108 Z2473 108),Z3615⟩,⟨⟨(R u88 Z382 88),(R Z6536 u99 99),(R u88 Z382 88),(R u88 Z382 88)⟩,(R u91 Z1590 91),(R Z2829 u56 56),Z3883⟩,⟨⟨Z706,(R (R Z6884 u10 10) u74 74),Z706,Z706⟩,(R u101 Z1939 101),(R u121 Z3137 121),(R Z4300 u56 56)⟩,⟨⟨Z936,(R Z7143 u99 99),Z936,Z936⟩,(R u37 Z2278 37),Z3305,Z4628⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5960,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u27 Z1398 27),(R Z7695 u94 94),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u82 Z2586 82),Z3668⟩,⟨⟨(R u91 Z544 91),Z6726,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u88 Z1652 88),(R u57 Z2915 57),(R Z4032 u8 8)⟩,⟨⟨Z754,Z6917,Z754,Z754⟩,(R (R Z2032 u38 38) u56 56),Z3192,Z4416⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R (R Z7187 u10 10) u74 74),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,Z2342,Z3341,Z4692⟩⟩,⟨⟨⟨Z185,Z6146,Z185,Z185⟩,⟨Z1470,(R Z7786 u99 99),Z1470,Z1470⟩,(R u52 Z2661 52),Z3750⟩,⟨⟨(R u108 Z609 108),(R (R (R Z6755 u10 10) u74 74) u99 99),(R u108 Z609 108),(R u108 Z609 108)⟩,Z1786,(R u57 Z2953 57),Z4116⟩,⟨⟨Z781,(R Z7007 u99 99),Z781,Z781⟩,Z2148,Z3240,Z4496⟩,⟨⟨Z1193,(R (R (R Z7246 u10 10) u74 74) u94 94),Z1193,Z1193⟩,Z2388,Z3390,(R Z4798 u8 8)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u86 86),(R (R (R Z6204 u10 10) u74 74) u104 104),(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,Z1515,Z2753,Z3854⟩,⟨⟨(R Z669 u69 69),Z6845,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u37 Z1885 37),(R u57 (R u27 Z3015 27) 57),Z4220⟩,⟨⟨Z818,(R (R (R Z7045 u10 10) u74 74) u104 104),Z818,Z818⟩,(R u108 Z2255 108),Z3280,Z4564⟩,⟨⟨(R u88 (R Z1253 u86 86) 88),(R (R (R Z7267 u10 10) u74 74) u104 104),(R u88 (R Z1253 u86 86) 88),(R u88 (R Z1253 u86 86) 88)⟩,Z2435,Z3540,(R (R Z4900 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5770 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1380 91),(R Z7434 u94 94),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u57 Z2490 57),Z3632⟩,⟨⟨Z390,Z6564,Z390,Z390⟩,(R u91 Z1597 91),Z2841,(R Z3980 u8 8)⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z6900,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,(R u37 Z1960 37),Z3158,(R Z4320 u86 86)⟩,⟨⟨(R u91 Z967 91),Z7165,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z2304 101),Z3311,Z4644⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5994 u99 99),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1402 27),(R Z7735 u99 99),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u52 Z2600 52),Z3691⟩,⟨⟨(R u91 Z557 91),(R (R Z6731 u10 10) u74 74),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2935 121),(R Z4048 u8 8)⟩,⟨⟨Z759,Z6926,Z759,Z759⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),Z3201,Z4436⟩,⟨⟨(R (R Z1169 u21 21) u24 24),(R (R (R Z7194 u10 10) u74 74) u104 104),(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,(R Z2355 u38 38),Z3359,Z4708⟩⟩,⟨⟨⟨Z190,Z6162,Z190,Z190⟩,⟨Z1501,(R Z7796 u99 99),Z1501,Z1501⟩,Z2700,Z3763⟩,⟨⟨Z621,(R (R Z6761 u10 10) u74 74),Z621,Z621⟩,Z1819,(R u121 Z2974 121),Z4144⟩,⟨⟨Z789,(R Z7015 u104 104),Z789,Z789⟩,Z2160,Z3259,Z4516⟩,⟨⟨(R u88 Z1234 88),(R (R Z7251 u10 10) u74 74),(R u88 Z1234 88),(R u88 Z1234 88)⟩,Z2401,Z3439,(R Z4849 u8 8)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u86 86),(R (R Z6214 u10 10) u74 74),(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,(R u27 Z1554 27),(R Z2778 u38 38),Z3861⟩,⟨⟨Z674,(R Z6860 u104 104),Z674,Z674⟩,(R u101 Z1891 101),(R u121 (R u91 Z3041 91) 121),Z4236⟩,⟨⟨Z823,(R (R Z7051 u10 10) u74 74),Z823,Z823⟩,(R u108 Z2261 108),Z3292,Z4580⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7278 u10 10) u74 74),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2444,Z3570,Z5082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5784 u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z1384 91),(R Z7456 u99 99),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u52 Z2544 52),Z3642⟩,⟨⟨(R Z401 u104 104),Z6656,(R Z401 u104 104),(R Z401 u104 104)⟩,(R Z1627 u24 24),Z2856,(R Z4000 u8 8)⟩,⟨⟨Z726,(R (R Z6907 u10 10) u74 74),Z726,Z726⟩,(R u37 Z1971 37),Z3173,(R Z4352 u86 86)⟩,⟨⟨(R u88 (R u82 Z1016 82) 88),(R (R (R Z7177 u10 10) u74 74) u94 94),(R u88 (R u82 Z1016 82) 88),(R u88 (R u82 Z1016 82) 88)⟩,(R u101 Z2313 101),Z3315,(R Z4660 u56 56)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6034 u10 10) u74 74),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1422 91),(R Z7746 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R (R Z2645 u99 99) u116 116),Z3713⟩,⟨⟨(R Z586 u10 10),Z6742,(R Z586 u10 10),(R Z586 u10 10)⟩,Z1726,(R u121 Z2943 121),Z4084⟩,⟨⟨Z771,Z6944,Z771,Z771⟩,Z2117,(R Z3208 u94 94),Z4460⟩,⟨⟨(R u88 (R u85 Z1177 85) 88),(R (R Z7200 u10 10) u74 74),(R u88 (R u85 Z1177 85) 88),(R u88 (R u85 Z1177 85) 88)⟩,Z2374,Z3376,Z4724⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R (R Z6190 u10 10) u74 74) u94 94),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1505,Z7841,Z1505,Z1505⟩,(R u101 Z2732 101),Z3823⟩,⟨⟨Z644,Z6777,Z644,Z644⟩,Z1825,(R u121 Z2978 121),Z4160⟩,⟨⟨(R Z803 u8 8),Z7030,(R Z803 u8 8),(R Z803 u8 8)⟩,(R Z2194 u44 44),Z3265,Z4532⟩,⟨⟨(R u88 Z1244 88),(R (R Z7256 u10 10) u74 74),(R u88 Z1244 88),(R u88 Z1244 88)⟩,Z2418,Z3449,(R (R Z4864 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z324 u8 8),(R (R Z6224 u10 10) u74 74),(R Z324 u8 8),(R Z324 u8 8)⟩,(R u27 Z1565 27),(R Z2801 u86 86),Z3868⟩,⟨⟨Z681,Z6872,Z681,Z681⟩,(R u101 Z1896 101),(R u108 Z3097 108),(R Z4256 u86 86)⟩,⟨⟨Z828,Z7077,Z828,Z828⟩,(R u108 Z2266 108),Z3296,Z4596⟩,⟨⟨Z1307,(R (R Z7284 u10 10) u74 74),Z1307,Z1307⟩,Z2455,Z3577,(R Z5153 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5243 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z1365 27),(R Z7343 u94 94),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u108 Z2467 108),Z3595⟩,⟨⟨(R Z350 u69 69),(R Z6494 u94 94),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u91 Z1580 91),Z2806,Z3880⟩,⟨⟨(R Z694 u10 10),Z6881,(R Z694 u10 10),(R Z694 u10 10)⟩,(R u101 Z1936 101),(R u57 Z3118 57),Z4288⟩,⟨⟨(R (R u82 (R Z932 u81 81) 82) u86 86),(R Z7128 u99 99),(R (R u82 (R Z932 u81 81) 82) u86 86),(R (R u82 (R Z932 u81 81) 82) u86 86)⟩,(R u108 Z2272 108),Z3302,Z4616⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5954,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1393 91),Z7488,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u82 Z2577 82),Z3661⟩,⟨⟨(R u27 Z518 27),Z6715,(R u27 Z518 27),(R u27 Z518 27)⟩,(R Z1632 u24 24),(R u88 Z2894 88),(R Z4020 u8 8)⟩,⟨⟨Z747,(R (R Z6914 u10 10) u74 74),Z747,Z747⟩,(R u101 Z1999 101),Z3181,Z4400⟩,⟨⟨(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R (R Z7183 u10 10) u74 74),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86)⟩,Z2329,Z3331,(R Z4680 u56 56)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z6096,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z1429 91),(R (R Z7775 u99 99) u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u52 Z2655 52),Z3742⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R (R Z6748 u10 10) u74 74),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,Z1761,(R u57 Z2950 57),Z4104⟩,⟨⟨Z777,(R Z7003 u99 99),Z777,Z777⟩,(R (R Z2141 u10 10) u44 44),Z3233,Z4480⟩,⟨⟨(R u85 Z1187 85),(R (R (R Z7242 u10 10) u74 74) u94 94),(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2380,Z3385,(R Z4772 u8 8)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R Z6200 u10 10) u74 74) u99 99),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1512,(R u101 (R u85 Z2742 85) 101),Z3837⟩,⟨⟨(R Z665 u69 69),(R Z6829 u94 94),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u52 Z1837 52),(R u57 (R u27 Z3003 27) 57),Z4188⟩,⟨⟨Z812,(R (R (R Z7042 u10 10) u74 74) u94 94),Z812,Z812⟩,(R u108 Z2251 108),Z3274,Z4552⟩,⟨⟨(R u88 (R Z1249 u86 86) 88),(R (R (R Z7263 u10 10) u74 74) u99 99),(R u88 (R Z1249 u86 86) 88),(R u88 (R Z1249 u86 86) 88)⟩,Z2432,Z3527,(R (R Z4894 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5408 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z1376 27),(R (R Z7362 u99 99) u104 104),(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u108 Z2474 108),Z3616⟩,⟨⟨Z384,(R Z6538 u104 104),Z384,Z384⟩,(R u91 Z1591 91),(R Z2831 u56 56),Z3886⟩,⟨⟨Z712,(R Z6892 u99 99),Z712,Z712⟩,(R u101 Z1940 101),(R u121 Z3138 121),Z4304⟩,⟨⟨(R u27 Z941 27),(R Z7144 u99 99),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u37 Z2285 37),Z3307,Z4632⟩⟩,⟨⟨⟨Z88,(R (R Z5962 u10 10) u74 74),Z88,Z88⟩,⟨(R u27 Z1399 27),(R Z7696 u94 94),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u82 Z2587 82),Z3670⟩,⟨⟨(R u91 Z548 91),Z6728,(R u91 Z548 91),(R u91 Z548 91)⟩,(R Z1655 u94 94),(R u57 Z2929 57),(R (R Z4036 u8 8) u56 56)⟩,⟨⟨Z755,(R Z6921 u94 94),Z755,Z755⟩,(R (R Z2033 u8 8) u38 38),Z3195,Z4424⟩,⟨⟨Z1115,(R (R (R Z7191 u10 10) u74 74) u94 94),Z1115,Z1115⟩,Z2345,Z3351,(R Z4696 u56 56)⟩⟩,⟨⟨⟨Z186,Z6150,Z186,Z186⟩,⟨(R u85 Z1487 85),(R Z7790 u99 99),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u52 Z2662 52),Z3756⟩,⟨⟨(R u108 Z610 108),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u108 Z610 108),(R u108 Z610 108)⟩,Z1787,(R u57 Z2954 57),Z4120⟩,⟨⟨Z783,(R Z7008 u99 99),Z783,Z783⟩,(R u108 Z2154 108),Z3241,(R Z4500 u56 56)⟩,⟨⟨Z1194,(R (R (R Z7247 u10 10) u74 74) u94 94),Z1194,Z1194⟩,Z2389,Z3432,(R (R (R Z4809 u8 8) u56 56) u86 86)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z6209 u10 10) u74 74),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1516,Z2771,Z3858⟩,⟨⟨(R Z670 u69 69),Z6847,(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R u37 Z1888 37) u38 38),(R u121 (R u91 Z3029 91) 121),Z4224⟩,⟨⟨Z819,(R (R Z7047 u10 10) u74 74),Z819,Z819⟩,(R u108 Z2257 108),Z3283,Z4568⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z7269 u10 10) u74 74) u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2437,Z3563,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5775 u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z1381 91),(R Z7438 u94 94),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u121 Z2516 121),Z3633⟩,⟨⟨(R u88 Z391 88),(R (R Z6572 u99 99) u104 104),(R u88 Z391 88),(R u88 Z391 88)⟩,(R u91 Z1598 91),Z2853,(R Z3984 u8 8)⟩,⟨⟨(R Z721 u94 94),(R (R Z6901 u10 10) u74 74),(R Z721 u94 94),(R Z721 u94 94)⟩,(R u37 Z1961 37),Z3160,(R Z4324 u86 86)⟩,⟨⟨(R u91 Z971 91),Z7171,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z2307 101),Z3312,Z4648⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6018,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z1403 27),(R Z7736 u99 99),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R (R Z2641 u99 99) u116 116),Z3694⟩,⟨⟨Z560,Z6732,Z560,Z560⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2939 121),Z4052⟩,⟨⟨Z760,Z6930,Z760,Z760⟩,(R u57 Z2067 57),Z3205,Z4444⟩,⟨⟨(R (R Z1170 u21 21) u24 24),(R (R Z7196 u10 10) u74 74),(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,Z2365,Z3372,(R Z4712 u56 56)⟩⟩,⟨⟨⟨Z191,Z6166,Z191,Z191⟩,⟨Z1502,(R Z7816 u104 104),Z1502,Z1502⟩,(R u37 Z2703 37),Z3810⟩,⟨⟨Z639,(R (R Z6762 u10 10) u74 74),Z639,Z639⟩,(R u52 Z1821 52),(R u121 Z2975 121),Z4148⟩,⟨⟨Z790,Z7026,Z790,Z790⟩,(R Z2168 u74 74),Z3260,Z4520⟩,⟨⟨(R u88 Z1235 88),(R (R Z7252 u10 10) u74 74),(R u88 Z1235 88),(R u88 Z1235 88)⟩,Z2403,Z3441,(R (R Z4855 u8 8) u56 56)⟩⟩,⟨⟨⟨Z300,(R (R Z6221 u10 10) u74 74),Z300,Z300⟩,(R u27 Z1558 27),Z2781,Z3863⟩,⟨⟨Z675,(R Z6862 u104 104),Z675,Z675⟩,(R u101 Z1892 101),Z3052,(R Z4240 u56 56)⟩,⟨⟨Z825,(R (R Z7052 u10 10) u74 74),Z825,Z825⟩,(R u108 Z2262 108),Z3293,Z4584⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7280 u10 10) u74 74),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2449,Z3572,Z5083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5853 u56 56),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1385 91),(R Z7460 u99 99),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u52 Z2553 52),Z3644⟩,⟨⟨(R u65 Z443 65),Z6664,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1628 u24 24),Z2857,(R Z4004 u8 8)⟩,⟨⟨Z729,(R (R (R Z6908 u10 10) u74 74) u99 99),Z729,Z729⟩,(R u37 Z1972 37),Z3174,(R Z4360 u86 86)⟩,⟨⟨(R u88 Z1021 88),(R (R Z7178 u10 10) u74 74),(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R u101 Z2316 101),Z3316,Z4664⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6066 u99 99),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1423 91),(R Z7747 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2646 u99 99),Z3716⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z6743,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,(R Z1733 u38 38),(R u121 Z2945 121),Z4088⟩,⟨⟨Z772,(R (R Z6983 u94 94) u99 99),Z772,Z772⟩,Z2122,(R Z3209 u94 94),Z4464⟩,⟨⟨(R u88 (R u85 Z1178 85) 88),(R (R Z7201 u10 10) u74 74),(R u88 (R u85 Z1178 85) 88),(R u88 (R u85 Z1178 85) 88)⟩,Z2376,Z3378,Z4728⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R (R Z6192 u10 10) u74 74) u94 94),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1506,(R u101 Z2734 101),Z3824⟩,⟨⟨Z647,Z6778,Z647,Z647⟩,(R u52 Z1828 52),(R u121 Z2979 121),Z4164⟩,⟨⟨Z805,Z7035,Z805,Z805⟩,(R Z2195 u44 44),Z3267,Z4536⟩,⟨⟨(R u88 Z1245 88),(R (R (R (R Z7257 u10 10) u74 74) u99 99) u104 104),(R u88 Z1245 88),(R u88 Z1245 88)⟩,Z2427,Z3456,(R Z4865 u8 8)⟩⟩,⟨⟨⟨Z334,(R (R Z6226 u10 10) u74 74),Z334,Z334⟩,(R u27 Z1566 27),(R Z2802 u86 86),Z3873⟩,⟨⟨Z685,Z6873,Z685,Z685⟩,(R u101 Z1898 101),(R Z3100 u116 116),Z4272⟩,⟨⟨Z829,Z7080,Z829,Z829⟩,(R u108 Z2267 108),Z3297,Z4600⟩,⟨⟨(R Z1330 u10 10),(R (R Z7290 u10 10) u74 74),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R Z2458 u44 44),Z3578,Z5178⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17378 ok17378)
