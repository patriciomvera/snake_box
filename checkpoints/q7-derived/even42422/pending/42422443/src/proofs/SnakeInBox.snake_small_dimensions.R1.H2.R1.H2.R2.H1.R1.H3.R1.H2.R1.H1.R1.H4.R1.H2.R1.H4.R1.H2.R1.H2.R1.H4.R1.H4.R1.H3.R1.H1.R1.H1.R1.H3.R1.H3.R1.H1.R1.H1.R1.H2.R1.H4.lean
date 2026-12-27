import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s33009 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 57349) (lf 57349)) (node (lf 97318121824393) (lf 98415418146824) (lf 97318121824393) (lf 97318121824393)) (node (lf 14832738445) (lf 6051225687487578062860) (lf 14832738445) (lf 14832738445)) (node (lf 8855504637150434525356) (lf 8707854103567829532742) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 147337511018500) (lf 3391869) (lf 147337511018500) (lf 147337511018500)) (node (lf 16040452263) (lf 12013928496) (lf 16040452263) (lf 16040452263)) (node (lf 8255152219) (lf 96767358402586) (lf 8255152219) (lf 8255152219)) (lf 8121131061)) (node (node (lf 981886983952629915) (lf 139651399680126) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362543145) (lf 999889285216452644) (lf 4362543145) (lf 4362543145)) (node (lf 53332689952801) (lf 6493992588950267789338) (lf 53332689952801) (lf 53332689952801)) (lf 16980599005)) (node (node (lf 7084274890716363292816) (lf 9371810775139363586092) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 11806208975238511067168) (lf 127552476479496) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 128108608643271) (lf 8707863089876363362336) (lf 128108608643271) (lf 128108608643271)) (lf 3547567))) (node (node (node (lf 1335443) (lf 3244369) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034107016) (lf 806229005090111500) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 130856783569094) (lf 8707583855704349605900) (lf 130856783569094) (lf 130856783569094)) (node (lf 132507192058031) (lf 1153042459476590672) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 97316510998665) (lf 16107307075) (lf 97316510998665) (lf 97316510998665)) (node (lf 132503030849681) (lf 15839158380) (lf 132503030849681) (lf 132503030849681)) (node (lf 68725987057693) (lf 130852622024736) (lf 68725987057693) (lf 68725987057693)) (lf 974951)) (node (node (lf 14832378013) (lf 139654084034686) (lf 14832378013) (lf 14832378013)) (node (lf 16711622809) (lf 108863664291910) (lf 16711622809) (lf 16711622809)) (node (lf 140752589668572) (lf 8707755000186771390490) (lf 140752589668572) (lf 140752589668572)) (lf 115457138711704186634616894)) (node (node (lf 55528357404707) (lf 9298167925027583557696) (lf 55528357404707) (lf 55528357404707)) (node (lf 141300197630113) (lf 8707583853505326350344) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500738601) (lf 8191246171619522560036) (lf 66527500738601) (lf 66527500738601)) (lf 3244303))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (node (lf 11879686309) (lf 1112497969007476748) (lf 11879686309) (lf 11879686309)) (node (lf 7852499029) (lf 8707655913298387664908) (lf 7852499029) (lf 7852499029)) (node (lf 141303419363561) (lf 8781713149551467921500) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5838725143) (lf 756691608480841758) (lf 5838725143) (lf 5838725143)) (node (lf 1532083) (lf 1044919782925033498) (lf 1532083) (lf 1532083)) (node (lf 9298167940976811344028) (lf 129754184122416) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 1153058410315284664)) (node (node (lf 105014166282395) (lf 8265105198911463276568) (lf 105014166282395) (lf 105014166282395)) (node (lf 12550840477) (lf 140754065293392) (lf 12550840477) (lf 12550840477)) (node (lf 59930162520101) (lf 8781695098869074690074) (lf 59930162520101) (lf 59930162520101)) (lf 70927023841377)) (node (node (lf 8412526037914533249156) (lf 8265105231896812109908) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736546106338197510) (lf 891787498379329544) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835670185) (lf 9445732855025110859812) (lf 136904835670185) (lf 136904835670185)) (lf 3326241))) (node (node (node (lf 92919001325703) (lf 3309933) (lf 92919001325703) (lf 92919001325703)) (node (lf 11611185293) (lf 1071933685114978316) (lf 11611185293) (lf 11611185293)) (node (lf 1108007568553853078) (lf 8191345237617185357836) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2056437)) (node (node (lf 101715631349897) (lf 109963243552820) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515671) (lf 1112518861070893088) (lf 1515671) (lf 1515671)) (node (lf 122610245099679) (lf 122060555403356) (lf 122610245099679) (lf 122610245099679)) (lf 17114816699)) (node (node (lf 10625756950164884652056) (lf 8412490009113151242280) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228341791) (lf 7305541231908302716936) (lf 4228341791) (lf 4228341791)) (node (lf 15638241445) (lf 8117459193125526880288) (lf 15638241445) (lf 15638241445)) (lf 141304358969569)) (node (node (lf 57727112241161) (lf 1080990369707769956) (lf 57727112241161) (lf 57727112241161)) (node (lf 876623) (lf 8781650052977196253192) (lf 876623) (lf 876623)) (node (lf 16846282987) (lf 8707854091473201627184) (lf 16846282987) (lf 16846282987)) (lf 3326257)))) (node (node (node (node (lf 155655) (lf 3211591) (lf 155655) (lf 155655)) (node (lf 97318121808009) (lf 1112516660436992008) (lf 97318121808009) (lf 97318121808009)) (node (lf 6376005711) (lf 8117261023746805940236) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 8707863110767084290118) (lf 1957999) (lf 1957999))) (node (node (lf 95118293082253) (lf 3359103) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941189365801) (lf 655411) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967087323) (lf 122056126218266) (lf 14967087323) (lf 14967087323)) (lf 16980582645)) (node (node (lf 18143888236557) (lf 131955757809750) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639529) (lf 1153011673150677028) (lf 8120639529) (lf 8120639529)) (node (lf 6510321697) (lf 8191093043734633545754) (lf 6510321697) (lf 6510321697)) (lf 141304224653533)) (node (node (lf 8265006124671624741008) (lf 1080987067414741036) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 96718788228421268019740704) (lf 5903651732698609958920) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407143526599) (lf 8781695102167609573408) (lf 131407143526599) (lf 131407143526599)) (lf 3227913))) (node (node (node (lf 2483101701) (lf 3424597) (lf 2483101701) (lf 2483101701)) (node (lf 102266259734690) (lf 720652914179440652) (lf 102266259734690) (lf 102266259734690)) (node (lf 184724396580942) (lf 7305649320498383061004) (lf 184724396580942) (lf 184724396580942)) (node (lf 131407411994799) (lf 1153043558988234832) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 96766755176584) (lf 109964048228416) (lf 96766755176584) (lf 96766755176584)) (node (lf 132503030800529) (lf 15972884590) (lf 132503030800529) (lf 132503030800529)) (node (lf 12839492372788973043740) (lf 11006509092) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 2023655)) (node (node (lf 2214846491) (lf 8264898033328603856920) (lf 2214846491) (lf 2214846491)) (node (lf 1414197357364863026) (lf 990900777659367494) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 140752589652128) (lf 1044919782925271066) (lf 140752589652128) (lf 140752589652128)) (lf 141304358887647)) (node (node (lf 88255274378863047984037892) (lf 1144046259633373248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 811075) (lf 738665111048454152) (lf 811075) (lf 811075)) (node (lf 1621361843598295080) (lf 990882084149657636) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3424531))) (node (node (node (lf 11208302727) (lf 3408231) (lf 11208302727) (lf 11208302727)) (node (lf 1417381) (lf 990890333708189708) (lf 1417381) (lf 1417381)) (node (lf 134155184283858) (lf 8117459182130410602508) (lf 134155184283858) (lf 134155184283858)) (node (lf 132507057856689) (lf 8781695136252470034526) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14429659287) (lf 774711504548495400) (lf 14429659287) (lf 14429659287)) (node (lf 1387172460663054386) (lf 1062934182441615386) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1826911) (lf 120959567364166) (lf 1826911) (lf 1826911)) (lf 8389615723)) (node (node (lf 855771900802187414) (lf 9150593950447406153752) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 16980123821) (lf 1071977665580089436) (lf 16980123821) (lf 16980123821)) (node (lf 13134604255219359170596) (lf 6493992592248802672672) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 70927023611969)) (node (node (lf 6912548903) (lf 1117024663211278420) (lf 6912548903) (lf 6912548903)) (node (lf 127008023044231) (lf 990866690986868744) (lf 127008023044231) (lf 127008023044231)) (node (lf 9150666052579047833768) (lf 8117459201921619902512) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3375401))) (node (node (node (lf 92919001391241) (lf 3285391) (lf 92919001391241) (lf 92919001391241)) (node (lf 1433647) (lf 1152998479011700748) (lf 1433647) (lf 1433647)) (node (lf 8120967255) (lf 9445723834631716569100) (lf 8120967255) (lf 8120967255)) (lf 2056439)) (node (node (lf 101165808427144) (lf 109964048859200) (lf 101165808427144) (lf 101165808427144)) (node (lf 1466519) (lf 1153009474127421472) (lf 1466519) (lf 1466519)) (node (lf 9371954918371161129118) (lf 140752253354076) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926889607277)) (node (node (lf 88521357598865) (lf 131954818482216) (lf 88521357598865) (lf 88521357598865)) (node (lf 8523341855) (lf 8559919828922833928200) (lf 8523341855) (lf 8523341855)) (node (lf 16443547813) (lf 9445624766435030515744) (lf 16443547813) (lf 16443547813)) (lf 141304224686305)) (node (node (lf 31338833158153) (lf 1144050660901109880) (lf 31338833158153) (lf 31338833158153)) (node (lf 1486246157188972610) (lf 84671790792716) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1941613) (lf 8781650074967428808752) (lf 1941613) (lf 1941613)) (lf 3359031)))) (node (node (node (node (lf 548883) (lf 3342663) (lf 548883) (lf 548883)) (node (lf 101716705222793) (lf 1112518859460280328) (lf 101716705222793) (lf 101716705222793)) (node (lf 7449731143) (lf 8781343810401557757964) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291503) (lf 8781695123058330501190) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 918828892453732493) (lf 3473791) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1369121227842879528) (lf 14764703795) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14967070931) (lf 90170691190816) (lf 14967070931) (lf 14967070931)) (lf 16980549861)) (node (node (lf 1279072873855819802) (lf 131956428898400) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 12416622761) (lf 135801497845808) (lf 12416622761) (lf 12416622761)) (node (lf 8657838161) (lf 7305703371390492999706) (lf 8657838161) (lf 8657838161)) (lf 16980549869)) (node (node (lf 1351843) (lf 9372062976718496792620) (lf 1351843) (lf 1351843)) (node (lf 141300197744801) (lf 8117261021547782684680) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870068535266394278) (lf 7305703376888051138596) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178765))) (node (node (node (lf 1122437) (lf 3195229) (lf 1122437) (lf 1122437)) (node (lf 128655344124066) (lf 1112479277309526028) (lf 128655344124066) (lf 128655344124066)) (node (lf 6107619411) (lf 8707601870102859120652) (lf 6107619411) (lf 6107619411)) (node (lf 9372026984762366017710) (lf 1153052355081388112) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1204243) (lf 16107765827) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320592) (lf 738675004706947098) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 139103053766869) (lf 129753378816036) (lf 139103053766869) (lf 139103053766869)) (lf 8658034793)) (node (node (lf 6375612447) (lf 1008916277895102488) (lf 6375612447) (lf 6375612447)) (node (lf 2056379) (lf 120958292295760) (lf 2056379) (lf 2056379)) (node (lf 15504023779) (lf 8191345245313766752282) (lf 15504023779) (lf 15504023779)) (lf 140203773386943)) (node (node (lf 125906229436579) (lf 1117010368754810966) (lf 125906229436579) (lf 125906229436579)) (node (lf 125358554317000) (lf 8781388844198808289288) (lf 125358554317000) (lf 125358554317000)) (node (lf 132506789404841) (lf 1071946878650286116) (lf 132506789404841) (lf 132506789404841)) (lf 3391773))) (node (node (node (lf 891803995751907463) (lf 3211625) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 1941677) (lf 999897532962947084) (lf 1941677) (lf 1941677)) (node (lf 5839052823) (lf 8781541968785162420236) (lf 5839052823) (lf 5839052823)) (node (lf 1085498367919587504) (lf 9445804944504986124382) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14429708439) (lf 1008898685172187176) (lf 14429708439) (lf 14429708439)) (node (lf 1098979476296319140) (lf 1112497970349654048) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 105785658228184424664186958) (lf 130855172161606) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 8523833403)) (node (node (lf 999903581552459926) (lf 9150359765465805717532) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1135012671697354908) (lf 1112516666208354398) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 128108474425509) (lf 8781388857392947822624) (lf 128108474425509) (lf 128108474425509)) (lf 70926620958785)) (node (node (lf 15503532199) (lf 1080990368768245846) (lf 15503532199) (lf 15503532199)) (node (lf 1035945575462789254) (lf 1152996279988125704) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7315742819) (lf 8781541988576371720240) (lf 7315742819) (lf 7315742819)) (lf 3408175))) (node (node (node (lf 6198790635083801870468) (lf 3391859) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7449468967) (lf 16577151002) (lf 7449468967) (lf 7449468967)) (node (lf 6510256153) (lf 9445732841830971326476) (lf 6510256153) (lf 6510256153)) (lf 2056419)) (node (node (lf 10404224882845128286226) (lf 1135012668878323776) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1368215) (lf 891802894159364132) (lf 1368215) (lf 1368215)) (node (lf 6510338141) (lf 129757942218856) (lf 6510338141) (lf 6510338141)) (lf 68727329366109)) (node (node (lf 88521223381137) (lf 9150593959243499175976) (lf 88521223381137) (lf 88521223381137)) (node (lf 17114325179) (lf 84671522357256) (lf 17114325179) (lf 17114325179)) (node (lf 57731273482311) (lf 1071944679627030560) (lf 57731273482311) (lf 57731273482311)) (lf 9482770506746634698944)) (node (node (lf 57728185999369) (lf 12013600776) (lf 57728185999369) (lf 57728185999369)) (node (lf 1794255) (lf 108861046964236) (lf 1794255) (lf 1794255)) (node (lf 68726792429613) (lf 990900775847329862) (lf 68726792429613) (lf 68726792429613)) (lf 3506487)))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123428) (lf 9395658764) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 909391) (lf 720652911562194956) (lf 909391) (lf 909391)) (node (lf 13503584176538181550126) (lf 9445804931310846591046) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 148439304617990) (lf 3309953) (lf 148439304617990) (lf 148439304617990)) (node (lf 97318524493969) (lf 16577708126) (lf 97318524493969) (lf 97318524493969)) (node (lf 16846119067) (lf 120957017227296) (lf 16846119067) (lf 16846119067)) (lf 16443547829)) (node (node (lf 121506572230797) (lf 131956697333860) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526425) (lf 1112518862144634928) (lf 12953526425) (lf 12953526425)) (node (lf 141302345490653) (lf 8707655920994969059354) (lf 141302345490653) (lf 141302345490653)) (lf 2089087)) (node (node (lf 1351717) (lf 131954818580532) (lf 1351717) (lf 1351717)) (node (lf 17248559281) (lf 6051252706886319079432) (lf 17248559281) (lf 17248559281)) (node (lf 1908841) (lf 8707655926492527198244) (lf 1908841) (lf 1908841)) (lf 3293453))) (node (node (node (lf 1105927) (lf 3162463) (lf 1105927) (lf 1105927)) (node (lf 59926672416781) (lf 1112485874379390988) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698602707) (lf 792710505600253964) (lf 14698602707) (lf 14698602707)) (node (lf 9372022478413690945710) (lf 9445732885811436437596) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14161240211) (lf 131951597060120) (lf 14161240211) (lf 14161240211)) (node (lf 483379) (lf 98416626106394) (lf 483379) (lf 483379)) (node (lf 139103322218701) (lf 11811815472) (lf 139103322218701) (lf 139103322218701)) (lf 141303956283625)) (node (node (lf 6375596055) (lf 1135017067461705752) (lf 6375596055) (lf 6375596055)) (node (lf 16845856923) (lf 135805256138832) (lf 16845856923) (lf 16845856923)) (node (lf 15504007331) (lf 8560289133987883630618) (lf 15504007331) (lf 15504007331)) (lf 9445881518900173848766)) (node (node (lf 125906229436549) (lf 131956697792612) (lf 125906229436549) (lf 125906229436549)) (node (lf 125358554316932) (lf 8117360100739585015816) (lf 125358554316932) (lf 125358554316932)) (node (lf 136904835899561) (lf 8781641061171104284708) (lf 136904835899561) (lf 136904835899561)) (lf 3178785))) (node (node (node (lf 1188972293469052934) (lf 3441003) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 130304007577765) (lf 1112516660705427468) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609976533143) (lf 1044912086343876620) (lf 122609976533143) (lf 122609976533143)) (lf 1007733)) (node (node (lf 1677910025) (lf 109962706681900) (lf 1677910025) (lf 1677910025)) (node (lf 93696104730989123072213014) (lf 1112510064977739808) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862871) (lf 15570108496) (lf 140202833862871) (lf 140202833862871)) (lf 16980599003)) (node (node (lf 53328528793629) (lf 1080958479172468766) (lf 53328528793629) (lf 53328528793629)) (node (lf 1564735) (lf 5682227753418909384712) (lf 1564735) (lf 1564735)) (node (lf 134706081112293) (lf 8560081971703559094304) (lf 134706081112293) (lf 134706081112293)) (lf 14167680481138641207360)) (node (node (lf 15503515783) (lf 1144046261780856928) (lf 15503515783) (lf 15503515783)) (node (lf 128106595147913) (lf 8781641045777941495816) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726115) (lf 1062946276331094064) (lf 15906726115) (lf 15906726115)) (lf 3522863))) (node (node (node (lf 7379454317793767399558) (lf 3424633) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12819243183) (lf 12013830180) (lf 12819243183) (lf 12819243183)) (node (lf 1549304248956256280) (lf 8781713105571002810380) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 1728691)) (node (node (lf 102814874558611) (lf 125357748519012) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515577) (lf 990882084149420068) (lf 1515577) (lf 1515577)) (node (lf 6510338129) (lf 140753461313646) (lf 6510338129) (lf 6510338129)) (lf 141304224768221)) (node (node (lf 106113677861009) (lf 1080959579623637036) (lf 106113677861009) (lf 106113677861009)) (node (lf 9371810785588751483038) (lf 108860778528776) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 108203214782563847118798918) (lf 8707854082677108604960) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195139)) (node (node (lf 89464347826477860678582280) (lf 806234502379896840) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1810637) (lf 127552744914956) (lf 1810637) (lf 1810637)) (node (lf 13429788191944845590572) (lf 1071965570347958342) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3440955))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 155653) (lf 155653)) (node (lf 128104984289447) (lf 1112510063367127048) (lf 128104984289447) (lf 128104984289447)) (node (lf 15906480269) (lf 6493947545257412608012) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007368015970476) (lf 8781641079862801956934) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 147337511141389) (lf 3416479) (lf 147337511141389) (lf 147337511141389)) (node (lf 16040583343) (lf 16577331248) (lf 16040583343) (lf 16040583343)) (node (lf 6241869851) (lf 108861986488346) (lf 6241869851) (lf 6241869851)) (lf 8389566565)) (node (node (lf 981886983818403986) (lf 963886878154211412) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362543129) (lf 1112511164757819428) (lf 4362543129) (lf 4362543129)) (node (lf 70925010329633) (lf 7305649328194964455450) (lf 70925010329633) (lf 70925010329633)) (lf 141304224719085)) (node (node (lf 8264866511433774596240) (lf 1008916279237279788) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 11806492703664705568816) (lf 129751499767816) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 131407277777095) (lf 8781650066171335786528) (lf 131407277777095) (lf 131407277777095)) (lf 3383707))) (node (node (node (lf 89070240841860) (lf 3260753) (lf 89070240841860) (lf 89070240841860)) (node (lf 11745468579) (lf 1112473779751305228) (lf 11745468579) (lf 11745468579)) (node (lf 184724396580942) (lf 8781370831999322030092) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735759) (lf 1044957166320730192) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 97317584773261) (lf 131951999082526) (lf 97317584773261) (lf 97317584773261)) (node (lf 97318390276241) (lf 16577822828) (lf 97318390276241) (lf 97318390276241)) (node (lf 12839492374438441861204) (lf 140748226822176) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 974935)) (node (node (lf 14832345229) (lf 1135043455203901560) (lf 14832345229) (lf 14832345229)) (node (lf 9150449853405299277976) (lf 108859637760070) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123709958095008) (lf 8781541976481743814682) (lf 123709958095008) (lf 123709958095008)) (lf 115457101795695841518534718)) (node (node (lf 29140078370853) (lf 9371954901322555981888) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445602264933327044768) (lf 8781370829800298774536) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1621361843598311524) (lf 8707755005684329529380) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3260687))) (node (node (node (lf 581639) (lf 3309923) (lf 581639) (lf 581639)) (node (lf 1450157) (lf 98415686582284) (lf 1450157) (lf 1450157)) (node (lf 1531287651155091538) (lf 8781442889593360089100) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 132507192074417) (lf 9445795936206219739228) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10268893331) (lf 109961767157790) (lf 10268893331) (lf 10268893331)) (node (lf 1466531) (lf 1112516661644951578) (lf 1466531) (lf 1466531)) (node (lf 9298167940976811278492) (lf 130853695766576) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 1121531563521933496)) (node (node (lf 122606352326811) (lf 1080981568514342936) (lf 122606352326811) (lf 122606352326811)) (node (lf 16980074677) (lf 999920075568562268) (lf 16980074677) (lf 16980074677)) (node (lf 64328745951333) (lf 9445777885523826507802) (lf 64328745951333) (lf 64328745951333)) (lf 70927023841345)) (node (node (lf 8412526040113556504708) (lf 1080981572540874836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 8117459179931387346952) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9150666052579048063144) (lf 8781713118765142343716) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195173))) (node (node (node (lf 110511187370119) (lf 3342701) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906218149) (lf 1112519959240359948) (lf 15906218149) (lf 15906218149)) (node (lf 6510272597) (lf 8560280119092047478796) (lf 6510272597) (lf 6510272597)) (lf 2007267)) (node (node (lf 87971199107208) (lf 109963646206010) (lf 87971199107208) (lf 87971199107208)) (node (lf 2023609) (lf 1071944679626792992) (lf 2023609) (lf 2023609)) (node (lf 9371954918371161194702) (lf 127558113624156) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 16846250171)) (node (node (lf 10625756967207516209176) (lf 1080958479843557416) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523341883) (lf 630578719991365640) (lf 8523341883) (lf 8523341883)) (node (lf 16443613413) (lf 8191246169420499304480) (lf 16443613413) (lf 16443613413)) (lf 141304358904033)) (node (node (lf 31339370061861) (lf 1117024664285020260) (lf 31339370061861) (lf 31339370061861)) (node (lf 745539) (lf 9445732839631948070920) (lf 745539) (lf 745539)) (node (lf 1958123) (lf 8781641067768174051376) (lf 1958123) (lf 1958123)) (lf 3375413)))) (node (node (node (node (lf 286727) (lf 3227975) (lf 286727) (lf 286727)) (node (lf 128104984289445) (lf 1062924286098300936) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449747535) (lf 8191048000041778364428) (lf 7449747535) (lf 7449747535)) (node (lf 69826438324327) (lf 8781650087062056714310) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 774704907479523460) (lf 3383707) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 35737416622125) (lf 1466448) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832853203) (lf 127553684439066) (lf 14832853203) (lf 14832853203)) (lf 16712114405)) (node (node (lf 51129505521691) (lf 1117010364996714582) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639513) (lf 1153011673151234084) (lf 8120639513) (lf 8120639513)) (node (lf 70925010313297) (lf 8707601877799440515098) (lf 70925010313297) (lf 70925010313297)) (lf 17249050861)) (node (node (lf 8265006124671490523280) (lf 1117024660526923820) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 11806492703664302850080) (lf 6051225685288554807304) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 127008828350631) (lf 9445777888822361391136) (lf 127008828350631) (lf 127008828350631)) (lf 3260681))) (node (node (node (lf 2483134469) (lf 3424599) (lf 2483134469) (lf 2483134469)) (node (lf 128654538801314) (lf 1112477078286237708) (lf 128654538801314) (lf 128654538801314)) (node (lf 184724396580942) (lf 738667310071709708) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773485231) (lf 1062977062656868432) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 96767761850508) (lf 1008911876090257472) (lf 96767761850508) (lf 96767761850508)) (node (lf 7084346957107568115856) (lf 16577839214) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12839492374438441811996) (lf 120957285662756) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 2023639)) (node (node (lf 52229017165851) (lf 1080956279746527256) (lf 52229017165851) (lf 52229017165851)) (node (lf 1564859) (lf 999907980940656710) (lf 1564859) (lf 1564859)) (node (lf 6913040483) (lf 1062934181703188506) (lf 6913040483) (lf 6913040483)) (lf 141304358887615)) (node (node (lf 88255274414894044227608580) (lf 1008923977697722454) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15369674953) (lf 8117306057544056471560) (lf 15369674953) (lf 15369674953)) (node (lf 132506789404901) (lf 999889283538616356) (lf 132506789404901) (lf 132506789404901)) (lf 3162395))) (node (node (node (lf 13355786375) (lf 3424615) (lf 13355786375) (lf 13355786375)) (node (lf 11611185293) (lf 990868891822161932) (lf 11611185293) (lf 11611185293)) (node (lf 1761367) (lf 8191246158425383026700) (lf 1761367) (lf 1761367)) (node (lf 141303419347121) (lf 9445777922907221852254) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10671546515) (lf 837761899331797032) (lf 10671546515) (lf 10671546515)) (node (lf 11363716797751741530148) (lf 1112518860668239898) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332690001951) (lf 122059079008326) (lf 53332690001951) (lf 53332690001951)) (lf 8389615707)) (node (node (lf 999887088878043286) (lf 1117024659184746520) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 16980123805) (lf 1153057309057876060) (lf 16980123805) (lf 16980123805)) (node (lf 13134604257418382426148) (lf 8117306070738196004896) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 70926889590881)) (node (node (lf 6912598055) (lf 1080987070233313366) (lf 6912598055) (lf 6912598055)) (node (lf 1035945575865450695) (lf 999873890375827464) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9150666052578913616040) (lf 8191246178216592326704) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3424553))) (node (node (node (lf 110511187435657) (lf 3309935) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288719399) (lf 10335182874) (lf 3288719399) (lf 3288719399)) (node (lf 6510272537) (lf 8560289126291302236172) (lf 6510272537) (lf 6510272537)) (lf 2023651)) (node (node (lf 1269787) (lf 1008911879311720512) (lf 1269787) (lf 1269787)) (node (lf 1564839) (lf 792723697793630244) (lf 1564839) (lf 1564839)) (node (lf 9371954918370892693662) (lf 127558247841886) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 68727732019293)) (node (node (lf 123705863954585) (lf 1080980470076440616) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114341567) (lf 8707493781512778776584) (lf 17114341567) (lf 17114341567)) (node (lf 9003074085041039229092) (lf 990879885126402080) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 9482770506747171700960)) (node (node (lf 57728185999397) (lf 1144052859924365436) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695949) (lf 87970325725196) (lf 1695949) (lf 1695949)) (node (lf 68726792478821) (lf 8707908134668730171440) (lf 68726792478821) (lf 68726792478821)) (lf 3408183)))) (node (node (node (node (lf 548899) (lf 3162443) (lf 548899) (lf 548899)) (node (lf 128105521225897) (lf 1071955126732570632) (lf 128105521225897) (lf 128105521225897)) (node (lf 647239) (lf 9445426597056309575692) (lf 647239) (lf 647239)) (node (lf 13503584176538450182222) (lf 9445777909713082318918) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 918828892453707908) (lf 3506559) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1369129474381430828) (lf 14765416540) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16846151899) (lf 96767761055776) (lf 16846151899) (lf 16846151899)) (lf 16980549845)) (node (node (lf 10805813403) (lf 1117015862554853472) (lf 10805813403) (lf 10805813403)) (node (lf 12416622745) (lf 1112511165563125808) (lf 12416622745) (lf 12416622745)) (node (lf 6510223393) (lf 792718202181648410) (lf 6510223393) (lf 6510223393)) (lf 16980549853)) (node (node (lf 15235063971) (lf 9372080991117006307372) (lf 15235063971) (lf 15235063971)) (node (lf 12953526449) (lf 8191047997842755108872) (lf 12953526449) (lf 12953526449)) (node (lf 9076843046387410583718) (lf 792723699739787300) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195149))) (node (node (node (lf 11074117765) (lf 3277149) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 792710503654096908) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 8781388846397831544844) (lf 14430150867) (lf 14430150867)) (node (lf 8855513644349823500462) (lf 8560289170271767347292) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10109185075051814371347) (lf 131956428505155) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 8855301943827497287824) (lf 806234503587856410) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 121510733455517) (lf 130852890460196) (lf 121510733455517) (lf 121510733455517)) (lf 8658034745)) (node (node (lf 2080595991) (lf 1035937875659374616) (lf 2080595991) (lf 2080595991)) (node (lf 16845856923) (lf 122057803939920) (lf 16845856923) (lf 16845856923)) (node (lf 15772459235) (lf 8560280126788628873242) (lf 15772459235) (lf 15772459235)) (lf 9445881521099734106334)) (node (node (lf 125905692598437) (lf 1035951073020133472) (lf 125905692598437) (lf 125905692598437)) (node (lf 116561924391044) (lf 9445471630853560107016) (lf 116561924391044) (lf 116561924391044)) (node (lf 136904835915945) (lf 1153011673150914596) (lf 136904835915945) (lf 136904835915945)) (lf 3359007))) (node (node (node (lf 1122313) (lf 3228009) (lf 1122313) (lf 1122313)) (node (lf 15906218125) (lf 1044912086343639052) (lf 15906218125) (lf 15906218125)) (node (lf 52232641470535) (lf 9445624755439914237964) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153054011731837104) (lf 8781713156148537688168) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14429642887) (lf 1026913083681701928) (lf 14429642887) (lf 14429642887)) (node (lf 516153) (lf 98417028759584) (lf 516153) (lf 516153)) (node (lf 105784551419033653416149022) (lf 140750776959046) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8255266875)) (node (node (lf 1318945) (lf 9150422815860589019164) (lf 1318945) (lf 1318945)) (node (lf 1135012671697289372) (lf 1071986465699643500) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 15906676963) (lf 792721500716531744) (lf 15906676963) (lf 15906676963)) (lf 14167680482238421467232)) (node (node (lf 11745419427) (lf 1117024663345496150) (lf 11745419427) (lf 11745419427)) (node (lf 1035945575865442438) (lf 8191345235418162102280) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8255283307) (lf 990888681219424304) (lf 8255283307) (lf 8255283307)) (lf 3440943))) (node (node (node (lf 7379382255801213173892) (lf 3424627) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449600047) (lf 12013797408) (lf 7449600047) (lf 7449600047)) (node (lf 8120868889) (lf 8707908114877520871436) (lf 8120868889) (lf 8120868889)) (lf 2056403)) (node (node (lf 10404368998033204142098) (lf 1144019868133081152) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 2023591) (lf 1112497970618089508) (lf 2023591) (lf 2023591)) (node (lf 53332690051153) (lf 130857453863016) (lf 53332690051153) (lf 53332690051153)) (lf 14020102025499227619420)) (node (node (lf 123705863938201) (lf 1080989266169593896) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819226783) (lf 87970057289736) (lf 12819226783) (lf 12819226783)) (node (lf 61029942616135) (lf 1153009474127659040) (lf 61029942616135) (lf 61029942616135)) (lf 9482770504547611443392)) (node (node (lf 89464347826477860678582308) (lf 16577003528) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1925327) (lf 9395896332) (lf 1925327) (lf 1925327)) (node (lf 1639378441399517284) (lf 999907975236288582) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3522871)))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 1335429) (lf 1335429)) (node (lf 8560081976655523119240) (lf 12013633548) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14966972615) (lf 8117288045344570212364) (lf 14966972615) (lf 14966972615)) (node (lf 110621361574202983892762670) (lf 999920069864292432) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 148439304618014) (lf 94567664214060) (lf 148439304618014) (lf 148439304618014)) (node (lf 132503030849705) (lf 15570108467) (lf 132503030849705) (lf 132503030849705)) (node (lf 1810525) (lf 122056528871456) (lf 1810525) (lf 1810525)) (lf 16443416757)) (node (node (lf 14832345243) (lf 131956831551590) (lf 14832345243) (lf 14832345243)) (node (lf 16711688377) (lf 1071953475719815216) (lf 16711688377) (lf 16711688377)) (node (lf 123710025212065) (lf 891797393983979546) (lf 123710025212065) (lf 123710025212065)) (lf 70927023726687)) (node (node (lf 24741763391523) (lf 1035937878343729216) (lf 24741763391523) (lf 24741763391523)) (node (lf 17248559265) (lf 8117288043145546956808) (lf 17248559265) (lf 17248559265)) (node (lf 66527500755045) (lf 8781442902787499622436) (lf 66527500755045) (lf 66527500755045)) (lf 3326221))) (node (node (node (lf 73735) (lf 3277151) (lf 73735) (lf 73735)) (node (lf 59926403915789) (lf 891789696731340812) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 8117360102938608271372) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 8707908158857985982556) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 945853788618670227) (lf 756690508969213980) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 417827) (lf 135800021450778) (lf 417827) (lf 417827)) (node (lf 139103053717661) (lf 120958090969136) (lf 139103053717661) (lf 139103053717661)) (lf 141303956185273)) (node (node (lf 6375858207) (lf 7896161310237346398232) (lf 6375858207) (lf 6375858207)) (node (lf 12953542837) (lf 135805524607056) (lf 12953542837) (lf 12953542837)) (node (lf 1053968771944571042) (lf 8707863086577828479002) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 9408965512754617893054)) (node (node (lf 6641602578041397330052) (lf 131956832010342) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 8191147077034557440008) (lf 1630279) (lf 1630279)) (node (lf 136905372803273) (lf 9445723847825856102436) (lf 136905372803273) (lf 136905372803273)) (lf 3211553))) (node (node (node (lf 1188972293469052932) (lf 3539307) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11879686285) (lf 1112518859728715788) (lf 11879686285) (lf 11879686285)) (node (lf 1108007568553951430) (lf 1062926485121794060) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1007667)) (node (node (lf 2214797321) (lf 1008900884195442732) (lf 2214797321) (lf 2214797321)) (node (lf 1515699) (lf 1044923081459916832) (lf 1515699) (lf 1515699)) (node (lf 123710025162911) (lf 15838576720) (lf 123710025162911) (lf 123710025162911)) (lf 16980598971)) (node (node (lf 35736342749209) (lf 1008916278297755678) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592303) (lf 5903588682303826657288) (lf 4362592303) (lf 4362592303)) (node (lf 15906709733) (lf 8707655924293503942688) (lf 15906709733) (lf 15906709733)) (lf 141304359002361)) (node (node (lf 8486285992611741450374) (lf 9298276029010826690656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012041) (lf 9445723832432693313544) (lf 15638012041) (lf 15638012041)) (node (lf 16846266603) (lf 1071953475720052784) (lf 16846266603) (lf 16846266603)) (lf 3178801))) (node (node (node (lf 7379454317793767399556) (lf 3449251) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16040468655) (lf 11006828580) (lf 16040468655) (lf 16040468655)) (node (lf 1794139) (lf 9445804899425009385484) (lf 1794139) (lf 1794139)) (lf 9224480056518695862450)) (node (node (lf 120409073885339) (lf 126457260146790) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362543157) (lf 990882085961695268) (lf 4362543157) (lf 4362543157)) (node (lf 8657838175) (lf 6051252716781923729434) (lf 8657838175) (lf 8657838175)) (lf 17249050875)) (node (node (lf 123705863905425) (lf 1080969475228434476) (lf 123705863905425) (lf 123705863905425)) (node (lf 1581121) (lf 9127460872) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798886) (lf 8781641058972081029152) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227907)) (node (node (lf 89464347826477860678565896) (lf 1112479277041090568) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1941709) (lf 129751768203276) (lf 1941709) (lf 1941709)) (node (lf 1639378441399468076) (lf 1153030364848586822) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3522875))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 286725) (lf 286725)) (node (lf 128104447402121) (lf 999873890375589896) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 7305604284502109274124) (lf 1695823) (lf 1695823)) (node (lf 9298226494919463764140) (lf 9445723866517553774662) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1206988891270258692) (lf 3441021) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1071961176731410598) (lf 13289021510) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6376087579) (lf 10335420442) (lf 6376087579) (lf 6376087579)) (lf 8389566517)) (node (node (lf 981886983952621714) (lf 131955623592020) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120705081) (lf 1062947929356861476) (lf 8120705081) (lf 8120705081)) (node (lf 6510321745) (lf 738675006653104154) (lf 6510321745) (lf 6510321745)) (lf 141304224719069)) (node (node (lf 8265006124671624773784) (lf 131954818514988) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 11806492703664705568800) (lf 130851011411976) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 131407277777063) (lf 9445732852826087604256) (lf 131407277777063) (lf 131407277777063)) (lf 3178761))) (node (node (node (lf 1089541) (lf 3293521) (lf 1089541) (lf 1089541)) (node (lf 12550791341) (lf 720652909616037900) (lf 12550791341) (lf 12550791341)) (node (lf 184724396580942) (lf 9445453618654073847820) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735727) (lf 1062971565098647632) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 97317584773257) (lf 131952670171176) (lf 97317584773257) (lf 97317584773257)) (node (lf 132503030833321) (lf 15972810803) (lf 132503030833321) (lf 132503030833321)) (node (lf 12839366271999406669852) (lf 96768029491236) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2040055)) (node (node (lf 990879889489084556) (lf 1144050654458658936) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1531963) (lf 135802974240838) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 990876586591518746) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304358985967)) (node (node (lf 55528357437477) (lf 1117024661869101120) (lf 55528357437477) (lf 55528357437477)) (node (lf 581699) (lf 9445453616455050592264) (lf 581699) (lf 581699)) (node (lf 1621353597059760168) (lf 8781541981979301953572) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3293455))) (node (node (node (lf 4764917767) (lf 3391845) (lf 4764917767) (lf 4764917767)) (node (lf 11879686285) (lf 135799081926668) (lf 11879686285) (lf 11879686285)) (node (lf 14832804051) (lf 9445525676248111906828) (lf 14832804051) (lf 14832804051)) (node (lf 141303419363505) (lf 9445804943405474496604) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10671562903) (lf 1008893187614048286) (lf 10671562903) (lf 10671562903)) (node (lf 1466515) (lf 1062934181702950938) (lf 1466515) (lf 1466515)) (node (lf 9298154428528259072156) (lf 140749300564016) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 1153058410315186360)) (node (node (lf 122606352326807) (lf 9150548914451132366872) (lf 122606352326807) (lf 122606352326807)) (node (lf 12550774941) (lf 1112516666074136668) (lf 12550774941) (lf 12550774941)) (node (lf 59930430971941) (lf 8781713113267584204826) (lf 59930430971941) (lf 59930430971941)) (lf 70927023808609)) (node (node (lf 8412526040113757855876) (lf 9150548947436481200212) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023060679) (lf 8191246156226359771144) (lf 127008023060679) (lf 127008023060679)) (node (lf 8855486620552901755048) (lf 9445804912619148918820) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3227941))) (node (node (node (lf 92919001325701) (lf 3162479) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739076749) (lf 1152998479011143692) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120885333) (lf 8707854071681992327180) (lf 8120885333) (lf 8120885333)) (lf 2007251)) (node (node (lf 101165808427158) (lf 1008908580776837178) (lf 101165808427158) (lf 101165808427158)) (node (lf 1564851) (lf 1071955128343183392) (lf 1564851) (lf 1564851)) (node (lf 8265145767599913156766) (lf 129757136912476) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9372081034554964132026)) (node (node (lf 88521357631633) (lf 1080969474959999016) (lf 88521357631633) (lf 88521357631633)) (node (lf 4228243487) (lf 8117197971152999383048) (lf 4228243487) (lf 4228243487)) (node (lf 134706081079461) (lf 8707755003485306273824) (lf 134706081079461) (lf 134706081079461)) (lf 141304358904001)) (node (node (lf 26940786647049) (lf 1117024664419237990) (lf 26940786647049) (lf 26940786647049)) (node (lf 876611) (lf 8707908112678497615880) (lf 876611) (lf 876611)) (node (lf 1925347) (lf 8560289146082511536176) (lf 1925347) (lf 1925347)) (lf 3424565)))) (node (node (node (node (lf 548871) (lf 3260743) (lf 548871) (lf 548871)) (node (lf 101716168319113) (lf 1062947927477813256) (lf 101716168319113) (lf 101716168319113)) (node (lf 663631) (lf 8559982881516640485388) (lf 663631) (lf 663631)) (node (lf 61030076833839) (lf 9445732873716808532038) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 918820095555379332) (lf 3408255) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 35737416622121) (lf 974928) (lf 35737416622121) (lf 35737416622121)) (node (lf 16846135515) (lf 129752707727386) (lf 16846135515) (lf 16846135515)) (lf 16712114389)) (node (node (lf 51129237069837) (lf 1026943870007279712) (lf 51129237069837) (lf 51129237069837)) (node (lf 94300641436780481642561560) (lf 891811144321777712) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 53332555735073) (lf 8781388854094412939290) (lf 53332555735073) (lf 53332555735073)) (lf 17249050845)) (node (node (lf 1335331) (lf 1135039059036438572) (lf 1335331) (lf 1335331)) (node (lf 12953575601) (lf 7305604282303086018568) (lf 12953575601) (lf 12953575601)) (node (lf 131407143297191) (lf 8781713116566119088160) (lf 131407143297191) (lf 131407143297191)) (lf 3293449))) (node (node (node (lf 9463472261) (lf 3227993) (lf 9463472261) (lf 9463472261)) (node (lf 128655344124076) (lf 738667308125552652) (lf 128655344124076) (lf 128655344124076)) (node (lf 22549364817) (lf 8117306059743079727116) (lf 22549364817) (lf 22549364817)) (node (lf 140203773255855) (lf 1071984262045827152) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 96767761850504) (lf 1144019866924638272) (lf 96767761850504) (lf 96767761850504)) (node (lf 8855301943827497320616) (lf 17181335680) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 123709890978005) (lf 122056797306916) (lf 123709890978005) (lf 123709890978005)) (lf 2039929)) (node (node (lf 2214846487) (lf 1080958478769815576) (lf 2214846487) (lf 2214846487)) (node (lf 12819325083) (lf 1112511167039520838) (lf 12819325083) (lf 12819325083)) (node (lf 7181492323) (lf 1071941381092147226) (lf 7181492323) (lf 7181492323)) (lf 141304358756543)) (node (node (lf 125905424130211) (lf 1035945575461994582) (lf 125905424130211) (lf 125905424130211)) (node (lf 15369674957) (lf 8191093033839028895752) (lf 15369674957) (lf 15369674957)) (node (lf 136904835916005) (lf 1044925280483409956) (lf 136904835916005) (lf 136904835916005)) (lf 3195163))) (node (node (node (lf 13355901063) (lf 3457383) (lf 13355901063) (lf 13355901063)) (node (lf 15906218149) (lf 1112510063635562508) (lf 15906218149) (lf 15906218149)) (node (lf 5839151175) (lf 8560181039900245147660) (lf 5839151175) (lf 5839151175)) (node (lf 141303419314353) (lf 8781713150650979549278) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14429642899) (lf 109962438246440) (lf 14429642899) (lf 14429642899)) (node (lf 12416622757) (lf 1071955127940530202) (lf 12416622757) (lf 12416622757)) (node (lf 52232909938719) (lf 127556637229126) (lf 52232909938719) (lf 52232909938719)) (lf 8389615675)) (node (node (lf 999903581619609754) (lf 8264916049926136627228) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 864793395117523100) (lf 1044957166320730163) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 130307766132963) (lf 8191093047033168429088) (lf 130307766132963) (lf 130307766132963)) (lf 70926889590849)) (node (node (lf 11342766243) (lf 9150593984532266614870) (lf 11342766243) (lf 11342766243)) (node (lf 963883583378350214) (lf 1044909887320621064) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1925227) (lf 8560181059691454447664) (lf 1925227) (lf 1925227)) (lf 3375405))) (node (node (node (lf 110512261177481) (lf 3342703) (lf 110512261177481) (lf 110512261177481)) (node (lf 4228259887) (lf 12013748250) (lf 4228259887) (lf 4228259887)) (node (lf 8120885273) (lf 8707863078881247084556) (lf 8120885273) (lf 8120885273)) (lf 2023635)) (node (node (lf 17044376608787) (lf 131954281414720) (lf 17044376608787) (lf 17044376608787)) (node (lf 1564823) (lf 792723702357032996) (lf 1564823) (lf 1564823)) (node (lf 9371950412022486253726) (lf 129757271130206) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926889558125)) (node (node (lf 123705863954577) (lf 1080981569588084776) (lf 123705863954577) (lf 123705863954577)) (node (lf 12819325103) (lf 8781280757807751200776) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 999887084515360800) (lf 1892455) (lf 1892455)) (lf 9482770506747171700928)) (node (node (lf 57727112224777) (lf 806221308240166920) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794253) (lf 90169349013516) (lf 1794253) (lf 1794253)) (node (lf 59930565189677) (lf 8781695110963702595632) (lf 59930565189677) (lf 59930565189677)) (lf 3424567)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104984289417) (lf 1112519958971924488) (lf 128104984289417) (lf 128104984289417)) (node (lf 7449862223) (lf 6051252709085342334988) (lf 7449862223) (lf 7449862223)) (node (lf 13503516619794991923246) (lf 8781713137456840015942) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 148437157003270) (lf 3539327) (lf 148437157003270) (lf 148437157003270)) (node (lf 1369129474381430824) (lf 16577691740) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14967070875) (lf 108862389141536) (lf 14967070875) (lf 14967070875)) (lf 16980549813)) (node (node (lf 121506840682651) (lf 1135030261064368224) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622837) (lf 1044933531652653104) (lf 16711622837) (lf 16711622837)) (node (lf 8657838113) (lf 8191147086930162090010) (lf 8657838113) (lf 8657838113)) (lf 16980484317)) (node (node (lf 1368227) (lf 131954818531374) (lf 1368227) (lf 1368227)) (node (lf 12953526433) (lf 8559982879317617229832) (lf 12953526433) (lf 12953526433)) (node (lf 9076870068535266164902) (lf 8117360116132747804708) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244301))) (node (node (node (lf 1155205) (lf 3293533) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 806241099718197260) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 9445471633052583362572) (lf 14698586323) (lf 14698586323)) (node (lf 9372026984762365821102) (lf 8707863122861712195676) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10403111059) (lf 711652313672171544) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827363070096) (lf 1112479278249050138) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 139103322218709) (lf 140748495257636) (lf 139103322218709) (lf 139103322218709)) (lf 8121032761)) (node (node (lf 4228112411) (lf 131954818351128) (lf 4228112411) (lf 4228112411)) (node (lf 12819325083) (lf 135804584968272) (lf 12819325083) (lf 12819325083)) (node (lf 15369789603) (lf 8707854079378573721626) (lf 15369789603) (lf 15369789603)) (lf 9445881521099734106302)) (node (node (lf 125906229469349) (lf 131956429357152) (lf 125906229469349) (lf 125906229469349)) (node (lf 125358017413252) (lf 7305703361494888349704) (lf 125358017413252) (lf 125358017413252)) (node (lf 136905372803301) (lf 8191345250811324891172) (lf 136905372803301) (lf 136905372803301)) (lf 3440927))) (node (node (node (lf 1188963496369373188) (lf 3309929) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11879686309) (lf 1044933529236733964) (lf 11879686309) (lf 11879686309)) (node (lf 103367511432038389123694614) (lf 990868890010124300) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153054011731804336) (lf 9445804952201567518828) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 7895918115861830975622) (lf 131952670801960) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 466983) (lf 135800424103968) (lf 466983) (lf 466983)) (node (lf 105785658228184424664121374) (lf 14764703824) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 17114833147)) (node (node (lf 18144022470681) (lf 1135039057962696732) (lf 18144022470681) (lf 18144022470681)) (node (lf 1135009372759752860) (lf 1112519965682810988) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 130307497681061) (lf 8117360113933724549152) (lf 130307497681061) (lf 130307497681061)) (lf 14167680482238421270592)) (node (node (lf 15503515811) (lf 1117024664016584800) (lf 15503515811) (lf 15503515811)) (node (lf 15638012103) (lf 8560280116893024223240) (lf 15638012103) (lf 15638012103)) (node (lf 13355992209000642732130) (lf 999895880608383024) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3457327))) (node (node (node (lf 7379454313395251101828) (lf 3539315) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11142328850567662002214) (lf 16577200160) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8120967193) (lf 8781695091172493295628) (lf 8120967193) (lf 8120967193)) (lf 1859795)) (node (node (lf 10404369013426501156891) (lf 117661167124566) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 2023575) (lf 98417297195044) (lf 2023575) (lf 2023575)) (node (lf 70925010329693) (lf 130857722298476) (lf 70925010329693) (lf 70925010329693)) (lf 14020102025499227553884)) (node (node (lf 106113677893777) (lf 1080990365681238056) (lf 106113677893777) (lf 106113677893777)) (node (lf 17114325167) (lf 90169080578056) (lf 17114325167) (lf 17114325167)) (node (lf 57731273252903) (lf 8191345248612301635616) (lf 57731273252903) (lf 57731273252903)) (lf 9482761497348356702400)) (node (node (lf 89464347790445215167578120) (lf 806229004821676040) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1925339) (lf 120955675049996) (lf 1925339) (lf 1925339)) (node (lf 1639370194860933164) (lf 1044943972181082182) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3326265)))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (node (lf 8560118005452542083208) (lf 9396215820) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 16040714439) (lf 8191075021639542636556) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735787) (lf 1044956066809086032) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1216014783430770694) (lf 13422952515) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 106114751783057) (lf 16577790056) (lf 106114751783057) (lf 106114751783057)) (node (lf 68725987057755) (lf 127554087092256) (lf 68725987057755) (lf 68725987057755)) (lf 991351)) (node (node (lf 10805813389) (lf 136355549151352) (lf 10805813389) (lf 10805813389)) (node (lf 12416524441) (lf 1071953476324278320) (lf 12416524441) (lf 12416524441)) (node (lf 141302345490593) (lf 8191246166121964421146) (lf 141302345490593) (lf 141302345490593)) (lf 69827243663455)) (node (node (lf 55528088969251) (lf 1080987068756918336) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115288670369) (lf 8191075019440519381000) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273498665) (lf 891802891542118436) (lf 57731273498665) (lf 57731273498665)) (lf 3162383))) (node (node (node (lf 4764803079) (lf 3318163) (lf 4764803079) (lf 4764803079)) (node (lf 1351139265060642852) (lf 891811141905858572) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 981902380739747986) (lf 8191147079233580695564) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 141303419363565) (lf 8781695135152958406748) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2080579607) (lf 1008892088102420508) (lf 2080579607) (lf 2080579607)) (node (lf 417811) (lf 990890334647713818) (lf 417811) (lf 417811)) (node (lf 9298167940976811344076) (lf 122057602613296) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 1153058410315284712)) (node (node (lf 86441664369572614550798358) (lf 8265096191712208519192) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953542813) (lf 130853897093200) (lf 12953542813) (lf 12953542813)) (node (lf 1876069) (lf 8781650062872800903194) (lf 1876069) (lf 1876069)) (lf 2105473)) (node (node (lf 8412526040113757855906) (lf 136355549610104) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736550504854511682) (lf 8560081958509419560968) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136905372803241) (lf 8707863092075386617892) (lf 136905372803241) (lf 136905372803241)) (lf 3244321))) (node (node (node (lf 84122371432583) (lf 3178861) (lf 84122371432583) (lf 84122371432583)) (node (lf 15906250925) (lf 1071933684510515212) (lf 15906250925) (lf 15906250925)) (node (lf 1108007568553951382) (lf 1071933684510752780) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 111830139851395718072385586)) (node (node (lf 3825410057) (lf 131952939237420) (lf 3825410057) (lf 3825410057)) (node (lf 1564857) (lf 1044923082466983968) (lf 1564857) (lf 1564857)) (node (lf 140202833862863) (lf 15972810832) (lf 140202833862863) (lf 140202833862863)) (lf 17114816747)) (node (node (lf 53328528793625) (lf 131954818400286) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592287) (lf 6051162634893771505672) (lf 4362592287) (lf 4362592287)) (node (lf 130307766132901) (lf 8781442900588476366880) (lf 130307766132901) (lf 130307766132901)) (lf 141304359002337)) (node (node (lf 1384489) (lf 9372063005305799114848) (lf 1384489) (lf 1384489)) (node (lf 127556839325832) (lf 8560289124092278980616) (lf 127556839325832) (lf 127556839325832)) (node (lf 1941739) (lf 8191345257408394657840) (lf 1941739) (lf 1941739)) (lf 3211569))) (node (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 131403519221927) (lf 16577232932) (lf 131403519221927) (lf 131403519221927)) (node (lf 6376104027) (lf 87971265249306) (lf 6376104027) (lf 6376104027)) (lf 2007157)) (node (node (lf 837756402579759250) (lf 16107765904) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825639465) (lf 1112510065246175268) (lf 3825639465) (lf 3825639465)) (node (lf 6510338081) (lf 8560009910810986151962) (lf 6510338081) (lf 6510338081)) (lf 139105067180253)) (node (node (lf 123708011454617) (lf 9150449846254446313516) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862534705) (lf 120955406614536) (lf 70922862534705) (lf 70922862534705)) (node (lf 108203214755541699262988326) (lf 9445723845626832846880) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3318163)) (node (node (lf 97318121824421) (lf 806241099449761800) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679501) (lf 130851279847436) (lf 1679501) (lf 1679501)) (node (lf 9298240007368016167116) (lf 8191345269503022563398) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3350935))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 548869) (lf 548869)) (node (lf 101716705222821) (lf 1044933528968298504) (lf 101716705222821) (lf 101716705222821)) (node (lf 5436465223) (lf 693631313797922828) (lf 5436465223) (lf 5436465223)) (node (lf 9298240007367613317292) (lf 8560289158177139441734) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 95117487743109) (lf 3539325) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450033) (lf 16577511494) (lf 1450033) (lf 1450033)) (node (lf 104576584825608357357961242) (lf 120956614574106) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 7852564533)) (node (node (lf 1286173) (lf 1008923973939626070) (lf 1286173) (lf 1286173)) (node (lf 3825541145) (lf 1071946879254511652) (lf 3825541145) (lf 3825541145)) (node (lf 8657838173) (lf 8117306067439661121562) (lf 8657838173) (lf 8657838173)) (lf 17249050869)) (node (node (lf 8265006124671624773776) (lf 1080981569856520236) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11806492703664705503264) (lf 140746616209416) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 128108608413863) (lf 8707908125872637149216) (lf 128108608413863) (lf 128108608413863)) (lf 3211529))) (node (node (node (lf 872488965) (lf 3342673) (lf 872488965) (lf 872488965)) (node (lf 12550774947) (lf 806232303625043980) (lf 12550774947) (lf 12550774947)) (node (lf 22549241934) (lf 6493992581253686394892) (lf 22549241934) (lf 22549241934)) (node (lf 132507191861423) (lf 1071978764487606352) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 87970662154376) (lf 864785690951942188) (lf 87970662154376) (lf 87970662154376)) (node (lf 132504104607913) (lf 15973376110) (lf 132504104607913) (lf 132504104607913)) (node (lf 12839492374438441861148) (lf 108862657576996) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2089207)) (node (node (lf 1302559) (lf 1144052853481914492) (lf 1302559) (lf 1302559)) (node (lf 1414164371814629402) (lf 990900775847247923) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140752589668512) (lf 999883785980477466) (lf 140752589668512) (lf 140752589668512)) (lf 141304358985951)) (node (node (lf 88255274414894044227608610) (lf 1135039060378615872) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 680003) (lf 6493992579054663139336) (lf 680003) (lf 680003)) (node (lf 1621361843598311464) (lf 9445624768634053771300) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3326223))) (node (node (node (lf 10134560903) (lf 3539301) (lf 10134560903) (lf 10134560903)) (node (lf 15906250925) (lf 990868890009886732) (lf 15906250925) (lf 15906250925)) (node (lf 16443482325) (lf 891789697402585100) (lf 16443482325) (lf 16443482325)) (node (lf 141303419347177) (lf 8707908159957497610334) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10268893319) (lf 131951999713310) (lf 10268893319) (lf 10268893319)) (node (lf 64325255864357) (lf 1062947928685772826) (lf 64325255864357) (lf 64325255864357)) (node (lf 9298167940976408625308) (lf 13288210502) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 8523849851)) (node (node (lf 122608365609119) (lf 1080987066072563736) (lf 122608365609119) (lf 122608365609119)) (node (lf 16980074653) (lf 1112518865097424988) (lf 16980074653) (lf 16980074653)) (node (lf 64328745918501) (lf 9445795899922336022554) (lf 64328745918501) (lf 64328745918501)) (lf 70927023808577)) (node (node (lf 3154452519) (lf 9150593983432754987092) (lf 3154452519) (lf 3154452519)) (node (lf 127007083520135) (lf 8560181037701221892104) (lf 127007083520135) (lf 127007083520135)) (node (lf 9150634525732254580904) (lf 891809488611885104) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3326245))) (node (node (node (lf 110511187370117) (lf 3211631) (lf 110511187370117) (lf 110511187370117)) (node (lf 15906218125) (lf 1153019920293822476) (lf 15906218125) (lf 15906218125)) (node (lf 5839167513) (lf 8781641047976964751372) (lf 5839167513) (lf 5839167513)) (lf 2007219)) (node (node (lf 101165338640520) (lf 131953878761530) (lf 101165338640520) (lf 101165338640520)) (node (lf 1466535) (lf 1071944680231256096) (lf 1466535) (lf 1466535)) (node (lf 9371954918371161194654) (lf 130856648556636) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 2072701)) (node (node (lf 123705863954589) (lf 1008916278968844328) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523341871) (lf 8190984947447971807240) (lf 8523341871) (lf 8523341871)) (node (lf 15906676901) (lf 8781541979780278698016) (lf 15906676901) (lf 15906676901)) (lf 141304358772929)) (node (node (lf 57727649128485) (lf 1135043461646352504) (lf 57727649128485) (lf 57727649128485)) (node (lf 876635) (lf 9445795890026731372552) (lf 876635) (lf 876635)) (node (lf 2056427) (lf 8707863098672456384560) (lf 2056427) (lf 2056427)) (lf 3522869)))) (node (node (node (node (lf 286739) (lf 3293511) (lf 286739) (lf 286739)) (node (lf 128104447385737) (lf 1062924286836965384) (lf 128104447385737) (lf 128104447385737)) (node (lf 6375989319) (lf 8707556834106585333772) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324271) (lf 8707908146763358076998) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 918828891648401540) (lf 3441023) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35737416605737) (lf 2023504) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832853147) (lf 130852219371546) (lf 14832853147) (lf 14832853147)) (lf 16712114357)) (node (node (lf 51129505521677) (lf 1035951069262037088) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526453) (lf 98418102501424) (lf 12953526453) (lf 12953526453)) (node (lf 70925010313249) (lf 9445471640749164757018) (lf 70925010313249) (lf 70925010313249)) (lf 139104664527069)) (node (node (lf 11208532131) (lf 9298276000423524368428) (lf 11208532131) (lf 11208532131)) (node (lf 106115691323553) (lf 693629114774667272) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266394310) (lf 9445795903220870905888) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3326217))) (node (node (node (lf 11074084997) (lf 3539291) (lf 11074084997) (lf 11074084997)) (node (lf 128655344107682) (lf 806234502648332300) (lf 128655344107682) (lf 128655344107682)) (node (lf 1728595) (lf 8191093036038052151308) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017742) (lf 1153049056546455632) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 792721505079361672) (lf 123158724870211) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 8855234388183685070992) (lf 17181892736) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 139103322218715) (lf 127554355527716) (lf 139103322218715) (lf 139103322218715)) (lf 8121131113)) (node (node (lf 4228128799) (lf 963880281621315608) (lf 4228128799) (lf 4228128799)) (node (lf 1532059) (lf 1153057307581481030) (lf 1532059) (lf 1532059)) (node (lf 106993846205060452603936802) (lf 1153006175592775706) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 140204578824415)) (node (node (lf 125905692565667) (lf 131955758268502) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369674885) (lf 8707601867903835865096) (lf 15369674885) (lf 15369674885)) (node (lf 128108608659625) (lf 1062939679261327396) (lf 128108608659625) (lf 128108608659625)) (lf 3277083))) (node (node (node (lf 13356032135) (lf 3539303) (lf 13356032135) (lf 13356032135)) (node (lf 1417357) (lf 999876089398845452) (lf 1417357) (lf 1417357)) (node (lf 6376054855) (lf 8707754992490189996044) (lf 6376054855) (lf 6376054855)) (node (lf 1153054011731837160) (lf 9445795937305731367006) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10671546503) (lf 963862688898400296) (lf 10671546503) (lf 10671546503)) (node (lf 16443154597) (lf 1112485875721568288) (lf 16443154597) (lf 16443154597)) (node (lf 69825364451359) (lf 129755660517446) (lf 69825364451359) (lf 69825364451359)) (lf 8523833435)) (node (node (lf 999903581619609750) (lf 8486276978811053899804) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1135012671697354924) (lf 1044957167327445086) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 15638241507) (lf 8707601881097975398432) (lf 15638241507) (lf 15638241507)) (lf 70926889394241)) (node (node (lf 11745435815) (lf 1080989269256601686) (lf 11745435815) (lf 11745435815)) (node (lf 1035941177416278150) (lf 1062924286098538504) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7449976939) (lf 8707755012281399296048) (lf 7449976939) (lf 7449976939)) (lf 3440941))) (node (node (node (lf 110512261243017) (lf 3482023) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449485359) (lf 10335739930) (lf 7449485359) (lf 7449485359)) (node (lf 8120967253) (lf 8781650055176219508748) (lf 8120967253) (lf 8120967253)) (lf 2023603)) (node (node (lf 50029859659795) (lf 1116998270368809024) (lf 50029859659795) (lf 50029859659795)) (node (lf 2023615) (lf 891802890870874148) (lf 2023615) (lf 2023615)) (node (lf 1843297) (lf 130856782774366) (lf 1843297) (lf 1843297)) (lf 70926889492573)) (node (node (lf 123708011454623) (lf 1080987067146305576) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325087) (lf 9445363544462503018504) (lf 12819325087) (lf 12819325087)) (node (lf 61029942616163) (lf 1044923081460154400) (lf 61029942616163) (lf 61029942616163)) (lf 9482770506747171569856)) (node (node (lf 57727649128457) (lf 1112466082901360648) (lf 57727649128457) (lf 57727649128457)) (node (lf 1925325) (lf 96766418878476) (lf 1925325) (lf 1925325)) (node (lf 68726792478765) (lf 8781713125362212110384) (lf 68726792478765) (lf 68726792478765)) (lf 3473719)))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (node (lf 128105521160329) (lf 1153019920025387016) (lf 128105521160329) (lf 128105521160329)) (node (lf 778319) (lf 6493974566855176880140) (lf 778319) (lf 778319)) (node (lf 13503584176538449985582) (lf 9445795924111591833670) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 148439304486918) (lf 3277185) (lf 148439304486918) (lf 148439304486918)) (node (lf 1369129474381414440) (lf 14898937907) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14698569883) (lf 10738073632) (lf 14698569883) (lf 14698569883)) (lf 16443547861)) (node (node (lf 10537361549) (lf 1144037460319125600) (lf 10537361549) (lf 10537361549)) (node (lf 12953526441) (lf 1112516663121346608) (lf 12953526441) (lf 12953526441)) (node (lf 70925010214945) (lf 8560081968405024210970) (lf 70925010214945) (lf 70925010214945)) (lf 9445872513900345131228)) (node (node (lf 1859747) (lf 1080987067548958766) (lf 1859747) (lf 1859747)) (node (lf 12953460897) (lf 8707556831907562078216) (lf 12953460897) (lf 12953460897)) (node (lf 9076870067985174806694) (lf 8191147092427720228900) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260685))) (node (node (node (lf 1351813) (lf 3342685) (lf 1351813) (lf 1351813)) (node (lf 59926672416805) (lf 792710508217499660) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916691) (lf 7305703363693911605260) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762097385646) (lf 8781650099156684619868) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161207443) (lf 1008889889079164952) (lf 14161207443) (lf 14161207443)) (node (lf 434227) (lf 891797393312735258) (lf 434227) (lf 434227)) (node (lf 123709890928797) (lf 108863462883376) (lf 123709890928797) (lf 123709890928797)) (lf 113643749955258445950943288)) (node (node (lf 6375596059) (lf 1117002668952191000) (lf 6375596059) (lf 6375596059)) (node (lf 16845889723) (lf 127555362160720) (lf 16845889723) (lf 16845889723)) (node (lf 15772475619) (lf 8781641055673546145818) (lf 15772475619) (lf 15772475619)) (lf 9445881521099733975230)) (node (node (lf 125905424130181) (lf 1117015866312949856) (lf 125905424130181) (lf 125905424130181)) (node (lf 125358554284164) (lf 792708306576998408) (lf 125358554284164) (lf 125358554284164)) (node (lf 132506789388457) (lf 8707854084876131860516) (lf 132506789388457) (lf 132506789388457)) (lf 3490079))) (node (node (node (lf 1188972292462395396) (lf 3391851) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 97318390243469) (lf 1044912087350706188) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976631495) (lf 999876089399083020) (lf 122609976631495) (lf 122609976631495)) (lf 1153054011597586608)) (node (node (lf 1253401) (lf 1144006673993547816) (lf 1253401) (lf 1253401)) (node (lf 417831) (lf 990879885126164512) (lf 417831) (lf 417831)) (node (lf 140202833862875) (lf 14898937936) (lf 140202833862875) (lf 140202833862875)) (lf 16980599019)) (node (node (lf 35736342749213) (lf 1080956280149180446) (lf 35736342749213) (lf 35736342749213)) (node (lf 1135012671294636188) (lf 76974940848136) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 15369789605) (lf 8191147090228696973344) (lf 15369789605) (lf 15369789605)) (lf 14167680482238152835136)) (node (node (lf 15503581351) (lf 1135039062526099552) (lf 15503581351) (lf 15503581351)) (node (lf 13490512009) (lf 8707854069482969071624) (lf 13490512009) (lf 13490512009)) (node (lf 16040960235) (lf 1044931877553176624) (lf 16040960235) (lf 16040960235)) (lf 3506479))) (node (node (node (lf 7379454317793297612932) (lf 3252619) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879702695) (lf 11006271524) (lf 11879702695) (lf 11879702695)) (node (lf 1549304248956272724) (lf 9445777877827245113356) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 1859763)) (node (node (lf 10404369013426366930962) (lf 123158725263456) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9076653869361316282518) (lf 135800692539428) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690051105) (lf 140753327095916) (lf 53332690051105) (lf 53332690051105)) (lf 14020102025498824900700)) (node (node (lf 123705863938193) (lf 1117024660258488360) (lf 123705863938193) (lf 123705863938193)) (node (lf 17114325151) (lf 96766150443016) (lf 17114325151) (lf 17114325151)) (node (lf 61029808365639) (lf 8560280130087163756576) (lf 61029808365639) (lf 61029808365639)) (lf 3162371)) (node (node (lf 89464347826474012186542088) (lf 1112477078017802248) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 128657491869900) (lf 122055186694156) (lf 128657491869900) (lf 128657491869900)) (node (lf 1639378441399517228) (lf 1062958370958999622) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3359035)))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034123400) (lf 16577036300) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16040845519) (lf 8560009903114404757516) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735783) (lf 1071977664975962192) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 88520417976457) (lf 123154966773827) (lf 88520417976457) (lf 88520417976457)) (node (lf 132504104607919) (lf 15838576691) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332555816989) (lf 129753110380576) (lf 53332555816989) (lf 53332555816989)) (lf 1040503)) (node (node (lf 121506840682637) (lf 138554572406908) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711622825) (lf 108857020432435) (lf 16711622825) (lf 16711622825)) (node (lf 141302345474209) (lf 8560181047596826542106) (lf 141302345474209) (lf 141302345474209)) (lf 115457138711704186634747966)) (node (node (lf 29140078338083) (lf 9150593972437638709312) (lf 29140078338083) (lf 29140078338083)) (node (lf 141300197695649) (lf 8560009900915381501960) (lf 141300197695649) (lf 141300197695649)) (node (lf 66527500754985) (lf 8117459195324550135844) (lf 66527500754985) (lf 66527500754985)) (lf 3211535))) (node (node (node (lf 188423) (lf 3342687) (lf 188423) (lf 188423)) (node (lf 1351139265060642828) (lf 891789700019830796) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 1744981) (lf 8560081960708442816524) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 9445777921807710224476) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5838675991) (lf 131951865495580) (lf 5838675991) (lf 5838675991)) (node (lf 1482931) (lf 1112510064575086618) (lf 1482931) (lf 1482931)) (node (lf 8265136760400524181660) (lf 127555160834096) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9445854497302812360888)) (node (node (lf 88521357615255) (lf 9150539907251877609496) (lf 88521357615255) (lf 88521357615255)) (node (lf 16980123835) (lf 140749501890640) (lf 16980123835) (lf 16980123835)) (node (lf 57731139264549) (lf 8707908122574102265882) (lf 57731139264549) (lf 57731139264549)) (lf 70927023841401)) (node (node (lf 8412490009117514285188) (lf 138554572865660) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027664488512300269574) (lf 8707655911099364409352) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132506789159081) (lf 8781650068370359042084) (lf 132506789159081) (lf 132506789159081)) (lf 3277089))) (node (node (node (lf 110510650499207) (lf 3195245) (lf 110510650499207) (lf 110510650499207)) (node (lf 130304007577741) (lf 1071955127001006092) (lf 130304007577741) (lf 130304007577741)) (node (lf 1108003719927611542) (lf 1152998479011381260) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2023669)) (node (node (lf 88520954929289) (lf 131953073455150) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515687) (lf 1062937480237834272) (lf 1515687) (lf 1515687)) (node (lf 140202699612375) (lf 17180917840) (lf 140202699612375) (lf 140202699612375)) (lf 17114816731)) (node (node (lf 53330676293661) (lf 1080987066475216926) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523358271) (lf 6493884492663606050824) (lf 8523358271) (lf 8523358271)) (node (lf 16443580645) (lf 891800692518862880) (lf 16443580645) (lf 16443580645)) (lf 141304359002305)) (node (node (lf 22542605918217) (lf 9372081019704308629600) (lf 22542605918217) (lf 22542605918217)) (node (lf 745551) (lf 8707863076682223829000) (lf 745551) (lf 745551)) (node (lf 16040943843) (lf 8560280138883256778800) (lf 16040943843) (lf 16040943843)) (lf 3309873))) (node (node (node (lf 147336437276676) (lf 3219847) (lf 147336437276676) (lf 147336437276676)) (node (lf 131404458762415) (lf 11811577904) (lf 131404458762415) (lf 131404458762415)) (node (lf 6241869907) (lf 90170288537626) (lf 6241869907) (lf 6241869907)) (lf 8121131109)) (node (node (lf 981871590655615122) (lf 136352864796792) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120639541) (lf 999889283538378788) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329681) (lf 8707583863400931000346) (lf 70925010329681) (lf 70925010329681)) (lf 16980599021)) (node (node (lf 123708011454609) (lf 9298023798844391161900) (lf 123708011454609) (lf 123708011454609)) (node (lf 70922862469153) (lf 122054918258696) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407277777123) (lf 8560289137286418513952) (lf 131407277777123) (lf 131407277777123)) (lf 3326211)) (node (node (lf 92919941079177) (lf 1112485874110955528) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906611405) (lf 140746884644876) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368016167084) (lf 8560280150977884684358) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3375425))))))
set_option maxRecDepth 524288 in
private def p33009 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f1e2b985a29d5b0fe40518eac9f8b0b643f6887b0fa609d27e1c41f0912146c2724fc18802047c016808c9f7b009c7de478f8ffa1e3a7dfc3f91d593ef603f879b8f361ff441384269f77045475e4fb989fe10a203dc21500f301e400b807a9f6f178c13d822a9eef00f47964e8181b614240b147eb807a3e7a0e2c2d90cba3a043f541bd838a006c0de4e27891619ea3f9cf77081e10447134217842e0bda3dfc2d9100a1fca3d6c87f0f591e2e3c587be9ee317947b84fb58b96172429885968d731ae43ba4fb38f0e3ec643f87929f5f06cc10d4fad81b6038c45c4fab806e0ed2254c47109513ea636f87369f4f1e1c02a4fa591e623ac3a288ee9f47143c253445f8d56117a7d0c79310fe1e1c7cfc0db00a93e762f3867a9ebb104c7ae4f9b84963a927ccc24b1f2f0644117484b90f6212a7cac5e304591f863fe87e09f2710cc33d4f918bc63c9a438c8710cb9210600f81be8f6f21043db4f8f9f0219ea7c6c53d0be91e2e434878a9f17036c02c4f89885a3e1e2528f859062207a42fc85f10fe207a79cc3f91e99016e79c808080b3016c00080589f07111c2228f78905721ec4154f818bca0fda7bfc5e70f713df60cb80228f73179433d47ab8f5621f43dc4ef189123bc23e0c7fd0f813dee7bc83f69dc71aac7714f798bc2177c33d4f779eea37e420a8df29eeb102c2048e0a9ee712540804f71832e08c2792c51d1e493dbe39884e89edb1ca431a4f5580663d527b5c5e31ecd3da62448f4c9ecf092c7604f65832208a27b1c19103753d8600c81029ebf0fd41184f5d881a331a7adc03303223d2a7acc49502093d5e3fe879a9eab092c0494f5390d21efa418c87f10613d462f186349e9f144c2164f4d8bc60fda7a5c24b03753d2624484e89e8f178c7604f458a1610b27a1c51708593d061fe80350ac20ed279fc81f1e753cf62f182309e7714442164f398f361ff4413842c9e6f009c0404f358d561a9c2764f3387da0fac798c6ab0d4e138a797c19100453cb601380569e570cbc08047af90d21eba794c6450c693c9e0c882309e4b1ca42744f23806201da790c6fb0e0e19ea78fc04b07ae0f3a78ec1e71d3d3c6e1f783eb0c82160c3174f1984923c5e0c881be9e233c440404f1584aa0aaa1c8c391073e0bda789c2c50586008a788ce670bed3c3e28285131ae93c362828c609d3b009c0f78e9c9e1714147194f098b060f541e74f0783ba01da782c7750c4a1dba3efc83d0fbd38867818e2109f2141471c4e219e0638842788e289e0713ec28885071c35073673082f7079e0f440e6841b004610ec22e4e9187fe3a42780c07500e60c740724eff8392395a77ec50d0859218641e88609df70ff404944eb806e0eda273c4eb07e2139a311c3f307ea139230ec6230c3a0fda77cc0cd08b91fa635383710fd11cde35387369def0c7c10f4ef580aa1e763ce887d0f093bce17082dd02a13bc628d84c29037206c1f44eef81023bb62128eeb8f361ff441345c18d4a17023c4c8770f111b1635286c49dd31e7c3b2c87f10bd0e8e1b58765074522263ff888b11113b9e242813701e53b96403885c929339ac3c845c18b822522771c43308bd3b8640588770f413b7e41c887d1039200e4018805110d1f9643d87e48fef222c3fb4b89821a2e2276ec1d10b253b6e2a6867a9db30dd43194ed783e639f616c8e7d0f913aa634a82d08fcf04f416c8ea90f691e063c087e685930adc1644ed58d4e1b543994879826e31f20a6c87b10f1052e0a582ed02993b4e3c9887f0f753b463c0880290df34cc63181091aed2136437884c9d9f1a9434783150d7d3b3629885928fd31b8439b47838f061fa416c47cb90f61f2a765c10f18f93b2634c82d09d8f04340848c989d8b0b0435386e10cf50b4615f82d08d9b1b341944ec38bba3b060c8822a9d7f063c0ed4ebd891e03fa75dc6ab019210cc22e4eb98d4a1a2c49f46718ce215aa758c6a51d613ade1ad838987120b6473e87fe927b1a9449e4eb58d52075429c859081d31984339844881c703a417080e29d671c243ba84bd1d630c7c34686c29d5f26944f3874313d13ab608f8855806a02323b3c76706d61cda3bec77d10a93aae18d86c49cbf00d472f4ea990f61fb2753c6a512913a9601a83fd011d252618f86c4928b0c5c18e818890a3217c43f88508fab095c047459590de1f52110c1d10b29086e10d82df044124fe18f86c2927724ec49f894508c625224a0c3210d8924f619086c2927711bc4a08465127911be234846f12753a8e0eb85310b213a8634586bc9d3f00ac11a8e9d81023a6e148879310fe1f7274cc27b0c653a5e3cb883390d220ca74ac4350cf53a4e01481ed00ad3a462ee83f69d1f124433d4e8d80863a2e13780989d1312541fb47c580561f140404e87807a015a742c21500e93a0e18e82189d03220c438480790fa201a73fc2d90fc639f644587e89cf7082403a4e79803e39de2c183ce9ceb010c04c4e73841e01d2738c7911cdf21f43ce4e6d81be0bda735c87d0f5539a63d6887f0f3d399e430883d0f311f160d4879510ee1f12732c5450be90ca615c83289cc7107c31b4e618d52074417b41b7835a06dc0114e5f87fa0ed272ec31d0192117c72c80e70836012c03783ce93cb27942ce89769cb707442c84e5981921172101c21304060bda72bc52b0af5) (ReplayFast.packedGroup 6 0x120c08680f6a19b065c29d50a98d1e42a2865c3fb0ab63fba03dc0a500f5430e22790c2935b15cc4d650c984ee08aa439c417026e026a100c8730401431e21b8448a18b147c26150c3882215cc1de50c18bb642fe2ec867aa16b0ffc85a50bd8c961c2430150bb878209a42b68632a1731b9c25150b787f60fda85ac6010c0a1c2432a50b38d621d4a858c4990672040a857c4171e1142b61238600a1430fec8504ff38bae107431d8ff2a123105c84850ab8326160429d50a9862a1b02853c0a904362332852c021037d428e2eb8fe4a143159c7d5509f878242767708e74a13708d40f290999e6e3ecc79650978bba091c1155095892e19ea835c5d704b241aa849cfb31e6d424609b8096a11f17741239054a11b100c016809f2117094c04750899ce239d2843cfb10109414e0189052a10b0ffc841c7090bf942061fd83d70ace3fba439c63f083a175c052804b07f600c41eb9053076601d41e680e101be3aec0e6873104fe18d2100c0a500960fec01883d720a63fbc1d980750aa6156c100859110e541fe3cf8fb1010541f6051825f1d4941ee01d8056a0f300dc2b383b8a0ef0dc4370873a9db7156476d50758a621642839c3eb07e61802838c84d0f5141be219845ca0db175c835c63f0c01409620c9024a0d314f430050678bae18ec300506588fa1292736c0e11cd940e623e9038833f067c3bb50639eae01fa439c87307a141861348ec2a0bf134c41d880ca0bb0fec2b186050d260ee282dc5a7034a168a82cc8091f6201fa449c7b711261c8282bc8070f0941561fd86490ab61802829c3d7009601ca811c64110ca1ca4811505185ee413e06580cf0045413673780968f5f1ebc3d18096a0971f0c0d450498eca411e37785faa08b09147db50438b060f2a744c41f1d11410629e83b4a07f09a404c503d876640ee34b856aa07313c425250378a7a10fc1dc50358096008a819c6ef0bed40c675d83cca05f00a40f28056a05b028c813502b887e0eca814cfcb00e121561fe8854a04f0914752502580763a2a811c3f50c5d40860868082a03f14840c14f2f83263cba80ec0a50742060280dc3a1014a062280cc80507aa005c1db42b3814a085415950178c72139c1e1c56d08960f0a0c7c18f0045405624180f4a0271fec44a50118b1214ea807c3e7094d403600d822aa017155c2b4867aa013125443250078d1616b4298856aa00b1ca43b8500381be0842800c03100960f5c03a40119cd6120c00880f29fff39ac24180f7002300443f64ffd8ae60f027fdc86b101d3fe63fd83289fab0e3c7ea4ff7804e01fa7fac41d1fe7160c3194ff18076025a7bac2391e6d3dbe20e83cc9e5f15442bf853a9e4b00ec02a4f0980760262401c8030de53bfe358898a8b0b16140ed4ed78102000404c4eb38086397622783be9caf09bc73a4899826e3b9c44bc009012d222e2e7826f0c2d0846100821105ed220e02183be910300ec43fc7911cde026243ec3f91fdd21ee0258f2e90ef009c76b487587fe3aca439c4331cb921c62038fbc90d3101c2134865883e3c9242dc41f1edd21663508efe88df11d4237457d8d42395a2bdc6a10af915e63508578864f1a842bd42b985720c9a22ac6a308a91ade34e86b68e431a7c39047238d3e1c8a38fc69f0e3d0f0e1d283c2877b0e941de43c1874a0f0242bc59b13790b2e15b82ca877f0e941df47f38fe620a62038f74900b107478447fb900a1fea3ecc8050fb1205643d88148ef321ec3bc40b390f602ca3fec87b10510c363fe830c8eff1ff43bf47c78ffa1f1a3d3c7fd0f4d1fc643f87f0802b21fc00a47c390fe1f0a429c88310e11fd644187f4908b220c440483d910621123d8c8830f611ece44587b28a5f20f42974843907a226241cc869112d1dee43b877a905f21dc429482d90ee20b2405c87710151fb643e87ec8eef21f43bb481990fa219240bc87d1071197643a865c902b21cc32e45d590b61752409c8590ba91fd642b85d48a5f210c2974487905e121a1f4c81707d11fc640a83e88fdf20641f447ed90260fa2186c7f506190b663f882d88f531fbc16c47798fda0b62059c7a9016500563bc80148eff1dfc00a477b8ef600523bbc777002939d62098e749fdf00c41da4edd8d523b7277cc43b1df13b363548ecc8ecf1a9c3b349418d4a2502750c6a51d413aae3528eaa927f1a9449f4ea38d523a8a110c6a904411cce35387328e771a9c39d47358d4e1cd2361c6a50d851afe35286be8d7b1a9435e47398d4e1ce205dc2c501751b0635286c08b271aa42c945978d52165a2c7c6a90b1d396e3548e5a8b231aa42c84e79883a39e272cc6ab1cb1116e355845a88bb1aac22e44618d561182761c24d1d853ae62dc8eb8907721a441d4fed8042089c0814feb84823b027f4c241037d3e9e10581be8f2702043c9887f1f4d3f9e01b83f9088e15a41dc4fe5883a0fda713c48d1c4d3f8e358891c9e5f00bc7974fe18a6a008a7efc44f07d20efc40a887f10113f761f583f1097d21ae41e886a9fb7153c2af867a9fb30fe41ee83b49faf1c6c30b4fd5873a3f2a7e9c043074a1e1c3cf880900aa015c04b8099077e02fc1b281c71dad3f463c3879f00aa025c06b812703053f2e0238fca9f9f0e3c13f82b29f9b09140484fc1813e3f027e5c04905ed3f262e786169daf3cb402a83071dad)) (q (ReplayFast.packedGroup 6 0x1dc42bf8e271d8a0afc1a8457f8a9e15fc866522d8e0a1a3409084c0a457207c7735229903a109a912c4f922f122667358e6f082e22623cdc79b0101488e1d086450ee94876239891ca10f18f48e5504f8f36020a2a6c54d1c4d270643989c10f3e000c8434f7d819a008a4dbc2c3032e389a043c121010d26c62c483d293570fd41f8893b8d521a9c31c40cf8d360b42043d21d091e122404389ab019e0dbc1138223a09e0542067c9ab010e4874067870513621302067c48f0912488c0a882f5019e032c49d8223004526c6258839b0d360d424d5c087243a123c244839b0e1a0d5c1a984c1057e1a6c1b7815105ea033c0658f7d1c4d021e244848f243a3bcc00d89ab1f6e0e6c38683570316130434d8087244a0b424d5c243135600d401880a893570e6c0c540958076025249bc37306de3cf2422c6f3108a2232497c92f135624c42348936935711b423589b6925f26ac49784751361489e38684c0a44b00bc054522385de0dcc49d5221851a071c75b521f881a026a043c3ed1eaa021c1688356813b010c209809ca43b0e6c0c2521b9eaa32c290cc4f9242f1024215521583de079c5d7488787ea0fb431e85fc8f031e0444352138d521a9c3175211805241ea907c3f507da024c00d822e9dcf10342134e69809a0f3a4e6c03b2399271e17480511e2527167378e74938321cc7348ee692773cf47b882c31c4d11be49d846f138211ac23389c69383271423889cc88df11cc237846d138148367e58076a41725a44dc85a1137948262278c3ca40f1e4404052058b9e102c3f64f298e523ca2901c11323bd460e8c18428a40308e42fb51ff824e13928fec10d090603ca8fdce97094947e623e84090fe147de2068ff0a3eb010c1e044c7a3c63cda260c4c107da131a8f9c505084947c60848239010547867d88e6f23c201fa8f7c0cf018a01ca8f6c07300ea073c7414607805a181a8f5c71b09a93f360918fcca3d312540a184e4a3cf094c8f2c5dd045d478e013803b1e12025c796805506ca02f414481c710ed47860008096a3bf0fbc1f6832f23bb040c8edc021045d476601e83bea2570cbc0814607880644aa2ffc5ff07de181a36cc1d70b21074e0118f1303a60bda36bc6d70db20fda8ebc3d9009639da8eac3f907ed474e75c8eb1076d24fe3b987710d1224fa8afc02b0a8a457a8e8c5e31fd50e163a1835f0709473e20484231dbe13428e6c40d084e461404c51cb8bae180a8e4c6d50e6d451e09b8485228e025a8e3c489083e0fda7d3c037032215847d34fd9806e3f628e2c02b047602028e1c00100fd47062058426a37f15143e2517b874a45ea8dec869230a39d28dbc573236d398e3948e62a37700f48dcd1b31ff946de2d291b58efa203a8d9d16d10d146c612b8092a35f043c8b5917ca35b142c21151ab8dce12f23eac0330fa946a61f9862309c60ddc39a51a787ea18028d2c63304d239d28d1d185084912ee324803504be156c25d51a1a33e3bac8be519f804e4676087807ea3371e243f55199a2e2109225dc093077212ec3035197891e040a8cac7290a52188a826d04d0f09170e35285c2a17f181c30086d7217d464e2ad9066a31b3ec48c6881f0849464625e85d98bb61764223918f888a19ea8c6c03d0f221e544038789077e11ac02a518b87420ad28c4c50d0252461e2069181084946163d38826a3071fb440e5181903a39bc7f8517f8252025a8bec50d08491f1e3e38862a2f73ff42e783e8a2f320742115177805245d686e917390d245c63c78826a2df1c2425e4fd98ace3f628b6c80b104145ae775807ea2d33e1425551678bea459642f8868a2c71d942fa5161804e457e2fa8e6701014576013915b90d245667758080a2af120c3f847db9cde1f6a8aac5350a62008c1e883cf08363be28a9c5190985454620d8ebaa29f106c1e7514d9cde44f28a5c01d00ed452624a814ea28f1e9c40d5145888a11728a1c1071ea945061ee8e5ea117100c845511f8926447a89fc493092244923f7c8610fdd44f60218413012d0fa640583e8a2771e9c87450f181b643c2865c3db219544e6269844b079944de22c8f009ef710747bd513584de026a887c02d221d3a2e20c8e8a811b100408c808ca2671bbc28784aaa263130c25f86930dae19ea897c4ed0a3244b637083710e6944ae050825f011d44a62198448a24f126424b91258aa6158c33d5123a0ca43a4890c7a7106d447e2f383f6a23b185488dc86b0f4944660948ff0a1e300ec878511787fa3d5288ac2450125444e22789aea22300d41fe910f81420914047510d8a7a1f12885c0d108c1085e1028216a2131a442b5510789123a42882c4150fd9440e2338160a20310ec22f506589ee419287fc7871f623fda87ec457087906c60d88022a1f73ad41e9506b87f641aa7fec4111ff943e686083f68f57120c09480f30f5605827d0c03b1f4143de24181290f5e03ca87ac01f038143ce39485288b2b165413a50f1826213f487490ef82c23d4c3d150ed805e01cc03b8209015543ae02782f6a1d3105c0988096a1cf010c20981290212439604b8e7100fd438e2e785f49fd306447f450e18bae3a22835c56720d5437e010822aa1bb07b474350db81b63c9286cc5e31d1139de20e8e76a1af13d425150d58806094c049479d8f3a015a869c58707a1434611a8080a19f) (ReplayFast.packedGroup 6 0x3bee01a8efaa67f0f5c7f7533d891a449299dc40724c94ce6247811b0989400e99c8073200601d299cc049008e39b41088078a66b050c99a533784860cac13c8228a66b125408980fea6671774195822c9ffb13f4227840f09a53a3602184131ffa3a3273dc02f1cf54cc6017820f032215740df532f84de3a7a996c3210d814cae11c9329a2fa3bac96c4e8580620f6c7425327881a47ca992c41704d23c227e8c03b1fa112be25783f6a1bf102486f5323807643a2990c02903ca4a2298fc8b708da241a98ec68d0d794c6e4188765094a4c661f385f4a62f42ec3c25315801606a2989c5e30c863a62988c027261f08ec961530d874a11f420787eca6171e2441091f2a61300f472e5307807a1e444038e5ca4931294204883324914c162ee822aa607105c89c507987f641e28c0c03107ae0eca8bdc1ed25694416206918122f9437e2808424907f04c420b84f708fa20fa809c417012d1c7e2ee90de8da3010c8bd46378866116a1b1c47d22090ca61b186d10652404c38f46318c6e0fcc318418f809e063a72ec40f1cb94c061fd856aa5ff0324072462d8e721fa41b583528c5718ac31683f6a3a309ec8e852fd838e07ca97dc685059116f62de8ea6a5f3048497652f78d121af297ac3750e714bce3638720a5e31a2c49e52ef9cde003404b529788324a5a439d18510e52526214881f103a3ec47378ed681e7120c079894901054bb638684c2a1ff009c01d90ff00ad06d61888699036a0b42975c68f25d5010601f80410ef14bae18a86c2a177104c85d52e98c961c2c30152e78e2a180a972c11902954b8e3588912a5c31a3449e52df83ae0a1296ec72d028e13a27fecee11ff94b6e176845c907f20fc26947db81361f6c14952d9821e020a96bc02f059a08340dd52d589de13a2969c3351ee54b46148830105254b3e1278f04a59b048c7aa52cb8232024a868c02b21a14b26206803b03de4a1a963d0251cde20748e0512b891e44aa962c02725870204960cfb1103e470295fc7130cf54af609b84b08f3b1e748124f2b891e046c79552bb84d23daa95cd02504de4aca95bc1e52515482620b9208a56b00a494552b38fb60a42958c51d03094abe1bd834ea55b45c421652ab8df219ea954c0290fd54a2601e928910d14a9e1198ec0a52f4a5c04c52a5809601d2951c33504514a860218ffca53f3e14253529d807e04b404b504da09a015294dc03b004e109c40f881d10423ec473787891fee025c02a81072533049c06b81849083005c42052978f4a21ac30b5295803e3ad41e750dd80524372949c02f1fd14a4602583ce8b1f14c42c7483f907e1e9c04b528f84524a360108102a517103401d8427251345c402b5287884e45c47964f7790d245c47bb40f5890604a407a5285820a00841144e87807a3a1c82b8ffc8117047412d808a827f02d409f80fea507093c08e808a9d2f092476040f3821a03ca2b2ce97010515562b285550cf5485e2799216a5030e6c1cb8654a34f0fb48d3527f80620eda2bdc1c90a5615ea93ec131096149ee0978ff0a4f3102c2145277865e08b2441c413110549d628980db248149ce1268f96a4e3175c1ff91c71f520fda937c88f0e4149b62ae840304ca419a85dc0431cde201c85d80988123100c1338090a2773acc021913b102149ae241810b01e547fe1ed8feea27311f440b8e6f09ee43a409880392271220e4038e6f0086220c04b844b23fd49a60c89267865e08ba932c03d0781498e11c8080a4c3154c2b18e270979497e1f0823b0be94976068845ca4b703247805063894e418c41b52598d261122922c51301b64914216516f891214648b751fba3f6020a7d5c3d51f55495e1ea90a0a4ab102c6774937804202d449b814ea4a7009c92050d3809e434a875c04d21d549461fe83b2a49f3bac434524d80d605c4071442b8a2210aa925c03507714566212823322b149264118424a48f178c7f25245a2e20162821c41d2085490e1e6841b0a4d490601d840d2332015291fc01721e9031e01d80c6a47b0fe41dc523b878245b421352398a261092038d0f500e148ce1fc923180620ee2916c4131105488e2068424a41304dc7f8470f87f20ec2382c70f0e0a33da8a7c4b50d261c5a1bbc3770e713c162008123012526ae22f914f08b90c2e34e830b017a1de23c9c06f0b7e0f7235cd00b096700dc1dc44b18076413402b43af85820afc918439fa41230da18cc7050d7105460908352818f009c3c9408782a248b404383f5244e12c4223839f075e031c17183191c4e1dd43b7861f2199031e91380c7245a12c491184b32466021c07380c5015248e21cfd227088e12c4919922d010e26ac782839f01ce0bd44db80c2935705449138447245a12c424480871d7648cc245848f07ea0fc44d589b71c4e030c1cd80e701761dd43b782df0046187c86683ab07960142063d22709660fb401a824f0125030e06380c3004548ce913848f0916021c06f80bb006203840a8922d0962111c919839b0edd48ce353872b136e3f2c0114151810e123c24483ed058a0ba416182e502a248cc018802300ba018c1d984b324730e6c0c35237881a026277ac03b1dea026291ac03b13f148ce04382db05d2039a913c121244d48c6090839b0e1a0d42917c1e712e548b6916808706421a9424583f50d861904090839b0e1a))) (q (q (ReplayFast.packedGroup 6 0x9742ff8711217d519640a87b4a31b101c8c65463882e4132a30c1091a6933fe6bc810d19fd517e1ec83cca8bb01fca2dcfb1103e48e2999c27926655166076913ca8af1c541ff860497132e245cd54558c9241caa29c26903ba0ab2a28cbab021a2e2a8f5c419090a04dc8f5544f826244f29dcc56d2771513685486c10d160702a25c6a90d4a17229accfb126b151261349440856b0e6415a5447857e0b0c0dd438d84f20e341554e998bc63a62895c11b22554a36197927704520fd4946544584f63cf2a06c7291ea105760408fb1103e1e44737840d281a3fc40ae92229ea309ec7a85443900e1e42a20c64d287d3b4e769807ea87f0e64156543d881a207c40e88211f6239bc3c48ff71fe20554792543b87320ac25d1c513174550e613489cca86f1c647d287470e92244a159c3a10c9a0acaa1ac80723b150ce16082c3046150c6373834ea85f20948e04f15872e3c52a16c583208639a43178ed908ba19cc39b542b8dde4ebaa14c27b04860ab2a13c2431f6d4e9e9d38798a84b012c1e8542384d2134aa10c5510b024332949c20925250276134809c9413282450382f6a83f173c2f9504d80764132a0ec6a70c61506e23e84a2a3bf477c8e054198ada4d3aa0bc40d1dce461404d541587ce128aa09c02f1e314d2e1218643269550462038422a81f107c989540d9e6e3ecc792540b8a22244273dc04b1cf5502635286a70ee5501e7898e6ca80b050c089832f1ee521de20c803b0f221e547378789012e026443b8054818b03140c553f984f64fe2062c0c5030d500e37387749cef1b9c38c87708e57193420e85831cee39a43958202a803201c7594e778c9a39da9ffc7a110163aca952c3d925494ff6206879aa05339b481453fb821a43fa9fcc24305614fde4e68269055a4fd60ee928a9cef10742c18e770b9239a402786bb05ee1cae13f872b0c614fce0c6823090ef02f41b2827110ed4fc620e858326254fbe0878fa38dde3e8a9f6c69f0d42184a7cec2311ee23e729f5c20f1e31440e084916a9b5b36b48eb8d9c88c7118c88153e9821205829f3c2691d3d4f9608a9394a7c70e6c0898184a7c3123c0824e9b9d36498a9a7c40b269d4f7e11a8da2a7bb21a477590d0a7b7179c11553d9881239329ebc2c105863cf2739c02f1ce54e0620a9380a7ab146c244885aa7a71b9c1a853d1a4d20cbc08983f502014f3e28293a922f3102c8bc53cda43245b472e53cb90be108a9e4c6ab0d4e139a9e3c2171cda01e29e2c821243108961ab822506a14f0e27c8910a783217c2fd53bf8b9e10443f653bd8b9e10443f853bb86d61ce29dcc2690c614ede8cc87eaa76b16341e953b3832614ea7c5c1dd1f154ec62798b9ca2a712248a953af8b9e17da78bc03304963c5a9d6c5cd1ecd398e3208e62a33721a48cd8820a7571c6431c53a9890648129d3c8610bf54e9605a8022a7470b7407253a1857e0b0c0e0539f8a1a37729cec00324d5071636581c4a73708340ff82f6a733140478752d58a4626d2965c48302161292907c401259516160ca858489a7064426951dfa40a20727b0c5cf103e219c93c86170e324b52269c32f049208a2095c12b090a134a049c24f065e045c8ef920f1ec2024a9cbc119272b123c0804ecb865e0d4a763d13107ed06e67638ecb190d06c60dc81b0a14b00648525393857e0b0c0e1539189060434253538f872e0d5a9c6c3ed07ea180a9c5c40b08552f8e241847d17250e76279850b17c5084e1ce821305692e965d2850b173542b62ee90aca713102c2038d669b0b13cc2858d84a70f1aa41e9538584ba4b9a832c10f20c94e0e1ff85fd07ea12f2493c3eb124d4e0624287eca6ff0b14160810299f7352c0868cfa9c73140428b8e389f7310247dc537d8e32135284ac49921290d0e0e183430c094dee7d89372a69b17749a65379804203f29bbc5dd0c094dd61f683f50c094dce40f9216a6e33bb403f536f87d60fcc302536d8d56034417b536b8e1647222e1c6a90b85087615782b1062e08729b4c3ff0e2a04847784fd7882a3f5a910d30d10393b7e1f08edea007029480146d188221b428aac301244119ae3359154a28f105c8a350f7821643da3d5c10b0f5518b676a862c9daf103476b40f3821a03ca89dc413227549f620b927c926f24dc0a55367880e45f28afc23b22bd4d9620591aca047107c81140f5821603d296ec51d25b93ace2098eb2938f0b9c4e340878a3e021a25dc403097502ce15e80b28a5f0ea42975331849a4cc2999c2512665022e051808aa3eb104c8fa457b8b3a15ea934c24924d126c620e89b08aff17942bf52278a3e489a7e6c4011f993e9e1208fa6a013050c80448598b3a2162966c401259949ce2ee9272a4a300d4928524b87fa492a866c5e52199033e18980ce9e5f032477145df8bbe3cba77cc6ab1df1249e1f98602859f19ec16781c291e72494479874d124d4b9e1ff92e6a6c702941cb82b4a6c3106c883535f891e0454261535d8dce13129adc37f05254d6640f8f4ea6731c5499c4ebf84ee3afa9abc3ff0e2a4d562ee8602a6a7083c03c535188fa134a9a7c5cf0c294d3619791db01f93b7e23e84f30c1e485c76f84d4a69709ec158534984f649da76cced90c5d4d1e29885af1cb54d16244851b097d060e28d8182a6871584275534184d23b023eac3fd0fa9) (ReplayFast.packedGroup 6 0x8e496c87990f2e2184419903307ce4fbaa7cd33f20764602a7bc10d1fed53d620591f2a9e7045c7aa516f87fe45ba29cc1d50a72164a807c129227917e604187990f2e2184419900f0bf1417e20b844f20be48b2478c73f11e153c6a1b8916a9df449499f54ed8dde3c42a75c3f9238d53a674594e7a30a10b2a72cc9d19c6043c5fc50f5805e43d403b54df89ba135c1fb54cf87fe1c2484354cb821a01faa46c40723414f9e21d80cd017546c601991b0a02700ec80951b3a3664cea73dc3d71cf548d69f382c30582523491a91cd04d2090c11452358072527491a548da91a09a4a64c2c305820904114548d806e3b9c40e94459cde103416182c5299602629f3cae527c308ec5a953d7805608ec8af83e10f3548e62068f08a3e3107c7b651e7822a53228f2c5d707fe471a566c2c1057e096c56651e1903a47ca5a9c02b27f92c161fd8b0495430b9c17282db05d22a82582c55b07aa0ed2572c2e705ca0b6c1748b0515412b361cb834c957b09a49eb4a2183ca4f9a0e9c28705ce0b6c16182bf046608dc5178037038606ec2b0821e80a32af402882c30582288413481d304de3cf452f41d3944209a4582805105860b041378b5304723cf45729359010247c400081d315992d4e16182c11e7a2d4a510c051050e29cc1198a271441453640f881d1f6239bc76b4a27a39a00049fe4a21957a289c2068a21013639bc40e9238944304a4510406580ca01840114f5987f6156c2fe4ac784662b1a582c251158f0b0c16091e4811f023c1f78f98957b01441438ab3849e29ce17382e505860b04114822f0bc60a12536c26f2399292616182c123cd28360568f9a80a32a04539914d00a127d601a8f1293e31e24749429d804e1e6a028c40d053a014443fc12902123d3c337c81f23c22072028c29d13e2010c028866f02ba074c4fa466f80a20a749ac8ab30106041c7ac41d3881a3d6408380830f223ec4737881f012e43a40938a4922fa2af2028c9f100860eec14e840d05860b041198f5f00a22b1c5068f59291a041c5828229005609a443f807e80a308cc11d8051291a29e2028c2e705ca0b6c161866f05d20b04162805113f208a401b81d293e30a7453689f113ea3d7e013927493e329b414e8f591ebe1e4473793e113e20576013815ca7c308cc4f8840d05860b04784826904513d7e0838ff713e12ace56391c529b22aca536d4cd1509292616082c527c10a7650d91111492103414e8a6d007627c2536ce6f05860b0416280970132049c1348f5f02090a7614e8a6c9493537c50d829d299e29b214ec40d053a51145249149a292538e40e8efca9c300b481a54458252103416182c5288a00b40118039012e39bca6fc81d1dfa2a4aa22ca93231227c27e6ce6f103a3d3a528ce6f103a45f214eca5105860b0415f8fcd0246096c1a6829d04514dfe16182c12889294617282e901d60524094840d05860b041218fb7045208bc52f826907e617341fa809b0f4a39bc435881d0c2e10a486f871909de13a4528514da9b62a028a4ce6f1cd6225a510c12705820b145108131020a12545284f5985ca0ba416082c501fa45249bf4b43a29a1e4255ec2c1058a2af47ac8b42a9bb11ac21254db85860b0412391e4a9b30904a4654d784d23cf2a46c209291952ae1fd83d529554ede20393b6a9ab0ffc85154d3853a0d3aa68c52311ed40d616182c52069533e08c94c8a99b012ca4e54cb8072008aa64c48f26fd399e11d91c51cce438aa63c1ed00b153160069204a9870f54a5a45378a6e1642a5ac56129695306121928ea97f00ac8ad5165a2ca4ebaa5ed08f16d5121e3df84868ab300ac8d7454d8ab215328b3c2210b1e3ad40df48398b9e459a2e1c5c321811d663ac883910454dce8fc9372a977438ca17c861285d52e63509264a96f0f74a5ac03707f20ed28d5c3f91fce00dc91e853d0aae17cc71391aaa9671b9c25553b7804e4eda0d0c1a10eed217e9b2885f28554cf6245933ca78b4f1498454b1a31a0202806c3b1076e0fbc80654af8bba42daa56c64b0a5152a601594a8a957156c1d853b78a264edaa54c23b22b53a1e0148e869f47120c0858fa29d0f07b474343e9874a11f41f49308a94f1bbca0f54a587321dd2a51c24324ed4a3e247811b251d52868609456a93f1ac42d147c78f8e17d2a4ec0311e25440e88190dea937208c90b54998d622752a4bc5170851516ea2d8080a92b4f1486150bd87e60fac85e53c590164f12a49c44f139552460648460a91f217c871482f905e2082550caa315420bdaa46c02f288d522e28684f318395186205840918dd501e087946099f7043c67d406780ce501aa44c109191950ee12e864b2875521e15782ab0732193a95fc701257d38e62868e388a1f143c70d5485992a04246415483821e3352a40c24304552e46779818097132e240878109172151fe4de89bb0b3e25a2a3ece6f245151ee9508cf4a14b07f485252a3821e3392103d149020507f610381fd05ed49ae13c92a2912f04a444b926aa8f303b400a54778bc6471aa3ac2f128e70b7c07254718172040aa35c26903ba51aa947c32f251d51be0938f2a8f7339bc40e842a8e27123c090832f02a2040c3808713004202e43dc822e813b049c04e546d821a2262a35c2ad02fe0abaa34c39d17a613fc5ed5467842a192412e9362a17f)) (q (ReplayFast.packedGroup 6 0x49c28d8121030d422616182c129ae026250bca1714ce27b401d90891cde56be40e8f3aa1130b0c1609088ab5b27f4a22c40d05394226a6b9236942f0b0c1608f3d04d2422450b840d229a10aa844cf370f2239bc91c4a7994f200bc10782c3057e2ace12481ba94f3190c55986430c7600c48eb8aa105860b0479e8269211229e48de8a3c94f329e4a22879094f3471453c5089961e290c590908915e91786402801707aa410c1f785e107660ed42198fdaa9bb0d9405e87829e4b00ec20687871012207c79294dd077d1eae2b187aa922b244c48a873f122d565602480749237246c48e4d579aae56546aa5301a6020ecaad5c36b0e6d56a61348f64ab4f06e4a038bf4ab4b1b7c7474c45988a1bbc620466d8cda1122a03cbeb02162fa267fd40719fd5506206954093d727ac63282371859568e094866eab3f123c24580ba99fb00b4782486f90de567c606810f19f9567eacf886eab4300bc4208074a907520c64b559f8216043460f559d96be30fc0f68c26ab3735d463081091a6156661fd83b886770cec11441f78612071c0fb5597804208c2acac4f709e6354a42bc85713713c3e27c8f0e811f00cc047559387d60fb427453b5809e10749da559187d60f3a4f2c2411ec9253ea1283cd083a3ad23b5c6a50d4e1daa48dc59f1235215e42b89ba8b3725442cd894e840f081c07e497592ea27944f1558f92d216744dd558d8c6641daab1c86922da48b2a86d50d2ac550f6013943c9f43009c7d0505f826213dc23e905eab17178ca8b558980563bbaac3c0012abd12a624184a92721561628386ef2721137e26f862eab071004a3b55818dce4eba8c3c137230d20fe20b883ea8c704c4a31557f808646e2344c6bd1d421a242fe504580364112abec40d0252538e04b8e6f29c555ee0989134aaf314e411555778fd218c27cac27b1f29023e125808e8dbb1b7439953d5820e43528b4c1910496397c9ed900a8d7300dc0c88feb04824f6c1f785e50387402c35c867b0d36070a885c50d22d245f20d5c5dd0459069e0d58005034d43e686d8d9527aa2eaa86dd0db1bbe07945ea50db83ce07b45dc46718cc219c226dc4db22150fa620783e893c304c40948d3892eb27844b9859b12e927862d0859f13c10f2677c80230792034c23047aba27e43e23c5c10b0f5604a400181610f16436a8d3d13f234d45262069148a53f143494f8efca82344f48c29410aaeb106c7b45573805655c611d8eeeaadf07b487f5059804e41648fa556d903e4c9aab5c5d7083e42daab4c5e329d5559e1fd9180a30f13e48c35179a40a45e2ab2c52911ed3abea47927893533de4a7546f791060fd485d46f580420412366c499092e3f6a32cc6f50cb21bda1c5c5ad20e90e26350830103920e221c3c3610d990b4e1c582d3070d269e1f883f30dc926864d38eaf134226a2ab1c04b07ae00c482980751d764d1ca12551980625462ab0c03504a64354752811f0159557e874918521bd53be1fd94eeaa5700c41eb804b00ed53f60f293d583de32ba4d3c719134d1d163a38744a18b0ffc862438d84860e322c2c2810b094e660a99398a69b09449a64d858a1a3612445c41911152b3608e8acca693100ca7e51c3828e4f52880c5e326910346068952a819b03348804ad380a22b4a7e9c4131fa5405e20f9016839b43ac0e64875a81221d2898c3f52261467e4cb92f513b144e63cf8fb121a13e867d0919e907f44e441f8791238555767d8881f23e5556e99f95598d2e1122aabc0a51d0929462038a511cad427e0218729083e18d431782690ada427aa4dc40d293550d62659434aaab105c73787ed001a43a29dfc3a5277d00460868419025200443c8919d0002000c87b4f29883e3ca2aa9d2d92aa33bac993554f87ae012c10785611e4640c699f927f07d640c2aa6c2350f35552e95d91bcaa930f6c7a05511903e544440e5547806a2c12aa2c7b5027948460f29210aa8707949225541884e45c4792472b87aa1caa7b3c2691ecd54fe40f849d24f154f60149274aa77201400b8b04aa7307bc92247ef8b9e1fbc87155378cea15aaa9ac23703513ba68718ee91cad54ce3178ed91f5154c608384aaa403173c900552f84de3c72a96c6750cc61122a76c23b0b9e53b289ac419226939a6734906eaa57136c837534984864d229efc23927bd3e5e1248f96a89b51342e55529937a11b449a55278d6226f2a92c10d1905548e227871909a13fee9508ffb082315cc2e784110c29548609b905eaa3f006400e8074aa3b007c00d8074a113422486849eb846a08e46db49a79d5e269c4d0c7471341269e39f89a693431d344f547458e7e1d144d052b385d219e422e4629a566026229bc62903ae14da41bd065021e448c41b80011eae4672a8dc24f1df5546699f83d7009619aca7c549b89f210948b68eb2a18b1c24862524989e611f492451999066526a85cd24b0bfa10fc85c4f9f8a2646647cf550380623fbc1d986972a05545e20f86390c661ca432b45db8bb60fcc025918129de545621983ccaa27099c78255118f5a39bc44b550f9cde3a2aa86c41b2a17012c1e7934700e954263c894ca90ef1e447378876aa0f177485b913f215954162ee95038bca15aa43bd02510ed540601394ff9f62532aa06c41f2819401628e90049f073e0ca7554fd84ce53ee3859086a7df) (q (ReplayFast.packedGroup 6 0x11143874e9d838e0a340f94b3f82264d3230cc71b1fae18641f3856d09a2112ca124b3d868a4dda599c48925f12cc620694e2962b00a48cd4b0f87fa5462586c643042a02947e7807295eb08cc9a04ad38b9e457a431c23921c621744318e6f1eae3a2c0009262959b135413487190c692af602583d900ed2ae612390bd1d212a4e018950c94f308dc0f292b894cf17648424a5f8bc23fd252ac81d242d28d689e918510d1286e2ee840307ed27e60e789f9043d0b3e01b900b059d285e0f7928a941309bc8de4a07a7ce0f323c6c2390f1a327a500c5e706623e5a4fec49518f91e363c68233068717741fd92730322159c01b834293f30b74142458d930a3ebc4b4404f809e16341e748199f0e108a3f0c25326091e7621a84488e9300ec3ce404184de21744318861008220643f0882511160a4c3a4927893eb107c74c49ed8a0a3bba4d5c0c301c925861ed94b491a74a2c8e684272a82077c0f4881d1cde025c1b280bd1f8922068e291e2906b175c31f9384904708ec79b481b80763a4a401c483021a14141d28425103e3ec441887f1010617bc9c8478d846a32423c3c0b521491d6e2eb85230a5212e620f863d1ed912be02c846d0b4d128625c84ae870b1d6c8e4436b86d63ea20afc15f0942200c1c246c186e6414233cc68d26590c56347831505a1034e0698f7c8cef10cc4d5434f886e03e405d42e7842a4a92048c1230121081622783e707c213e4102883b09a2182c90c916d07790816411921880e701cc0248047278d01ce0398075040a39b2161c1ed24f90b062e7841910350afe10581bc854b023c540429fa1263a4a047c08f246a2a2a047ca8b00a240b450d408b8116023c1198a72811f536c047878d1515023e0478aa101160a7c1529235145d0a960458aa10476286a14fcaf50476290a047c08b04660b0c160808e812b50bc9d7408f806e0d3a045c08b012a023c1528a42811f022c1738095011e536457a408f8f0e0254a6d8aa10b9e0b0c16082bf0056090c114829f011d0b9e0458787012a0b9c5008a430832090c16182c1045209a4333c8811e6d0d3ea23829b04510b9e04a82a5848a025416182c11d4a0a84114408b81161e1c5728051012a48d4152853d29750a961738a2f006e285c152939285cf3ab433c408b812a48d40288095205a1e1c045809513da45ec52a864d14ce3cfc572805105820afc3b293af0dce0e5c121834e81172b943c38095106a234ca669235147a022c52a82db8a8a4a8477290e28117025457294cd01160b9c33b85970f0e199c16d864d042a0f6c3608a670b8e4e2c29e948e91a748d4a6c8a2e906b014456680948f1b2b34028478781162cf40288095246a2b3452f46c789ee4d422fbd1630f3d127e14987431115101613784190c51010620585cf10ba20649f688630fc239bc137888b1d16026c14992d106be531426780410d9e49ba174c40b0b9e4fb4737826f11163a2c04d829325a21b1c1af94c5099e010493742e5909220f42a442618086543a04aca8b0116014457285e90ca60ebc5728051154e2a4c2e7826105ca286c04a86e7275e3c4442e886310c2001c7ab8825240a020c24f927885cb014416082bf0736093c1a6426195260144130811d1435098608380831f62207ca7a409585820afc1cd8350811f50c4788408b85d22924550937f01160ba404a82e705b60b0c160821f011e2c545038b370076103413084051571098615f8f5a811f0b6c173808b012a087c17486770cce17dc540826105ca023c202856b11a50986174808b012a17dc54082db05ce087c0f788c9106a098433b86670ad627e457a408f8582023a2fbc2c305821e1c4fe85f7161d1e1e16d82e7043e0afc7ad82db05ce087c33b866705820afc202856b13ea00e4504883515ea151474989610f0e1e3404487650fbe17ec14b86e706f60d42504ca01157a47324fcc54511a5022e4fc82e901160b04161841329ae2822045d4e1005a2c34590808b00a1282673a8e6f103a109c9bf8b0e93f30ba404a94e1005a0b047ae8abd0bc63e644fc80391e2527e68e68b37157a2bd40f3862885d302544fc8a3505d20a1c1628a09166e2af45398a79164221ec78e8af494f3010c209862903ce092457a4a09812a27e451a8a0905d30b145218a55081a2af48de8a3d084e20943ef829110f60ba251ac2c3058228d452185f713d928d64fc809514122cdc55e8e9d1401282655e8a2693f327e49bf8b0f2b5a28d24fcd37f05860b0458794cd161a535c8de42e983ce28ba172c53d05ce0b9416d82e9141215144fc8a17806e4e8233cc6670cf211249254405a9fa0b9c17282db05d228240f389f8812b190c31d8a790c82285c20280949573535c314440585860b044fa8039080920d616182c10bef00ec202d4d72399025653c8a010c82190c587863b142e0b0c15f8abd0076025431481dd03ca2bd40198f4a812b190c5878abd14f228043208b3f0c76285c55083df08262c842fb883515721e94598840501292ae6377850709460ff401a83d5205510160938417166610141608401272e122430e8ab91e9204a428d8ad28bef0f8416082bf10c21f7c2fb903305261b9c598837b02460d4250bcaa10152285c5878a43167e280479b803b0f321e4443087df1cde42241f0841720662ccc5988abd26b60a4c04a8ad306f6) (ReplayFast.packedGroup 6 0x39d489e860d04e647e43f891418ef2120caa2430ba8623254a5a8c91061645048e8803d237232828a0c86910421e2440e8e6f23661a842038c1f15b6009c8f1915a86173244a1891d1192a50c4a5a8287007a32748dc8ae3228214f44e68a3506ca46cc2ba803d237221a44108789104a1df435091e904ea07c43e98059061616a28a0d4b500a64502a5ad4311f4e32429dcc03d1cde201c91b93b9267552cea4d8d4c83e746cc0e592892a820c1c0f9548fa11e50c2a2fc72924dd511e8c691c4a863324c64a9321192a50c45f58053141a3242a18c0270f1a52c2a17cd7b1d0e35daa16c253282b492c21f84031df6181408394b2a82332848dc8c9ca7cb45c490b48d38076103401488d2a7970ff42bf8f4d091a122c7138fdb088e492a9e3c25309c13d9e2e68f66857b06fc0de81930d3619ea15dc2bb057a1dda188c69b06220b420e8c1d10b5e3b3281ed03d1fdd4ef609b8417021a43929d2c6971f254e861278ea4a72710fc93f49238e861d1c491537f896e12d41ab53798086104c87b800321cd45ae8c2957a9e8745ac7a141d9a25a47943f441d583aa0764011523b880e48ea9bbd20b1d9a51fa7efc3a508fa3f7a9a8d55121a14c3e2448168a0ff042483f900e83b701240ed52e988264a7489e8e75025e3f12843d0870ee94b966e793d71b214b4e51991e9946a558c8de80c123d148a6197811323df4de411851e986ca3f128f3d4fd1bca47760f781ed1b2d46a61cd877485d30b8c7644095812a209440e87df10d60ba2020c5cf008217d28cdc407110648a23f2c09318f91bce3f286f2a32704a4a085131a3ea3122863c11721a942e69728522a1571a94353876ca13f0b84178821e9c8f44ec723509387ea46a2830c5dd23b93f4e09090929d3b0c0474e4b3384ba4ba228cc51916653ed635395a4929f012c4a741d383a60a922a8c55121553eae2b08faa868709341a144e187f6464a21cc43909c1013e20e804e9e67100c85c4877804e21da033c413213d018e03180669deb1074a1645db87de176a389d1e70e253b861f7913099f7512c7da41d38472074a4efc02b261d221624d8cfa8f570e949de42d58f6e1f5a0fdc02b00b507d60fd82d503e91cd612886048b1718fc8564533804e3cdc7d88fd289cb04c487244e39dc2403a26ec0271de9135e85d881c88bf09a474b41f3a9ba1f240f9443ba0c246f21bac47108e625c2162c3fb0f55073e025804708bd0736025945e82d300c41f684911fde55641d9407580ea146c0b9816b039e135c1f783ed07d6008496993e702d213b203ac0df006201d41f5841b083e0ecc26b80cd086e02ec0a193e509ce1b841b88b330e6901d616280df006201d47f783b309ae111c21b848923aa02ec7988533022a277a03ac02107de01d40a3959302d30dc41ba407587f63ccc1f682c5003a03840188e6d2006137403a817102d205e427280cd27ce10ec1e7804f0b0e3dcc2c586510dc23b1439a81cd076e4b843498774839b2214348877480eb0fec79982c5003a037c070803100ea01cc0e6939b019a47a405d86650cea10dc2b583b689bb3ccc1f682c501c2564c271816923de03320e7c2c5003a037c07080310a3605ec03a8e61039e135c1f583ed09da4a4406644d780623fbc1d98697218d073e06f82c501c200c400e817b00ea398428e86a709ba136426b8e6d200601cc9cd81cf26ee4d4439a83b7233619c29bbd56b2a2e4d6e1f79502a6a31394276851b0a3a03a439a437586ea08c29a0c48f29a94cf62448447088a3e3a996c127167d1bd62ee832f04a21bd411751dd865e09448ee52fd8226050c7b9526fa4de3b3431752fb8a0a26d297cc0a911f94b5e7c383fb076926e6ac789b8a077012c0ec85929d37565c08144058472101413780011d3522163458fdb0d8515f61ea904287471d94418850b0dde505481942d78a56212c40a82d70af90a9e18b82a707451e060c8824925ad136e1fc8445097e10f48c084da8cb3011c9d242cb8cb21e04165431da4a254b481d40c385be41d2032c31d0186019407347e5910a1f9497d41f9839207e2976c28925f94a9624484c2a53343ac1e94e7f9cfe4bea93ec0211e7949ce35081cb29b949be31781d70c6949761fd85670c013e3e88f8f8ea3df012c03a91ef0399466e1fd83b2a2db14e40115163881a5444214511d8bae18ec3174981a04a09bc20c911c92fb25f44c050d78a164f2c823487390e6485a85ec50500b542964ea89d70e9a2672849c51f25d93bce0c28ef30d853bb677690d0a1130fe48c08445088e4cfc02583d700620fc424689dd206a19ac33d50878c3e1dba834c2390f354146750931d247940ae77692629faf0fe401883db23fe0ecc2a7855f088a389c95f84c2871b0e348014fcf9cde173c3f6800d1d153ebe1348fa984923d1a763c5dd04a24b9a4efce271d8d277635586a90795268e99e93748b031b9c900453b8a3e06121d8c3f9091612347ed83b1088e0fc41fa8e270b0214ec00f83ce93274a6404b499193ba277c3a689a2931f18fc8e5497f9c4e11147bc91d492fb263c4bf873f12f9263e3a38743131d26064c989810e9a26427cbc70b04a2421a7c3d13f2ad53df6119879a9edb11f437790d69ebb079401487489e97045c7a4c25b1df53cfe17582dd043d3b96119906889c3138492e4ead87aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1ca42948882878302c422f83c11f4e305c1ed857710fa14f46508e67192115de2bb88391ce6324241cd4a91a9515de2038d7b1aa21414ab944318a164dc21e0c0b107b6432c018845f080e0e940d480511456308c6108043293647048e6881f103a09a413987650f5639bc403913d077e0f0422884310aee20e460d83f910fa0ecc29e855f0a9e1114871867b1efe08cc7adc331045920e67d38c15219630845128a290a0a4f3c24088391d5e04f42a39464907308cc8658c210b9e0854a208c2526ca1bbc40f881d0eca4ea42f98c7d0a7a49dc1f791fe8163117c05881a916b620e45d08fa7173208ec8f04839a11e117e64988391eb6117c8cc523f883e3d320dcc4d30371171e35486a50b8d117e3c685e308be289a915c2690ada562a80bc12704d2405a8f0cb531731466641c878d22b600ac6484ff99aee4f5c6a54f5b9072324c650878d080e09bc8a684269dd715849f54e738b9e00ac11d91c51e221e447d8953f277d35a621f9598982f432c64f4839835202c45ad8d69182e02ac41c4d7d80620f6c2b0820f1afa4d4ca8e923f1acf0c4c4d548398bc6359c1fc91c71071359e2f180430bd239cc8de923b04d215b46b34e7398360f6c2828d8991fa1904ab24c178352305c5048c229afb0f6c7394d69835230846b485d7035202c45ad90cb183e0fec0188f9704a2309482e80ab00861af428886b1279a244c60e94eb0a5135a60d48c17184602c45ad90cb1d1a307a6b3d517107135966c28d7c99473baca654ae786823d6a56ec6451d31048e0918854835306a49d04ad18c8a503240cc4470abe492a185c8690a8a4f020d4c1a901420c2a0d4c1a9015a1f9601692ce8f8f1214a9043e580da3c5a0d4cc93015a20643f28ad11929004e00983e50f8e06a2568c0430bc6024c63e8ad1146a46f491d813704d215b4a8b8c9a95a332640498c7d0906093c77d81071b111f9640c938915ba1f946b38d6523c22b447e747e58fca2b742418ca11cae1e7c3d58c9e95a3120c3f24819805a014413390d5020e045c63e91990bae4d2464c881915a235a4206850b0852207c40e883111322b9ca0a4a759ff2175240cc4070906014453a8ca30a1621a440c881d087e22649258f871935466664a90cb22eb010ca085165846e010286ed185242d3e267378d61903a4c9a56ed38915ba35826c4c3db24a210fc2828f8880cf19040334d6391322072573cf871ac52b8e2eb863d00cd1ebe3d7901495bb35eca3e8e5695b700d4967464788fa13cc253454188fa13cc8cc84a6861702c45b940bf8c8e4212058cc95061645dc05f80b115b62b74a18828711a502c664a830b016245dc05f8adb15ba277c8e08c1f228200d49678d76817f02c418580292862325405f8541288e18241438a29144a234a41cd49b18391dde20386cb838a47ca2a0c0bf01620c2c64a854113be2faa2a0c029288e308a266c0350efd0cf612d90451e0902fea1880bf0c860c2c014825b1df63e5419e93f6838b00a401e83a5103a0aec40e94b5100e1a8499d419d8d52507205fc0b1061600a464a803d080e0e940e2849b0a8232848e0916510724a248d9881f103a20840ce81df03d21a8473788070f12476402a80bf239a44f43d582bb0eee09cc21880ef099a121e36584868eff096c7824541846612ee01a8f04838b02c418580292862325401e8407074a12ec3bf91c122ca20e494491b3103e207441086830a82077c0f486a1100e1e248ec8055017e47343d582bb04e610c40e2477fa2ee101c6bd8ae315ce533225dc029007a101c1d284bb0b9e470494491b3103e207441081df03d206940cd86a10eca39bc40387890be6476402a80bf239a44f43d58015057609cc21880ef099a1b2c8a0848689770a1c5718ae711a502c61858c95097645d40588c21285e361a058d1751b1212ec1859431192a1dfc9158fb11e6e02c47fb477f880e307c86e8e870f0a308c40385d70c7e476485d841f089e3072058c029007a0e944349289103a209c0cd8e6f0efe44f405880ed225631f26c4c4bb22ea327c1859431192a36242eb863f22f618242038add15b635dca5a8425242e142c6bf80671b1550be0f68f769b130c2ca188c95285e0fec6c48e8715ba2b6c8a0938b0bba2ccc6c54d89a85e00a42038d89184607b443884b1020e0434093934d18f945d6a478c9e95bf522c60d44bb897618ac1854ad987ba4942315d17b193912ee31594310976327a315cadf061600a4a188c950c5645d46c3462b87fa00a4203825f29ae263c2eb863f15b218ac8f94ad98c7e175c836898f0052101c0288d7715b243740f68f870c561e142588d75286a1092a6bc407285e535c7438add15b647cc8a0c029080e0e9440f881d1cde201c73a913d2676476494482710c1a09cc06081e90fe20d8c8a054d7a2f63622a66d1f3296b00a401e8407074a207c40e88211cde201c3c48e75227a4cec8ec805703960d9406081e90ef21efc3da884f064e14b43f891f9090604f2315c03d103a208485d93b90f120fc420f862b0daa015c0ee94b495bf3254a18830b00524a240ef81e915be190ca66840710d2207440391d9089639bc9e28d81083e44f49dc90bb024e4652a66c25f09c152d6156875f2b552b7e2038869103a201c8ec803d10421e2402a80bf1cde207c8d986a1074a423c56f8d791b1a) (ReplayFast.packedGroup 6 0x1f6e8c2900e8bff4ab48174301816217fc180804314ce55f43ed88e322023034321913b264e302c40e841f1cde201c85d8e7523ea0fd4134856d110643cc31848e391c62c5402180ab1306148c4808ab5227631aa55ac50d07b623da4c1c04311c61434abe8b151306041624a8104930730345ac8c0307b62ad2480d55f16cd04162868407085220741978e6f0209238e021957d195e300489d9327185e207420f84951cde201c4418e7523ea14a4134856d1cc51f6e05887db0086299cabe850d0bfe0c045f68b1511c62ff493c881f103a1d943d58e6f08f644f473a812704d22b2c6068b59042a0f6c12194410a52304c4b38983034b1bbc0d2941e91c72c54021957d0156238c5288bee91c714345b68c7518220f6cab288f711fa1cf43b1832f12020ca44714c1784d2528a5a5ce7515fb049c1348acb84860cbc94245778aee13b2082d13d1cea049c134927d02092ad614380ab1b11299e2ff830117e91f6e2ff8bfb06030c043ed8a67012602c48a483fd156a443c68b4ab580861434203828714a210a46a0955f103a178c69c8e6f049e39d413495792a2d299e05883010fb6299c55a809307b649441fe91ff0a7a45248888c81087e14342038429046e207c98d81072a352ad68a48caf01260ff48ff855f0a9e0f6c928804300a22ad48888d0114a23434aaf8e5d1a11299e3ed83010162299c1fe910f1981299e8a483fd14a2299c7298d3f21b2391a533c3fd00a20f6c8ff854f0abe024c2869251087e2b2c528913b14cd2b2e80791212595299e1fe8d451596397469d47db860202c43ed83fd14ce443c6ef4a678086557c7198a6d1c7a43645338d328fb733941fe910f19762bf41fe91ff0abe153c29e83db24a2010c02882372abe3ba467387db19c22afe2f1841f223e305a3edc0432abe0ff420386410fb638e4214881d1cde403c0498d308fb716ac32085e30abe153c20f90d9223e0fdc21a8fb51fb618e45a58abf04d20dfc09487da95fb0ff48ff855f0a9e0f6c9288afd2222365257ecafd07fa010c028955f1b6a363c72ec41f1e9a447c74a4d8f808629b46dc4b958c9a14a2533cfcd201d1bd62898eae860302c41808caf0dea010c58a957d168a2e5237ac301195e02c458a8bd4860302c437a830114ce2d167a58117015a2152533c0432afa2dc2180d367220a462440e8821104e04bc0968e6f100e1e243e08e7526761a840e58b1514ce29441808f4b19490c0601a83fd1a022ac488a810701b63a0402c83011cfa3a72533cb1500864d9c40e8e6f1cea4414093955f2312299c5a28cb3194a32b43218495083e15dc9dc4b45880e201c8ec844b1a0234346848643083e2b769dc91952175299e9b388270f820a1c0568855020e49141468e808f3b1a8435183bc8deb32ac0588b1516f907ce02191c1103a473473781f3227917fe058879d14ce17fc8658607008644ec8a48b3118d61bd46064ac38032452a37ac127092a1bd22ffc0b114ce1e742ff8ac3211e1e72512c8071cba28922ffc0b12216097c20380b10c9200d42ad8efb2b3217fc083843f15b9299e3ce908f19c5278620f86d7182d1e760588a67168a1e744f090cb07f644ec8a48c6b21c230324f0c9e1158732bc58a8b6893c302bc28685d70c763d64385852912211e76058850d0bae101c028879d005a432c8be881f1062099c86a9415022e010c8a48b3113c22b0c7c3479d816214349e383dd1cbe49446c785630f392d1653380b11d1e02c42018b450a26432c89d8e3321c2464c6994b45816201449e38b45043643e41ee803525ae144c291896694cf02c45338ff922ea432c5fc517597da2c545ab4ff981623fe48658cbf14a2432c6794ff981623fe4885ccaf162a2e027fcc0b1080e45f440f88310a1a156c2ee942c9d1f318c6168c3b2196550c5b24a679d1e432c71e8ddf14ce3d3a747c513195610b4410878925522df26c7c4030bae0fdc056841f29a1358620f8c60992b28246594c17883e484c74783f695bb1b9c8854a6784c22072514d0e11a2d289685d841f185d27f6056908a9073107c88f40b18162325226bc63f1071117e1d58a66856b095415a41a9a3ca149a058c0b108be06a48e891748353117c0588407035245d426b8a291ac227f49eb8c172936178c6c094eb144927f60218d4f296621a420f923b103a15b42f18add29d6101c7fc8529100627f44414d61995e52a46c34a2988be02c48ba863f0bae0fec123827b212e06ac8e585390c6218cc1b8841f26d5289613d8d79005619145a98d8f0466142c9b8927719fd135e8ba8609050e28a45128c1f182a010c26b8c2110d215148e6949b2476209460e856d03961df420f8add184a47a435881eb0b51135e2eb863f09ae010c6b051e1848e533a6b0d3cd23ca307226bcc1b29364c9c26b8c1c9073097437f91ca8783101c4f640b188be0f048e8845f0782190c05890cb1072305c2f18d6129d652cc8e287911cde010c8808c7d2122326a739c4f91ddd35862f18e7323c200ac8e28fb12ada35828f0cd4b2966466699384d7883e135a739c407046608ec7ca8d4b065e200c63e4d61a9361bdc6ba4c179a9e526c0158d81083e1bdc1198f950bc60cbca7590bb18fa54246bc46f7883e101c0408eef0f2213bc37b48398352117c1e086432936307420f85e329d642ec6b08c1a8aef)) (q (ReplayFast.packedGroup 6 0x1efc163854703c6069a082c10502ba0efc2638bb9174e2ef45df84e1005608cc85e44c7877e057408284c717aa2eac5eb90d1005608d431d87911cde201c89e84071dde1bdc91684cb17a5131e1df815d264e207c7d890d116e90efe0ae8105025a2dac0968b690bae18ec0968407084e207440390bb083e3acc5b3415d877e0574083887082bb0efc0138105025a02a430484070776131c3bb8de11bbe1384119815c898f1ddc993948d004e010c20383a5103e207441081c51f6239bc15d878915da131a3bbc027080e3ddc434879b103a0a244e243bf820a1824096840707760c040a987771882309c61d8a33146e52d421292170a160efc61e4777820a04b43bb8c6518c630b42eb863b24221e1440390bb1d6635823bbc3bb0602054c3048777195e0eec1808153008618240968869103a071461885d70c7628927e8d55123893f0e203890d8472413a0aecf3702ba3bbc7d8890d016104160828fc29f9b1bdc5dd4fc38d962ddc11c8b5316e91b2e0968b56820b101c1dd86cb02a604148d0815d004e41a411d8d948d9718242038fc3004e41a43658cba9f8704b45f7932117d93ed638a898e9f37411488a46f98df2130a7b3c4c3088a4aaa73fcbbf0ab62ef2731cd9921c2365a598ccb319624384656412d812604b258acf311f052b660438fd294ff56047784045880e109c40e8807104a1df43ef881f0f8608dc0224a71850e2832096c035259e04b2537ccb31f8632b2425d47719d91f6e302870b0ca904b61dd884b016204b43ed484b94a240b4096884a83e746ec0f9484b99762df4990803d1956473453682691ed6339a096c07d077604b453780b1020a4444538840722fa20747378b71109646ec8e8885894e304b45378407077602c48be881f106201f408285990a1a444456c4a6fa05a04b2426cf8720d9212e5b88b1518fd204e08e91168fc70474a8d452d9cde201c73a91f504d614b4193884b102512ce2f1931686b7027c7cd412d825a32042598868825b0d6c434881d1cde04b47468e7504d212cc7b58c8e896720747378e7504d2207c0968407074a39fa1adc12d080e0d6c6408cbf07fa120c2b084b30a0a47cc21f881f1062450c252435b808629b43f18f66825b01f420383bb008621340588051020a14348be955f22922cc48dc881f103a31fc5388a6f1902323c644812f025a20c4737880707fa107c73a91f503960d6c2f18f4d049e323489f9414909b21345288a7e9ac7358c90b435b846e0d6a53fcfb514fe32948bb8b7694ff21a44108789008648ec2b691cd04d2207c51a85e92372166420383a514fe04dc8ab8e630b9a545c659932117093ed67da8ca522f62dda7dac0432372166420383a510d246f491d881f103a2084134856d1cde1e2453f9157212217347318fb52a2e33d27dac7e100363cce08e90d49cc72dfc8bd8cac94ff31fc9088b70909b29444264891a19632fa426c15300860e9453f8f33109a4f3c8e6826f190121360a98043080e0e94365932110d231fc53b8a7b195e32cc40f8825103a47348d99157108639bc136826b0ada14b42e9913d24120c9c0938133195a213c42690230f7e224465a837d0e46398a365c4070d963292799c043080e0e945c08b7516ee2dc41fe8035046e4f3c21391cd170a178c40f881d04d22b747378b87212219048f88b7e94ff3ccc53f8cb12642330253fc4071f6a109c8d9881d0d4239bc8128ca514fe45027dac40723e6071465793c719653cce0218b8116ee2dc45c184830ab6141499394e9103e2e1441885d70c763cca59ec34716791f6e2038c870fb6109a7b4c64d23153d9e8e692bb191d1f8e02183a5080e21a48e687e3103d39fe9d6915694a300b452847e39ece455a2eac7bf0ba90efe5718cc486b7101c21388250efa1f7c40f87c31cfd0b266cb91e51b3501162a2840703ce16940d385a9052e0a443508575056e1a0417f82c906b61f8c3c1804508a20efa56cd2cb087e2b6273fc5450616079c14b81a70b520c1415b8e7e9eb3107ca2f4e9d824e407a731c50b1cc53a56910921695bb1d9482390370745294604f9282921b13bc7e84859a01e323a082c30101622944aa58e95020a474442c93272276452440e8c6b181a39bc40384951cea47d4ab5922a90b347440558d7c8b77083ca0942e58eb62442082c0b11d2a0c04528954b008604145b493672312557c40e8c0d18d639bc40384951cea4cec134856d2ad64744ac5410586022944aa580b11d2a0b9499380432afa2d6440e8e6f289e04145b342e581623a549b3881d100e4cec882812706022944aa581990ac2029c28686090b76148c17289108b77101c40391d908964cec20f8add0ac218240cc86410a520b9647b890d0b7616fc295891311a219fc17288589d2b0c04528954b17e93a3e1fe90d89c8f178c9344a51860202c47238e8f17fa143493c881d1cde39d4134804314a255f45f78fa709a63032747cc6318ce010c8e6826f1f4e30ea723c0b11c8e010c671957d07fa53cc6454e638dde1d52723d5491f4e283271ec495295d363e29484e885df0bd417781491e6924061fc8f68860302c41808901080e144c212881d1cde403c89e8d89824e3cac5f44a67891e299a6a0c53d156934c628b850118e12ad62ee825128ad299e08d90609307175c841490195b60c02471c02d2a25) (ReplayFast.packedGroup 6 0xe9471d949b07f617747198b33280a38fc699842b103e20747d88e6f00fe39d489e80ed04d227120cdc1a3033601cc0e28319805628ca0e2c02b1ebe28a411d8319219633920cdc073077602c40cd83c10a5a0714993452d846608ec296802b211e526c9938bdf103e50147d8877a8a5b085405283970a5a0aaa0cdc3bb016201cca5f823b15d60c64847823b0056526c8c68e3500fe501469a80430056101c1d2842703364a22575c287054a432c10a803107b602945a3838c94674d648ce49c5802a063484b41c5808600ac20383a5103a071440382bb297245024dbc1dd27f51deea658b968633423c5eb41a380560eec0d180b10632439c7a7881f103a3ec4737807f227a041c0938c8b065e4e5218cc1a3077602c40158073063208ec84790e71e9e2074737913d024e3cac646431983460eec51b80b0834701cc1dd81a3063252fc119949b07fe0a1c1528fb526d21c542108b510eab268c748473b8e2a177421089a323a90c660d194bf047633c20d1c1a300e61924015915b04664d5a0d1c073297e068ca4d823b0ea9068e11d83f900f22e0c1cb81a304762a8c015918d00fe08ec1198043080e0e9467b871308564a24646819b903a20840cd8e6f28b21dea0d1c3970c9a147c18c85191fa61c34a04848d136e1dc499b873a80f3029410a803107b6233403c83b30346033c47047ab8c860a1c15282150062512c5864337866e3e723bbc12709cd01ce09687ab00e62fba299c23b13d901ce3d5807319861eac65285330eee1eac1dd802b146627140584a33880e144c212881f1f6246749db8bb8938b32ec102802b2382207c7d894cb197a501464045338f5614cc652489186c62952299c7770f56101c1dd802b295214cc0588891219646bc6ef4891880e46bc6f045338f561ddca54802b1122101c6f082050a0a379c212881f280a14ca3bbc7ab194a27143d583bb0eee02c451993b7177928ce4ef8a25146528de0158a2894674edc5df47778f56277c3bb8cc1144a4da46f24a258ab62ad23bbc9c50f561ddc9e28ba68eef27143d5802b0eee08ec5128ab5278a39fa512d3c5177d27163d5949b194a0eec0158a25016228a411d89c5112237aa514c40728b5289601593fd047628946f293691bd528960908a812196379c58c851b1fad27168658cc08f5727149ee87aa878300ac1e047ab80e632523d2cb750527432c658415f8b9e08e420380431cae09bc774879f0f4a4a5c8a68fb10eca1eac3ef842901064ebc367829325a21d04341815e938b01cc5048870927304b45fc4883889e2422438c12d17f9081610284070a0a109440e83a506c5213ea028b58909700acaa64777880e39ca2e8c3db136914cea7f8d18820b009c834407380e604142998caf0ba24f746f5949b0bae53ac6f245d1a95232ba082c073020a17442994761805608d4a2d45d1a1961744a4d875587f2212a2e8c3f929361744a3b8cbc8ba308e41fc94bf28ee32b2299c07329360fe4a3b84cb825a2fda082c073020a132c2e8853300561d54a588bbf0c76526c7e647558466138437bc5e3293653ac6f34533974e36645768aeb0a6608cc27045d180e652a4a4d85e329d6365a265c10500e64f742654547a936178ca758bde89971ddca4d85e329d62eb2082c12d17de0414039415d825a2fb2082c3f9025a041499085e3293653ac5b34105825a526ca3b8c2e80e701cc0ae81051bbe4f74657410582ba01cc08290cb099637849f08d94899704b486589eb297e32aa0aec073080e05742658caf0056526c6f28505264e3bbc40f823b1f6237aca6583fb1451132e0ae8073020a432c6608fd119490576039815d26a232ba25cc5d709710576a4d8073020a432c0ae84ca8a5b09a47c48e7489974d4465844c7846a00ac229c50b00b5057611c815d04d24534993415d880e08e41ed82c702ba1414203902b005632d20aec6410a0a0572220c5e323e105762038239205610a4015881f103a3ec47378083227a041c08681270bc647c40ae8d0887473704a028d0e82bb0cbc8f74073820a010c096840707760c040ae8a81187e30ec51c90cb00620f6ca4d8c3d083e14149938825103a210c7378807013244f48fa8269024e15b48118c45198a178c31c83a30e621cbc03983bf02f6220a1d1c80723ea15b4916844b083e0f6c86590bb0c721c643978753077e11b444184c7229e24e20aec12d17ea0414304812d080e0e940ae8ae5064e296463983fb0062526c63590e1181a120c2829327103e207441887f10a5a1b247c38d6909450c9e09690cb17f50b5e0218e6f100e026480b913c858f142c214881f21ae0e8c0f1c53d272505762f480430c1204b42038427239a207c40e826904d609b43e18e6f100e44f48fa922d0ada1a8406081e3195e294c2f1951718d63a5422985d10ba60c9c424815d109d078e2038427103a201c8fa86a10ada39bc89e8127245a2094421881f0eca010c8e6826d07760c040828609025a1414759844d03c608dc16386ef0746435c819844108ca174c16b8753111e1c8a163c407084e20744038505245a47d42b68043239a09a409683db058e2ffa263c3db24fe3f6c2db8ac308790efe1f684911fb647fa163c64111fa18c44da876102f654a20f1c50504d230bc2f1841f204618e461a87190dde1d4c3aa846505160e8a0aec23710a6))) (q (q (ReplayFast.packedGroup 6 0x9d416a813c802b015c015812d0776076c00a80b301da175c31f8079297e08cca4d80ef01623d3c40f881d1f6239bc85d807f1cea107c13492772b3503be2cc83bb00e503b60158407074a010cabf80ef085614448de881f103a4dc412385dd04d239bca409277227a0634a3c8d3681670054203884b197500560ed8057002a20d4203884b00560e941dd80ed0162010cabf8aa521ce28a47a7881f103a209c7d88e6f100e01fc73a913d253a47d4916836502aa055c3508575089a09d497487d303d61ad418680b3033d06861fd87090a3e4e343b591910c0503b60a98407109600ac1d288690f36207c412881d1f621df4737880700fe010cabf8aa5237a558c89e91f529360d9435180c10aea09d43e987d70ef21edc0f586b5027a16a407681a0802b076c02b81f30c12101c425802b074a21a43cd881f103a08cc7d88e6f100e01fc02191bd2ac644f48fa826906ca03042ba930504ea06343e98015089a03b405941f383b60fec02b93d715ca101c425802b0b320eec434879b103e08cc7d8807f0e2a041c0fa865522a607cc0588109198652545338d1483eb2ad42b1950525cd07ce0838715218a2a0c4d141db8056015c9eb8407074a076c0f980432afe526c7208e350bc609ec7948e43085614443cd881f103a4dc41198e6f1f6e3e5489e818d065e00540768d3483e7076c2038057109600ac9eb8599074a0eec434879b103e209440e8821104e08cc7d8877d1cde201c416807f020e07cc3048043237a558c89e91f50a8e0aec13483650d46049c060857504ea1f4c3fe877903d607d4058815902aa055c22686b508f20c342d48687088507d61cb80a505620aac0c086451d4e1e4c47f830511d107ce02b886927ae2074403947a83b7101c02b884b27ae378402b93d7080e212c0e586f71bdd072eabf8056838b2cc463f40f790d2207c3d68fb1080e0e94086848322ae532c0008003247647f407b85710da60d8453a4073814a01ca0b4c27b1f2a2784abb40efa7ae390472283fb0bba2cca03cd3d715ca16641dd8bd7140609ec12383fb0c7e425c4c7906d0a723e1c318933326d501ce31f827b048e3edc7ca82b10a720e3c1d08e990c62107c370873680c7268c262405780f204b40e2805700c601cc14381da80af01cc84781cb00c600a401e83bb02d20c040a98073050e04b420383a501de45cc02a805703d203648e08825103a21ac4218e6f100e0aec73a913d24ca4764139860d0d421844939846d08d645043ff81f318d20e043ab40ef8396018c1dd8169060201cc244851b0c121324014803d02a604b420383a522e6015402b81e903be3c9406c8bfb143a28642e791c1239a477c8d9919b104a2074134827307e621ac737880705b244f48ec87b7024e112c235813d09ce07cc077912d27e600520f9c6a102a60a1c39e864d074214744ce82bb071245541af861683b700a401e83a5236621a4350881d0576234a0e5c169025a2fdc9e28062834b0694a154063825a018c0e2c16917d905f63dc8c6880c7018c03cc12d02d22fe2031c06302d201cc09694bd02d20c9c031c3bb02d20c04039812d00f22da40318c63264e20747378e75100e47d40e5856d245a114489e836504d220944218505025a526c6358a5314ae0a1c1d2817d18ea09d42f1841f0c723ca43e9871918ee1de437786b30ea505f69e794051819018e1fc8169025a526c635848907760c0428d8a590bd201cc0be923f025a526c6358043014a29642f48c752382473440e82691cde201c89e922d23ea049c225856d09ce018c63b864f2815018e80d872d00c601bc0ca81da82fb0fe428d8031050e0a9480183b3207a0bb40a382791dc63dc41b884e680f30eec0b4830100e604b403c949b16ce05f45b283f9091248fc244851b008604b45b691c1239a466c40e826907e639bc403913d245a049c22584e7033644b4121822c83370fe428c417d825a526c5b383a5264e207440391f50ada05f4a078b6c82fb4f3c427407987b601cc1dd8169060201e409680a50062085403d819b0a0a4c9c47b881d02fa39bc73a826904860aaa0cdc0a5050e0a94526838c80f30eec0b4830100e601ec07080a5042a233414382a5025a0fe401895570f5621f403c83b3009214f42a78ec91e5e165c47088f511f60adc17e86a308a207240fc87c90f060d6480186a514c623fc2348eae82d307149db81c50a26101c212881d1cde01cc0cd949b1cea44f4807812716ea09a40a98051195e0f6c0f98cad02d22b2c63f41f387b600c41fc887d076629f46568c7f088a046c7ed83331ee507160cd8073050e101c1d283bb01620a9402181c5004e45740f98cab23e620744108e6f100e0aec3c492650d42478a0f9c3f9004e463403f810729360a1c65684890a3612fc222844714ee29f453d8f8f03e6107c65941c5995e1e940398caf077602c4a4d81c5195a101c5ba821507b60294a8f807b02d207d40b5817301fe31fc4018caa838b526c0398287054a0eec0588caf038a146c5ba81f5850e08541ed80a5119a23dc0fa85110f960e5c40082d311d107165818bad0347085401883db014a0e320cdc073025a00ac0d1819b038a0f0411d8a3302a638ec1fd85dd166638fca728f428783068c0cd8a37038b00ac03983bb016252fc11d81c5293633acaa894cb280a322a0e2c043080e) (ReplayFast.packedGroup 6 0x10c5368cc086fb0d64059957f19e10d860528f1486bf10847484359802a0d642b3929300290d66059801506b24cc45048cbe86b355fc05941cbab463d3a059c1f9016633d2096c26904663d1a07bc12d039603dc1ac412d825a0d660fc8870864f0ffc99c41f9808607e48e6430da3ca2fda185c3dd015e23f2182c48318050c0637885430be50bf634f86a3239d0bee8e8801485ab2fa409b8bf685930ffc31e8982856f3f9c01b923d2766463a153c6b113a507e613481f59f5200520f9c4f3283507ae28e864e83b711840c880d283b347341348f1483973e9c00a412d825a28245f7415d82260ccc08040f7aafe24e2076c44520f102ce21d801480af14446344045a14200dc2ae8191049a17740df85bf24b90056022801502b9011602b917701ee011407684070a0a109440e880723ea15b4916844b1cde39d4134913d024e072c0ec80b30d4e0fec01885d70bd22b947c39231219a3974128905c83b3526c00a84ca81ef015c07684070a0a109440e8807002a04b407b40ef8bba03ba0e5c0150d9503be128927681db011400a812d01da2d940778b6d293647945b340ef802a015c09692a11d1a52544058b5f16ce2084244842d157214445b740ed808a03b400a812d01de30ec0e58c670c7e175c0218015025a4f346308ae3083e31a485d95ae81df00c41fd8015025a03b452680430bd22b9402b859903ce3a349e68c6718c2175c5718c6925ae3e1c28886b11e765664412881d104210fc98e877d1cde20b423b85a7227a39d4225856d024e09a405994df034e01b44b840ed8bd22b9402b8599077603b40e280ed002a015c09683bb01de02c4289842d103a201c07bd2a117f903be02193cd006203bc2f48ae5002a015c2cc812d014a146c07b9051034e072c63d41a78a224b8a07bc64b0e1245bc47e876b08bd03be021801500ae04b48dc8c6e81db010c00a812d279a03b407791e5187903be02193cd002a015c09680ef23ca079c63886b11e7620943be8d410b5103be5718bf681db005402b812d17fa3a345f74045808a03da059c41f09da0fd431c40458166005402b812d10d21514412881d0efa210c403850501de0114143957f034e010c51a91cd2936558c8fa836504d21a8c2ba827523d21f6432d8a4f112a178c794872314ca1bbc859404580ae21a4412877d0a8a03bc40e8807002a04b40e5956323ea1a8c2ba804525a502ce05980ed01ef04b400a8bfa81db0a1c00a8057025a0eec4348545104a20743be880701da03bc0ec8a47149603dc89841d980ae151443488250efa03bc0d3881d100e0a1c00a812d2936558c8fa86a30aea47a4ab48a4e834f015c434881d100e0a1c00a812d14ba29848fa80f78aea47a2077c1eb0d6a16a2076c869104a1df4435881f0eca20742a284070ae652542e791b9283e10447e38613298a1ac435786cf06ce211439040b3802a015c09680b3187655fc62185e329d60306a4d8c3c8167005402b812d0166319400a8057025a02cc06085e329d6526c63640c180ae005409680c11d1a31e2060c0570167079c4348545046e0c2c40f88250eca1f0c3ef877d0bea069c14b85a90ba61a0417d86b10de5005600a80b3018203bc31f85d7233203b200ac015293632b2060c05701da4c9c40e880723ea15d42b88e6f1cea44f41b2881f10621414abf80b3050e101c1d282750fa21f5c3db80c11006455c9c886c90fe903060769327103a39bc73a913d06ca201c91680c1103e20c47d8850501ee526c077849b002a101c1d2813d02a6043c96c81d908f612543f884a70bde342a0ecc807245a112c737913d024e107c2bb40f7a93603bc07680b3002a101c6de880322023422077c0572afe03ba076d49b0166015c91a80150b320eec07680f70c7e09ec12381c5260a36d429c89f4838b0ffc2eb863f04f6091c8569305131e533c3488539032e05a207bc01500ae55fc2f48407077636e46df83ff0912091c55c8dc5085646f4ab1881d04d2112c73781ab227a076409384e70a3602c480781c481db526c02b957f008602cc143801501da03dc57d8af91b6a36dc20f85e304f621a451a91cd1e52558c91d882506ca36ec226856d0ae215d442185110d6218e413a87190fa61d4c37486ed102903dea4d801501da55a465640ed802a015cabf949b0086101c1dd8db910d228d4ab1881d024e112c73780ed22fe29bc05840ed824e3cac68640b3802a015c05980ed0bd2076c1fd957f2936366c73180f71a01076e07685e90166126c00a8057025a101c4348825103a210c73788072afe46f4ab1913d23ea03dc134826b04da1a8c060856d293632cc2eb8505195a2b8c20f90bb0c721c640ed8153265202ac3ad82890516234415388ea83b704f43da83fb21c22ac468787790d620df43ab419f87f63a22077c015196502ce076949b00ae55fc00a80b305923652059c5e92936015cabf8043002a21a48de956324762094134826b04da1a8c228856d0ae21df442180b31b722be46da85d715c6107c6dd86390a221ac438c87530eae0df414687bf0b52211c341854a8167015ca4d957f002a32cc8f280b281db015c00a957f293632cc021923b0ada46f413485992b1602ce656801580ae50bc2038057109600ac00a91af2afe4c9ca4d881f103a3ec47378807299639d489e91f5245a03041b2857500f3)) (q (ReplayFast.packedGroup 6 0x132e88081b086fb475c20e804b07f6460499f83d70aa63dbc02789dd08664e9426b845e83ef0fec0fa933e834f432c1be8073194e07dc0b480b100e610340d38dcd08ee313401692cf26920b0c6ff8e131a3e54448d644778a260e162068eec835308d477741a782d202c403981a7005a4b3c16185131992458c64141a782d207dc03985d7015609441c284cb046a0fec018905d29f61af462981a9034d0e1605883fb29f6144c46d81a9835214a21b8c5132b1107de31f827b048e3e5484b801b0a72065c74c8631083e249c83983710fd21c0c0fb875f070a11dc156806900da4c0431b892e899701cc65b44bf9b924524688446388c61b1a0b4d08d02d111e60158478894f18fc1238f950fd23d4223bc63f04f6091c1584361881a55320b4c16906c24224a6a436180e611dc6638bf1194e10341b0447989f208d402d436180560d843cd447782d2023c86581c482d30fec0b483d70096460499f8f6f0ac644a222fcebb08bb54ac10c82e108b905a60b4837d80e6331a0b4c07302d20df46cf8c491b921146206884a889b5574868444399464c9a1bec16906fa01cc5f8437d80e61034653802b13da0d8611a8cb684db148435e81a683f30f5c8299001009e3a0a0b4c08f014a18fc01890cb0bae07e4909820102d107e60528031219610740b4c63f07f6175c13d82471f6e41744c782b10a72065c0b4875f0c6107ce40f883103e502460fc8b6880e702442eb863f270a01cc12e84e084cb104c021836080f739b403d41d9805632a2048c09103b249b413280331e0a01ca0ecc26d03b10246048837c887720e476d90668123005465c8a6701210d6601481e52612415c83d409187fe09b42eb843b08860d64056809086b3175c1ff826d0876110c8e38015023e11345e58dab0052079483d87851cde0d62226c5d704da0ffc221811f0086104c86a801b0fc209a49ff8098888700546038259238e315a21dc26d11c60054603825923ca315a1e0c13110f109b61a1826d078210ea12cc04304b110ee00a8cd7002a50043c88411a1a232a2203ceb319ad0f068f2837c871b0434254438981a611821c0c14710b50df61be80730086005465c84e1219608cc5bd8f370f2a1e24022902f19510df603993c703b10d6673a82690fc2006c86a42c3805a431a12fc11320c101ce00a807319a909669ff90908363532c8ce8c7c80e706c400a825904da41ac039825f19b232a45bd8c8503da4fea12fc1b1220209b2039c1b104da0eec039825904be005464b93791909097e0d8825904da41ac1fd8043082600548708ca92906325c66b802b09c9096600a8cd9002a0d641be825920fa2fca12cd06b07f600546548bf304be41b400a8c97002a0eec5478bf3058600d412c42c396f6335c01482c286fb00543038bf286c304a43d74359836209b600a8cb88363005466a801519b209b401a8287051200d4845809f0bae094c82e8a49002a2a3c0d88309802a325c89d8cd685133ccc4fe426d86860a1c00a83bb05120f7413642fb845618040c6910c85130a24018834303b20fec2eb8015077609447cb905d0d7a32a40f390d10f2239bc73a8269045606ac93b818d0a721f1429e8b3d0b360ade0868c8485130d0c0ec8015046a32a2136c0a90436072c4664259938e3e1a0fcc1c703ce2d720fbc75d239107d689383f68397072c5e681cb176e079c5d441d9802a2fca0e5d4fd1bae07b46c941c7a9fa56720d8c3fb2ad620e42488f870cf654b4925403d85d63b3476c4015802a101c927803c82bf14840c240b394020b3a00ac1b102be02cc00a8b852afe3e9c5c041b185f6057e0fc804301662e145368b7681db3f9c14382a50ace3f640768259041619242e1905481ef04345b8403d884e03dc79b8027007a00540cc8407074a20744108e6f100e0aec3c48e75227a1e7479680550512071c05e836523c60c1c3d491bb0b29055e134928c82ab0f6c2b095a0816700540598fa70086005405983bb02aa06c4058415582ae055407b810902be322a0abc155016603dc00a83bb2afe46f413481b9016204248e88156837308241b041558086055400a80b30363082405281d882ab0eec058815502be03dc20381cb1915057e00a80b304aa08240178f630f0228040c8933725260a1c15280eb153a322c8058fcb017206c20aac0b3002a21a4abf91bd103a09a473791d109a62162059c15f02aa02cc2f48cbf10d2207473788071cea55fc8fa949b04d2330c2b6958b197905560aa815f802a05662b085ba82ab21a405980f706b205540af8239020e005440e914d1cde201c134913d024e526c91691f5089615b40ac81f519ce2a9c6778aab07f2146c2448ef109ce188c25f86d5088a402c15b415981ee057c00a810d1f52055e2698c8e82ab03dc059823906b2041c00a802f00a6066420383bb016201447a7881f104a207441087650fbe39bc403882d229a44f4a27929d04d209b4135815902ae055414b81b91fce0fe43ce91f503ee11e421f923d0a7a155c2fd837d26b907de2cf830903ee2a6c73e437d89122a64713435986fa00542b091ff07de25841ac8cbb264e03dc00a881f103a3ec4737808315ea39d21bec35910d203dc00a881f103a3ec473780831cea08cc1348cbf1d8255fc2f18cc286b302cc7e180f685af0fd416b40b3802a0df47d383590166) (q (ReplayFast.packedGroup 6 0x158c38582c8853f0fec015841d0bae18fc9098287054a020414f857117950a7e3c88bc9038a51b45c741c587f610740e241c7883a175c31f9213050e0a940e38233053e0fec426429f87f653ec25341c782fa0a7c14382a50c7e10742eb83fb038e08cc83685530ac62ccc164cabf094d071e70e802b01021e5c41983fb083a031c0e38d29021a12a4373825d131d071e1fd81c58bae18fc9098287054a07d42c5419f8f2a1e2483d417d80e6067c653819f17da10740be85e915ca175c1be819f005a2dd40cf8caf02fa4d0441a81c523ca0c620e2ccaf0812109c40e8e6f2592069e9048d00833f05f40168073034e067c5b0802b081a20d4aa68bb4833f00b40cf81a716ad06a612888c8833f05f40d3802d033e07148f281a8838b00ac20e85e915ca102438a879b046608d44ff8754835311445dd419f833e05f20d3c1a700e606a45f841a782fa17a457285d7083a0df40e2840902fa4d040d48029005a069c0e382c9257a288a164c409268200a42f48ae505920b9427f8bef007617fa0d3c1c5034e05f2172d2bd18250b2616485630aa6389ca6a41a78992069a0e2c1a9061a05f20d4c1a90742102401484e1046639ca0d4c1a902fa01cc0e2917b05c90e860d483a102f90b961728dcc874301cc8f28cca86c300a42318e06838b17a457281c4835305f42f48ae50bae10740cf836106fa45ec9a083a1035253521d0cb1705cb00ec84d41a9891612342f48ae50bae06a4245848d081200a479b82e51dde1e4416484ff1cde48246a1437d8c76160c88e8ed90bae18ec90983ff07ee49c42a682c886c305f40cf841d07fe17a457285d707ee4794246848b06c208d458981a886c31034014879a85cb17a45729124835308cc8929456833f47940d3417d805a05f45ba817d195605f45f6817d00e6329c0be802d035202a40cf840909e60b9465792172342207c40e8fb11cde3fdc08392c90812009c7778233099235241fd9253202653ec06b8e9c833f067c65792c9033e32bc18c85d707f64c9c744881f2a02340218cd2c91b2d0b967f9826921ba48e20d4c63f004e00b4282840d264e3bbc40e8821046639bc3c4923920f609a40ee82af055a0e5c053419f9fe609a47c4923882fb00b40cf817d03520c641b08bd308120b944258bb885cb0fec20e82e486c300ac1be836117710df62f48ae514060fec2eb863f081a3e1c7be8600863345ec18c817d0352067c01d909b093213e41be431982fa06a40cf917b063200ec84d83a1093354ec6ef43a186fa54ec31f8511281a38fa1bec63f081a00ac9118eef103a2084a1e82331cde1e2491c907b04d207747f982ad072e35da18cd53b1c6506a60be802d03520c641d0837d16ed0e86206884b07422eea18cc1a902fa067c20e802d0c7e0c6423e84f30bae00ac90b881f103a3ec42a594cb00fe049c083934d16e10c6618c83a18a0a00ac911881f1f62532c5b883fb21c10c662eb83fb06322ccca3443198056488c40f8fb12202532c5c942e58bae2ccc25341a9a2f6067c0d4840909e60b947f9826923463c22172c1a902fa067c17283190076426c65f431989e61024264802b083a18fc90c8eef103a20841198e6f0f1248e483d826903ba0ab41d084a685cb06a4279840902fa067c172802b1dde468411a8d5885cb13cc204802b083a17a457285d70c7e484c26b803b07f64ef463e81f522b241b20d4c50502fa0b940a98609081a00ac0d4849885cb067ca9d82e50632110c6ac4319863205f2172c50502fa0b940a982870c121266015840d00764904911881f103a20847d88e6f0f12532c04b809920f602f41b281df00f10b9601680a704f618fc172417d833e00b42728b65081a00ec0be8c610932318c7f98269246e39bc912449982fa318401d840d0052293420e85e915ca175c0f68e9309621e143c481371cde208460480991f7209a463490b707f607d431e88870932125c2a3417d8076103420e84b918c63fcc2c18269223a48dc394817c897300ec2068e930f0a1e247378821013209a425c8f3b18d115de1f384d089cb067c272857722f654ec2218c3e8aef00b45ab44e589ca067c2bb953b17f115de0f68029081a4c2c83d44e5833e00b42728b67083a175c31f92130aeb17a457283fb0ae30974426454b881a39bc40b8acd243d1396016819f2a762da41fd84f3099218fc2eb84e507f6175c59945478e0619ec2c4863289cb2dbc35886890a4227520cfc02d00e6067c27290d10f2a1e249a89211178513966248b61088710348f991712421067e0168073033e2f0c2968dc8833f00b403984e50886067c2a3854b0aba34422a5c54b0abb5544a7b454ba11e347a2a3cbb5211e2f1a221c19f005645ec03984431719118e0f6907a833f01cc2eb84632202067c6e54543a11e381a14fc03b053d118e039802b081244045da8dc9007613cc2318dcd22b21382296d17b211e37fa272cc3716c245ec8478c4c88c74f94749437da6f643420fccc590d62317a0d3c41d23c2129a0b4d1d703f103c63cb88331ea61e4440b810f0262105c2319064805b069c0b4802d0bd22b9407885e915ca0df2078c41d09c90026078800922fd146600490e489af10248d741698bd22b940d391d7083a012c0b483fb23024cfc1eb85531ede013c4ee93a509ae02ac8298e83200113961eb89dd25ad) (ReplayFast.packedGroup 6 0x31bc9a88e368083010465e4477802a372a020cced1936335c36e86bf08ee010405680e31172036c5bf40418dbe475c200954923fe14f436380408dbf08cc67e46c78a2608dc36346dd99ae1b4e00a8cca8d7f335c3678cd708ee1b4c35f46d584de4d3a369c3d90a463c3c4da46cf815a1b2a020cdbf15fe0102365c5231e1e2442363ceaf19dd1afe05880151bfa45240498d1c8d6b036c071894688ef32f423b8cec8d6747fc8eb857b8a9a460223bccd70af602ac00a84770d661ad435cc3d511f91ace1fc803112c20f6c8ff83b30a9a1aca23bc01507f211dc35c83d5100a410c00b804d228a0eca35cc0150162312c7af8bc488ef25848eb8da1016211dc62546b59c16312c5e2823925891ace41480b11b421d84625457b99ae140e2918f0f0a05072611c85cf04de106443184051d16222c72b913525a218540e4857b007e0da48384087823e147c40c83f90afe4f2c0438f671fb9064e3868fe7006e0fe41cd8fd3244e147c246848b1c4e1dd4805819325d63ac40e046afa52a0f22351c41d0d43021c7a6469f81521a12348c2390d090b063d382c08d134e9c931468584922372341c54503ce00ac11b92630f8a3c743c8800f031a09a47358f3d064a0cbc8678d268d0300b411a83431b6119ce1fd92612705198692c94aa8cb736946288eed1ba118fe1fd933f0a9a559a31ecc511096369228bc9a102fe12e2254c73d13ae145c254873f1d56275228bc73d13b24eec76a851689531cf425485178a2e42922e1c5c317f918ee20c91188c33024c1e04597904a207443588170b2d185e0868db48c1b04349b84601a34640922ffc511070917f60168cdc8bb74cb45ac45d78152086c0e588d485bb0fec0168451134202a439c86dd0e660bac16e85fd0ce61b7c83a8219216e10841eb952b1cb250922e9c25d26a910c608994708203044c08043dfa0c60f7c218430d9c42148418645c399ce043464745178e721ccc16e86610d7d124e28b8cc88743126c1d04265821609921dfc493077d16fe2cc9376837b3a840de44df8e7a137a0aac20f02a916ee1ed87aa8b3f1aac9d2459b892243f22cbc4150c31070e01b81c28b2b102c7b0458b87f24cf2165c685059515d601695168ae300b485a44db8916136a1d8c3d5076115361d58a928a97532435c454787ae176a28bd52517e1143e17182f3043d140e055891089c3142c27f8dfc872b02c46af432382ee23f2016c343005905d60ba817f098501ce03984df09c2143c6b6420d883a012c1b0804f1cda01da070c20d059a0e5407083228933275424c89d6837b3b3c75381bc89cb3e94a1b94f10ea22492270c50309ea35aa26fc5171b0a13fc6ba44d7889620fa25dcd570a024e7a25cc91d12421cfc48f44a993b2275c3a1899c80e701cc66f44a7883a012c1b0802f00ee3dbc0d680d32735126639f89d888c723b448e87471241114648f891d0e9a23b2133c04f04cd10ee9f38022880723cc49188f111dd0dd64c8874513b61d0c4cf43618d564e1a18cc5110a0a38fa07fd09501fd0c3e394851d0ee50c364ec89d50e8e2672172c5011735099e9b690eb1edd01ce71c8d64805b01cc0168267198d05f61aa8353061e3b22016c17d005a0b94144c03505110b960be8287054a0d84172426782fa0c3413384ba861b01cc18c8ca702fa4d2413385e915ca100c851843b06ea0c3221dc319005a2dd418c8caf02fa00b421d8289004a118a21dc403214611ec13385e915ca41f44c782e508761b9c00b90d5020e11446554463942e3292228d29f192110ee20185d7083e0fdc133863f131e1c444f0858909be26c218cc5e915ca0d8418c43a18a1a2e921bac4030bae107c1fb84910c76484c21d436182fa099c01680350512100c2eb841f07ee124431f906d24260b1218cc02d00e60c645bc802d06322df4016817d2692100c851830d05ca086c18c946904ce175c01a8efb20ba3ccc083852501c61af45bf924917022ddc0f3837512510c660398319199205f413384e1063205f40168073006a0a2401a8f330162099c77d81070806263c373840d22fa207c41088310f12191c1b0431982fa4d241338403005a175c85182e5061a086c01a905d1e66149471086bd0632436c4b8837d19c654e464c437d998a1ac46ef4319806a3ccc9a4840321460c3423d82670bae0c640f28d851df6041c01a905d1d4a259c92686bd125210b440f883106ea129218cc0351e664d2420190a3061a0b9423d82670bae33146c28efb020e00d482e8cbf03da3d1440f882110621e2435e84a506ea531a186c41d0bae18ec2c1953285cb10749a484a683e707cc90b42c98076557a14fc0ad0a463c3c47b41f58a2233120e3d2ad1d2506a628693b082fb06a40be8ca8835305f40398cc72a7606a20e2c73d0a4106a60be8bf3038a05f401688350e2a072c10d80a929aa06a411a8b1104662b1c4d141c582fa2fcc01681c5043605f40e580a903ea0a7c05482c9038e374a164c0a9038e4fec689429f838e2eda0fac3fb0bae107401681c5043605f40e580a9216e0a7c1198ac7046a2c440fa927711aa18143108711219a425214fc02d015206a20e3c2350351071620e85d70c7e484c2ba817d038e00b45b18c5918ae105c0f68029038a4af460341c7883a05f401681c7053e0fec14382a50c7e08cc836898f0aa6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd66020852301560d64278891086b337c489d8d6a81ff3b340e895948027010407f837906b21f8c00945b98a3e0ec437c8fda80270f5401a8013015a02340a583c11185004e1ea9251089a2dec2dc83d524a210fc72f853d07fa3eac05688551d4a00ec08382332246004a2dcc3fd1f5636a453c8e1e86b30de407f804106b2204c9668b7b0a4633540718c9701b613c44a3435981fe01045bd8ca906b2331a009cd7108fa105465481e50052004c3f7437997e60de402085c91eea1e442e88f750f2239bc1ea8cdd0b72410a2e8ce6f2049172607f8b7a8b731aac95985e1264a3fd2073c5cf11420d8a062c51f02420e6c38680c503161dd419080e686f303fc0208b7b17e60de466343d981b62dea1bcd3071ee9093e039891081ff010407f824f0dd20de424d85d086f31ba41ed87e50a461a446b5424f81fe29441ed80ff24a25524020863707b2148c1bc84f1139616e411b824e8b73113c6ce424f89e2093c4c443d987b603fc0208e5f0a7a1b7c6638c97008604c4874879f0f461d9441d93191ff90de629186c6866b0cd41bc40ff82b203fc2d683d917e516b61ed85b32a5616e475d81cd284a0fac2d691fe8b7300c48c083b707d6401c78f45b380960f6c75c85b32b2247fa1ecc0ff23ae16341ec83db0b720734a1283eb23fe1acc29e93472a5605ec0bc81d924c61e6443090e30bf6500c71845b981fe475c2c6803107b616e475d81d9076e14f4931879910c2438c66e45b981fe475c0188abd03ba16be2028cdc81ff0f6c02080ff0b5e290c6238c5f089e1aec4d786a500620f6ca48863708c20edc17685b9241916be020858d0b5e0f6c4d7844f198d16be1ed92b30dc103fe5f983db01fe23f221ec51f139503fe1ed804101fe4acc8898b2081ff16341ec83db0dc203fc1fc887d0a9e157c02089af089e1b4a07fc58d07b20f6c07f817b02f201a40ec85cb24c614f43cc88610bf61b9c3ba8cde81ff01041ed83d90b1a1b8407f843d0a4224ba07fc3db0b1a1b84237847d087e16bca2585c90b962b0c298855f125e13c44d7817702da47ec22780ff021a346a2d7c43f07b6163437081dd0b5d11be6d4846f288647122d7c58d03b2498c3cc87910f2e1f7c4038833052209a42378cc7261a1734497903902da0434396446f9d6637c221ec3db07b21634370803107660edc1f6846f2896172403b8ac303aa011c21e8cfb07223f6c39286fb0ed911be1ed8031076e0ecc1f7804107b2163437081dd0b5e11bc0b6872303b2331c6548e9f00864ef4134872da4523212391c3ef07d636a474f840504d218cc70f46e180621aaca48863708c23be41db82e105da011c29e920d004607740c687c519511b4e6fd8b251c4e3f4a363cd6b1be213f4a4943d987b60f62188c0cf062201da348c4fd1369174627885230ba1163611b82391855010665e804119d90ebe2c68e5e808301043f186c6808301041d780a90d222fda020c3af008233ac0548722875f335c3638041075e027c752824b002a2c3c66543af99ae005402083af1c1231b430b840d109636f21d7c3af002a332c30bc3d7009600c443d90351df23dbca1283cd0d520fac1f983b5076614c42b48ea320ea10dc33d8f2705e20ce405d43af802a1b4c018840d0dc2012c1eb951907d60fb478f83cd0ada0f241d78c2f047224344c281071fda34241fc86168dc3005462593d71b411b4e0188e0718d6012c1eb86d310f63be47b783cd1c920fac82088628da72d345a78caf070a43443cc87910fbe21ac73781c91c92107478f858929f20fe478546c799ae1b1c02086d30dc11c8e10d872311a91b4e64d86d3006a02b4365808d0296231c094953917251c8e8ee81e717591c0e0258ebb27ce1bde0db952a8da70ff436980b107ae460499f95190d2e21ec1258437130a1b7c22446d387fa1b4ca8c851307fa46041eb89b50a4612dc7aa46e18d8e335c00a80411c0e1b845ee8d7f248a2834a7e46e180a20ff48c083d71fde012c5a8951910f63be421b83d11ede3a8c8b446c799da335c3708041015e1bdc38185130d8d1c0e6bf92c917391b1e11c88dd0492103436346f7983a31aca9c8b668dc3335c37086d30ddb0f5c055850307f215ec43e46e181561b4c35cc03100960f5c829925b1edd169611c81e7237d0f6605588fc875f079c2a285a5105e3b9a043cebb24fd010665e8ced19ae00541ec80410d723f0404383d52986397c928853d089a1b841d78dc11eba39421d7c51f075d021e7e08b2b1c1a2cb45e2803b14da021c70546b999ae0f6402086ed01521bb400a86b90ded0ebe1fc83af1fa60e6ca0483b08def312c5e286f384725112376c01507f225848ff853d0dda42248eb8fd318e2218c72846ed9896368411c8b528dd30ff404f86b287b30f643f180408dc328145d6916517c111361ea8583083a39a42be43d999ae0f6422680150dba3822226c44d07b21b761ea92f88d8f3bb481580271759113666b83d9002a37f45e28c4b2aa23dd21ecccd707b231b471a80151c12475c726840b2a9e11346de43d999ae0f6436e46bf880a0774137823910c614f42e2856d269e219c4368fb10f4e3b5a1ecd54f23ae0f6420686bf185e36d46df82390a0a09bc4a446bf8d7e09bc3638f0d21a2218c20287990a7a077443594190b891b1e11b840d070a10a452780948d7f) (ReplayFast.packedGroup 6 0x30d407f91d70b5a10a461980bb103a173c7e789eb07c64dca043d50b010d039e18480ff23ae064c27c83d7081210a441287df01ce05ac06f89b502f61acc1ac83eb20de07320b5c3d72a5626d40ee829104de31ec28f8c6681cf0f5c2048429103a475c24d840f136a05cc0bd816b117e1acc07385c307da0cbc080440f88fa1024214881d104a1f7c40f83d72a56414c45881dd052209a44da816d240a47e42e6895d026e48a460843d987d60f320c9c409002a0f640c984f905c33bb4653419382b20b8400a8a87150a064c66942e1881213e4214881f2056001c11c8fb101060054664849305c247e21ecc40907ae0c2427c8eed01fe0ef68eb86bf19650c26aa78616812302441848b5717d602bc7d643898a022b7a184c013012202bc11c88dd0082102418484f91dda09245ba42e589e60b92196c545262a3a4a10cc4f91dd904162f08ef4812302445ff8041002602442048105170d0246009804104320cb400a8bf10dba086c04880a911a90cb6204830909f20c8e7768b74863700545f8430988120412112c46d135d08660098041044a147c27c8218844b004c020822509de0c245fa84ef06122d5c05488a108fa1024277842910421e2440f839b049202a446e88ed0fe217b42f7828f123207cc02c88d51d724872184c4090852207c7d882391e6e2df42048429103e3ec411c808324c6001c79b810d23f22dc4170c5cd24d10896009804105c208945fa42e18812109c40f8fb104723cdc5be822589e60866054891083b713e44da4091a9fa02420ebc04b086e10cc4a7802283ab02ac35941d182962302061c51f02420e6c05d922725c2062a01ec3eb2301004e66d80130186204c009803d03a1067e0f78027033e3dd20e8c0650d3d07061928ffe8027030c3f18013007a175a0dac63708b60184919403d802600f40d6c61701fd05e604f830a81ff0f5c02580312a320fac1e68f1f1df2075407f843300c249fa07fce5908b900f60618a51008200f402f80ff198e113c032898681ff092401e4077889e01dc4a189c31d4211c421e406584722fca02fc03103b500f601e80130082017c023806519b2174465440bb8a3e1c348d440478062116c2308ef90cca0b84178804722da1b0c10c897519b1017e01e80310186004c1d5806108b60104032805f0176489c71740bba44e37ec6d9844f03ce25b202fc04100c2116c07f92eb0d161b0c18d856b05c22fcc66380610b1a0764441853d00be498c7f0879901762184197811327a617ea07fcbf300820764663853d0b1a498c23787990f2211f443088170bf61b9c2078cdf07361dd43b684ef2a450196036806481a737d403bc44f1286274c23989c280cb220c66340618cca54da01ec0310026010401e80611e32010400980c3007a0184032856900622fcc49e823919b251fc2df80ff0492075c0bc896312f20a344bd40658aae00c403b80d3003e0e240e892eb1565018601891d300c206cc0d6838900ca08e44c24065a226311a01ec031002600f493f887d00ca06d4970920b19b106d631b8077009206d4a968592836b01044dc81b480cb004c01891d3008200f4030d27f0c6e21f40da88572a5a3b7201ec013008200f433a86630a62116c0308065127a0742032c01300c2089401e867508b614c429e80310186010403b81d100723a8403283f90a3e07041d9422598b230ac0f3896883830fe42c681d924c61e643c888611cde17ec84886e726be33640e08d1a80cb14c4a96806483a351fc0dad1131be90196018853d26b60ecc1f58cc717e6076443192630f2239bc8d28cdc80c300f42988535002619c49ad8031018606d41fc81d101be01840348e8300ca47b4175959f07ee10843188fd30e6d074601881b507f20ecc00991d3007a19d422d80c3008207447e991131bf50746256892e836b00f4a9680310186004c8e9803d0cea116c9ad83b30a7a16340da81d117e61b9c0ec8688807b004c338935b0062030c81e856b22120fac1fc86650d321a2c22d81d1061208942c780ff007a49bc0bc817b0eea1cda184c0d3044b51fc66c41d187d6074411281dd00c201a48f686330b5e2fca112c92f07d614841cd876d06460d44112958c82830504196810081a740ec76e8f228187325c00980d301860c24966821b0396038c1ec892a8613010406180ad077906be75d86f68187034c01a83fd0026010418494e100960f5c99f9181161e19ac06185a115aa21ec1258191086e03a40e140c387fa4cfc1eb804b006a1b7c2e481af0366008ca958ef9135650947b780c28b43148c27e85a086170ff48c0933f1d4a4004185854c8ba3151491743bd8a460ef448845c9a41e0f040a5895886130c2466345a18c3253cc232c14b12bd034e06984648b3b036c45c4465815e038c45c83d9192d034e069846507ae0fe443e918101561ae42a6446581a60f5c0208523136a0ef627e84f11ad50d668c083eb00620f5c1db900111ba542c185c1b302d1034e009830b002601040698bf30c6e336466381c18062103c22789af12120eac03689cf12da16842ce89d3077a274497588090a723ec40e081d924c5034e1ac80310026010405580d3183244ec62340d3847248f448280d31212119c23288b925e22472069c45b0cca19d4069856a86f346dc86140d3a922118417080d30d8606bc4c584731259)) (q (ReplayFast.packedGroup 6 0x11e020802d040a011c31f84b702e22ffa023c2050636011a17fc01518a1011e1028041005a317c02382cb8c7e05c425b404798ae00b462e8c39219631646238573089e0d0c61581e706f214f402389d1044225b2102c041005a17a41af8ae5040a0b2c662851f0e121dac33984470bb242142a98e271d2210840b8863e859717a41fd8031219600b423b83d723024204025863f062205c482882cb1c963944a978dc08597126c20484f91dda26d44cc89bd096a0bfc16589be88ef005401687f3199600542a0420586be0104865802d0ad612dc23b8205196e525466142059bda377c1028dcc8ad700542b584b7199515ae00a8409096e150627c8eed082b0d0c653435f9972335c02085410bfa0fec865802d082a0d7c99f90810c7e422429e81d90ad605c46d9826f046a079c31482910016412c3ee4171a1120fec865851f0e1243140ba817110ea54aa2b5ce2f195e147c38490c5046a09bc9af8107138234a21afc54106be01046638e8d0bf90d7e02090cb005a2cdc7178b390a3e1c2433985d9088a4214892848d06bd150665c80410a7f432c25b802d0a6b119466e44b787f600c486583d723024cfc2b1845f83ae1122178c2f108bd12b62278637135d11c600a8cd288cb33647468cc6884b384c6d3952f1c31076e6238e8d18b105b65a18082808301040098cc08177376400a8dce808302ec2568013008205b465c8035084a04c40ed80ad011a052c07188b501b62dda0edc13109f20ff422e9181267e14f42328efb03b608cc8eb847088cb046425b8464884b13e42048035054a14fc056842510aa023429a881c8a7f2b3c058803507fa460499f9089088a111c29e8f7b1aba49e4757881d04663bec9078535820e226463e41dba22e03fa0b6c16d095a010400980bb0a6a148c36783d703b514d600a80b1012612fa0b6c4ad0176004c0208d5302da374a281c09308c912b63f180ba843300546c840bb8176004c10c80af1926038c2ce8b7686130f5447b42198082004c25680bb08ba0a9410c83d70a46076a062c10f0a02102499493710a8217bc18440bb80262fbc05d8013198a140c05480c48a0702ec2568041002632ec279840916ee009c90c8eef103a08ec737946d0076329491b9423190102ee02084ad002602ec66244f7802a30da05dc2a509ee489c05d868d07361c3485581210a3e0fe47eb935f25c23bca043d05300960f5c01891d70d660fac04383cc89ef117465d83d7035a475c23e9217103a330c458920483f708ec0fd44ad802632e210cc3f92302086499f80ab0a9911c67578cc287a31aa41e8445d802a32da21bd1d7187d0ebe3ef886b1cde0722181d39b041901a61818f2a80bb061c0c2893d00ba39b4034858486171c1433d4303926e44aa0c9c50103250b067e08bf284d7539c8124193a2d610b20b9cc9f233a2fea0b6c4f70262024c0a5852312bd03f61608e5681233ebc8a64089989e212c6d1401381220224009809f802a333a048c0890082004c07e80910616027c56d83d702024b52048c0fd01122a84009804102da02441ea925103260f5472f83fd24a2111408f8173142216e45f34173889a0f5427c89b5085a147c40e8e6f04d5024607e816d0112004c0208091170605cc6784091823e0ff427c830317ce147c7aa8090860710b4410878907fa047c908921a82db03f40448013008205b427c83d524a22e0c22684090c0233d2135d0251ca905b60448041002605b429184f904d62f9435a8d868123086c048896e84d72e0c0b9d539193d05b60098089008203f427c842d104a1f7c0b988130436024421b896f02ee05ec0b6817f1df624ac4ab896504660a441358e3b17ca110c657426b86ba0c0c05e88a509f210b44108789104a1df41d7843f075625cc22e8a0b141e2f5c5d7937303e609bc135853f0d92175222ecce5088632c21d7d24b12d614f45c181ef0b5211cc02c4173936a23f40bb8efb04660ebc409809081fb022407e83f902e6422422e86b301563f4c67b421987f2460422283d71fde1a5c844841d13ba3dea07ec01301fa140a080c4f30a0235e207ec17308ba475c0098089008208646328c7909e610b4137881d10e639bc6079135024e0cbc089810101fa0fc477c81cc8433553c2048471043236da238c40909e611be7768cb088bb06b40b9c6dd002602240b9443d98424c8c5b544378436024446a417397f62e0c073d2c919e10246a7e921517c902260488adb02e60244009804101ce3c3c05885230d96005466490df103e20c445993732a36041c04486470bde2622207c65f0cd905ce0488035259e02441fe8173267e14f4185809f07ae004c020840f2a92475c96a84f30a02352c6bd8ad722c9103e0488173006a0ff48c083d703ae556a1f1c01519910f662f5937286b3204c5064309800e4dca0c9c0ad10aa12dc9e1417381ce05cc0488041006a02b404683c10296231a0b9c0130d9e039e3f18091802605cc18d809101ce004c05586b90dd905ce07380130082102400a819302e602c428082e082e7064c11c80e70122012c1eb80ab20a605a41ac854d02e5064e00980e7008210240c980b10a02561c81541938472039c048804b07ae02ac876900106b223740d981739d760f6499f416b83ce1514a9a40e78082004c04880e703260c6a073c19308120c2427c80e7046e) (ReplayFast.packedGroup 6 0x1ac023873d03ea07ec652420581a601ac27b80d300d60864069806b008e1cf40fa81fa81a732e4035c04700d60ef406983f9054e0f5c844933f23021a5c2228351046e28bc51881212a323dec7eb851b04090d4602583d700620fe48c08311088a4cfc29e9089206a54648eb86b3081a14442148eaf103e298c3b28fdb0bf61b9c0ba812106a10a9e1de806b093e119a0dad051036a0a9a256c4ad0765127e06983bd00d6011c04dc0150a22026c1ed842d189a20943be85068137144400a8a41147a08dc1fc803110fa0ecc29e8697088a3abc6288f831ef210346258429103e209440e87650efa39bc40b81210bf617d4283809b0dce0f9c6268c050afe3f6c09b8e2706624df437240d3877a01ac02380d3185a1bbc23383d7081a46b4412886b093e475c61982050daa106c28cc56d2521127e39e8caf0d6226f497b89be88cf005461440d3877a01ac0238467046e034c20685110852207c41287650fbe21ac3be850718c6475c633826f093e4eba283c1e70d6215142d440d387ae034a233c237077a01ac023846707b608dc00a8c49189a3d142a29049103d119e1de806b008e109600a80d318910ef603580470bfe10941fc845b07ae0ef4a8c4425808e01ac11c85ff08ce012c1eb8425081a1444214914d04d209bc6dc8f6f23ae10742f1863501fe13644da442588ce0f5c023842500d5119e023806b0bfe116e00a8ca6884b08e4069c40d058d01ae2a083db0062011c39e8507084a4144069806b08b63f8c657445b808e15041ed80d300de1cf429f8cd881a715041ed8031008e141c1eb84250242034c28c8ca881a71cf482883f9247a01849a2845b01a61ac44a589c908ce274a069c0d31c4514661ed80310e7a41441d58cd90d6215144f144258e7a36a470e86b10a321704212435186620d422a0c507008e16340188bf319aa0fe443e83b319522a2c54781d90a7a1a5c222854110c63dfc66e94eb11fa335c0bd84fb1369150601883f90766111443e86970a7a2a3c545926310c61e643c88cdd10c239bc4d48f7924be335c090809b190a424400580391e0e1f1229fc6b10a31141e023858d1952141c2a083db19b2079c358853e8a83078c5f9453f8a8a16a442890468a33079c2e88ea112ed11be28381e2861f00c418741e38dde00ac8688f110f321e5c1f388611066128c0f19046851f08cc0de89bd13aa0a3c48e442580da24721afcbfb081a1444237428f80da05fc4bb828f13490b2e1378596840b51846178c3309fe09bc2cb842882ef144435887591e7505be1248121091e4f44197843124d21c4c2f2816f1dc1026e247809b1e5505662b295848137049c197809b04d23a6a03ac95502ee275a023ca5102b2011c03a802d040a331400a90cb07f60b2c6298c7b08360f5c78f933f04de3a8c4ca42cb87f600542f48ae50596012c20d933f06c244fc2a390b68597432c1a18424840b056403a802d0596117403a802d0596011c0ac8075002a1474102835f0a0a4da4624435fa196313448889b500da25bc1a181e7185108160ac8075005a005405991c1103e3ec48688414816700546684075816633040598159008e2fbc662845d08362a04025836106be0f5c1e684591e3e4c3c96e8217252a00c45408cc3197e2b4c03a8ca48167056402380b31542027c67b841b07ae012c78f930f06c20d7c96e92df0a3233d203ac023273601d456140b382b2011c059831b17fe106c1eb930f25ba15ac29f841b1e3e4b7c025949d07ae1464025841b06c2081463340b382b202cc023453f87ae0de628e92fa81670de4238841b07ae4c3c059853f0b0233e229fcf3919d102ce2068239016614142148cf904de4532059c47108360f5c02583cd08ae3c7c1b085890a0a0e145568cb50322092405943798a7e15041bc42178b0e085c736952a86f3012c20d836107ae00c42b58581154e0de22c0c23908750de61bc8ce68ad7012c20d836100623c4c1af45418096106c1b0851d081a08e4282838508522624a4e914d06be09bc1248cb28a7f005429f854083932ca40e44541847233241fc8541087633422a0c41f0d4114fe28e8239002a14141c289890492329a28cc26f132903ce08680f30006146223bc505122110ee1378a26839307247014421879a4a5421d415994a232e40ac804726d214fc0ac4391aa5e36720acc1591971061e1cd851d266a050c0c393e300d601d21afc51d07ae0d7c0278e6d261e0e020acc15917e50de61fc858b07650d7e8eb8729009614741eb952b1ede013c49f84590721056666f815919b508161fc858b230105660238159040a0d7c025841b06c22a2c66a858b244d061e0a18113030d0d7e1af810d280a32121afc39b04721474041879910c221ac66e92011cee222a187c5b323a50816102839b0a3a066c70f835f1be10b5e3c88e6f0f3221ac3ef82d6840b501410242d79bf22c7c59181c882b30564023839b200a1c3466a4159808e1ca428e815923ae0e6c1879005127e1c1c49e952a82b34024394851d06f237dc695810d05ae08cc11a8daf0062178c1cd815903223d6449f81be86f3331c15bc23920120adc16bc7290a3a104c0b68083024e1e4416b886486bf09bc2e780431cae4a5c3cf87190eca16043b84205990a33746638cdb09060e9407e4047808242340234171997a330c65f9495196d))) (q (q (ReplayFast.packedGroup 6 0x5461b93e11b21037e1eb8031008e022c3288653041e54ac06f803d0d5216ac10b933f076e0fac1f681cd25ba3aea01ec3d700963c7ca1286770079098e20d911e84330c3c3b7420f8b6216dc78f83eb267d07261eb804b1ede107422c930f25ba0722102c01518a61094627406b80d6385a0ffc02d03b501760c8802f01163ea43c082490c4a01720fcc40924a9076e1ff87090a3e022c131936925023f4c0a89077091a122c9ba876f0d4a155202ec2810506048428f870d07361dbc1ab86a50d1e1b0402e41c9809610741b0802f060506de8ed90b080cb2bc45778da300ca369202fc58d00be316a0c7c0151c0a367c2708eec82f3103490b847d1f9e20720bace0124c61e44737879910d61f7c59381c91c01034e11c8065010101de9da8ef9031d01c632b802d0ca901963cc83af0f21017e2c682351b5d011e032805f005a011c39e90cb210218fc0bc84b72112034c9b0871507f61cf40ba82dc80cb019422e8cb900cb017c1a1805f005a011c03b908d1d8e00541fd90cb00ca06dc1378071185231249b281e70d6220943ef877d052216a42ee8ee480e309bc00a8f1d00e2367a0dbc0151bfe31342638cae80cb00540328c5080ef017c1a1807682f7432c232407780be4234865807703b6432c03b817b02ff0e446fa417b9cae1e7c7d8841080ef0fec0168c5d1c5a36c434081e71e3a09a42ee825105f501c600a84c7194d01966d284c71c05017e02f8cc1008e017c038807700c9034e1eb82a680ef05e439e83d706be08141de40758a1613fc71a407180be00c4023873d00ca01c47e0807512c2414403b873d002a313c70785110d623ceca93828f13aa4534036817f12ee0a344d2407580e23f04023806500be005462785ff1b4501c65288071008e019402f873d06a201d203bc91d002a1ac470740758a221cf400a8c4f1c02383c20691ad0d62207c1478fb1229a408413484d31a4101c6528804700ca017c035c015189e368c2638e0080cb336c02fc06b06b601ac01880470e7a01941fc89611fce414402f8a8100e20f5c844933f2302155c2228075024207d4261817502f6145ca958ec50366054203ac3f923024cfc1eb804b20a640042a681ff1ede1aac75d91c31cd901c6038805f08b901c665c805f80ee011c02f86e700ca00c439e806b12c241441fc81211de201c403a84b908a228043b34077808e017c373806500621cf4035896120a20fe403b405f80ca0fe4069805f21124cfc8c092470a99017e069805f008e0194018873d00d625848288249036a005448e86b11899034e02f804700ca01ac0db80d283eb1c0495f859f0d5250920dbc9610779034e00a80310e7a2584828840d0a2210a440f80d3189a1ac4124830481a71d9401882390bf614f443e806d1e31017e02f804700ca01ac39e896100624144069891c80bf011c03280310e7a01ac4b0905107f2017c373807782423bc4038807502fe145c3f4824902a101d639e84c3214a0dac24c40718dce1cf4277874b0e9e1d0426189a506d627a202fc06500d625841de804700ca00c439e806b12c24144038804700d601944b08031036e01d428d817b03ea12d491e853d03f2315c02f807683f308e42fd885d100e101a0fac73d041d01d6018873d12c241444ea807503f106de023806500621cf4035896120a206dc038cdf5188e1ac411c8070836f04844b083f909f601d45218a4518b2315c74693451f06317203ac96100ea034e3588cd880eb08e4018873d12c24144038c249131501960358031008e1cf4032835100ea01c406986ef06fa2472069c0470e7a01ac03a891f01a606dc80040d3808e1cf4018806b06a201d4038806501a6005448e86b11b9901d603280470e7a034c0fa806b06a2005403a86ef06fa37241eb839e80eb034c03280470e7a01ac1a883bd002a1cf40fa807481a732e4032c06b008e1cf4032835101a61bbc00a83bd04310a9e4a082a6877b0f5c025861710f6501420d8a06873f26d44de817b054f0c3ca954219989208e4513826904de3ea470140d380d6034c10c804681a7011c39e806b01a60e7a0dbc3d700960a9c8c0927f07d615a40db83cd0e2e3be49f386db25f90a9e34980e90e2d034e06982a6873f019400a80470e7a01ac288807486a30f6c1024305851e262a03ac0d313ae01d4290940509250a9e1eb89be84331cf4069891e80e325048548ea71d4201c2107c78104921b144c689e7047207e2032c04700d61cf4069804700ca01aa102c20f0ac24d0c2e590a90cf243d2032c73d03221e0412480650dde315411c821907b6081210cc73d0d8a3bfc70e42058062083c2b0944c80cb0924032898c836b08e446e40d39402034c32f871681a706441248a7314021c5c3328663059d01ae528804700d6034c1028219036a103402583d700620fe48c08311088a4cfc34b853d2112144451c8a810852207c3b295191ef61acc6218eaf283e08cc37381211fae05d49bf41b58a220fe4018873d186e0a9c28d8c3d073e12b41ed81b5187d0a9e018873d136a0f6c61f90512931081602380d300d61cf410281f5043230ec20686ef184e0f5c0188429103e209441887650efa0a9c119835123ae310ca53853d076e3fbc21f9203060a128a1a8cc2707ae30fca8c86b10a8a0fac28c85a2854f1bbc42f85fb1886151421b421981a6) (ReplayFast.packedGroup 6 0x3d9493580f9004601340fe8f1682e311f4aaa4147a3f2207a07fcacb07ea48a207ec2470355037e8e28fb1103e1e64430854524be45f2060c26901dd02eeaa88822813708eca22406baaa23cda02fc0710a4a093a023c6410081002e023808b14a2002c86583db01be01741fc896110fa157c2a785b500ca194c02f80bb008e002c06f805d2196022c1fc83db10fa157c2a785b500ca194c65c805f81160fe41ed887d0a9e00c41d9844500d6157c2da806512c204848658a5100be103400a80c105c2313c614809b18a5030600a84ef0a222cbc7eb406b82421224778851b083e3cc495f405f87b600c41fc83b3088a21f42a7855f0116017c592806a80bf0f6c01883f90766111443e854f0abe2944045805f148a01ae71392bf00d5017e02f90cb19b5017e865896114a2017c1ed887d0a7a0764040879910c217d42e685fb0dce1e4473780431cea44f4134812701822cd48489229157503061ed803107f20ecc222887d0a9e157c0458e2700d719ec7a683310c3a269a032c39b0e1a3f4c28f876f0d4e389a02ec00b01be294402e806509ee30e2032c00b00623bac02e800b01be294403280c100d60a02060c06500ba051c005406b8016019402e80df008e1904528840d0e7a432c28280150852196c51d8c4f185208dc04a406580ba29445f9405d80ca017400580df08b9019665c805d801600c477580c1002a002c8658a5100ba037c02393df00d6194c0c3849301060194015935102e901ae00580df0182005486593df14a20f6c023864100d6005407e8d9f0bfe381207ec015081a0b1c2828eed1b4d030600580df006203f46f88eeb0016432c06f8df704720f6c0238d9d018219042378dfa81fb002c0188eeb08221e447378e5719ba10443cb883300ba3354023800b0c82432c66d940502f1017600580311dd6002c06f8a5101fa03fc27b80ff0016432c52880fd01be017400a817081ff002c06f805d0fe603f40bd845c81fb002c06f805d2196294407f8c3918b6311c62a8c5718ba0e9423e80fc81ff002c865805d01be03fc6e38dd91b26374c6ed8dd50b9e00ac11d930d240d03fe00590cb00ba037c06084110f22098466e40c19bee367416b90d080bb002c06f8a5100ba03fc0bf80c1186d05fe07f805d008e002c320814781be0f6c8658a51028d03fe00580df00ba10348658a51008e190407f80bb842e02ea02eca5117e6011c005864101be0f6c86585991972294402f805d08220a443cb8cd51066336c0bcccdf2b0a32120b8cc4b1892313c0bc8c50828f00546278c29046e081207fc18f028e005428584f31c1901766d68df71be237cc6fd84f503c5002e023808b00e20e6c00583f902421c347e9805d03fe066a02ec00b008e01c41538650801701740058a51063612dc0238a51001601740b880710636022c32881c901fd05c60b884b7035905c6528805d0636002a02ec00b008e01c402e865102fe076c9b4818d02e1076e023817f00ba194400584b708b9073e282860c82ff011c038805d0ca21c2c1fd839b011605fc09081db1fa6066e1288ab513460ba41ab417f808e017432884b70016011c02e865106860054528840d028e18f4282843b046a367a0bdc015028e13e44258da080bb05ec1de804700e205ec02e817f08ba002a0bfc17b077a002c016817b14a2391c00a8493081a2434667417b808e01c401682a701fe05ec005801525ca373207fc04b083a0d8407f417b8016005401693df02f61034282814682f72d4c6cf4147802a0b82005c04700e2294412c800b188e06340bd800b14a20964623804700e2291401683bd01ff107478f85890c3e0f5c0258f6f073600c404580ff29f2147422b83ed2b263c841c08267210e0c7c106400b84b2011c038800b1b8e06340a3817b82fe19420a3c00b008e01c412c8dc7011600b40a381c902f506361fc90891fa505ee12c81ad1b8d051e12c800b1b8e107478f8589008e187c0168dd91bae01c46c980ff29f208ec28e90090336564c8af8d131ba6049c1f080f280170964023800b0ca2051c840817b1bf1051e0238071001619441fd81471fa6422429a4147808e002c3288259096e051a0bfd56707ae00c42ee825120ba117a0a3c17f1bf1002e0058259008e178c74b86270c423c7c663400b808e01c4153818d051a107c02380710e5214740168259073600c4045800b15ee08c46ce400b831a0a3416e85e3083e011c0388729201214740168259073600c40458f1d04d215d449d81cf028e002c6f8804b07ae3dbc2c4820d08ae3c8410c400b824e00b4528805f00160f848af8cda839f1ca428e803110ca564c27384912a3203340e7916c801743443c88e6f01e6025c695800b0b490b7620f804700e21ca428e802d04b20e6c018808b1bea2ce4118c04b07ae3dbca8c8f1f08ae0fb42c483811e420864106418d805a09640238071099203fc6fa8d9d054e37dc8af85cd005637c478e85a504d2002c0c693bd04620cbc68d425994a22fcc65c83bb0a6a011c0388259054f0fe456c4259808e01c412c8cd7054e335215bc12727910a9e01682b719b50a36016828c84b30a9c723825919090a9e148804308221e44737909119090a4620887911cde44f473a812704d20a3e2f19228851b38947118e1b0d0636aa141c13701e50a0600a8c4881bf432c8eb80de842f)) (q (ReplayFast.packedGroup 6 0x35c7d8886b1cde0ab4a7b8ff727da025c3278107024e02f40c2813d0a3a1ed454b8778830f173c2059311195e09540c3810d29ee1e447378fff1e120c94ad44187804e173c20593272586209440e882110d639bc3c493ed031904e601d80270b9e17a41cb81530816182427993bd26e6485c02d9371103e209440e8821046608ec083876510d639bc3c493ed1e12025c134827104e6049c09c81870e7a063418092872a8207740f880d7287e06143b1818f251a29aa0c7c3a7075245543df88ad0e3a19720c6cf0904d232bc2698ac123c5061e264849b0c9e14840c6414782be04ec0a382a5093604ec0a083d50b9e102c0c78187034a30bc0d58c34834b102c2e7813b07aa061c121839702a600a40d69405035600a401d8a6914ca304c9e791cd251655040d288a8835b00ec63891cd25161934a294187807613249b99217103a39bc04b8099024e09a407f81870c9a22c20d2c27103d2036475b418f8076102c28586ef10be4d94119881f103a20c43b28e6f294e025c04c853d024e09a480680ff087e128c2418c0100520694945414787aa126c1528141028d05e624e9204828f16649888147099205e40c781ab8c9a0de20c7cb0b16120e8c43b94f682f300ec01385cf0816114c0bc9365021a209440e882110d639bc3c493ed1e12025c8f18269024e03fc55841478b9e32b424d9373028e22c40bbc64d0a41057e0af817717f245ec5fd834317d905de013839702a6102c24d803b02ee109c14e917b2516550440f881d046608f40ee81e103e2035c7d88e6f0f9a53dc7fb8f09012e1ecc083826904e6049c05e813d055a061428284c908fa148417e864b153e53720bbc40b19e24c9c40f881d1f6239bca7b8f0904d203bc645415f8276126c152817317f60a9424d814102e60f54205815f02ee063c0d58505004e4dc40868d470c9a14744da41ab8076009c0a9840b0a164d949b8881d021a32c47378ac9158a3c2404b827104e64a1caa081e901b21f9a0afc03b004e0e5c24d84c909e6485c9b8805b103a041c1198e6f1e12025c1348127250e55040ee80d72882057a0c7c55d1a7505de24d8173280a33b20b9c64907aa0feca558b050ab60974207801728aa545485f413b827605cc2058177016245f440e8e6f002a173c01d918902e2025c91b812704d2063c00a8b451905063e6028c4b092a2b2a0bbc1770bd2126c1ee831b01461f5418e8e5e82ef00540bb803b00520054816932704864a2c8e6881f03ba09a43b29441034a314a0bbcfa7205a30a20b9c40b004e46bc05894f5103e20747d88e6f29ee0054205803b1e12025c134812701fe320a0aec0d901ba4bb413882731cf904ee00a815d07ba027c850813a82bb423c04f413b994e45ec66640f99a3e45ec68140bba3a232ba03cc02702e501ae07c817700d62a945fe815301763e9c67980270076103477389cd00f22074943954109e611f473781e103e2036417e809702763f120a0cfab07de15442b0820b07aa171c9a183eb04aa0afc42080e9079a1a6c7c940bb831e009c01d840d0a0a4c9c7779253103a208406c80dd1cde1e2478480971e5a0d9405d8b0723c502ee0ef82750fa62aa43bc406b854a00b40a091d100d6027c08280bb00764c9c41087891d2632c205dc02d264e207c7d894f7220234fa035d1d10282009c00a803b02ee0a940c780bb02ba01ac56881ac82bb009c00a81ab0c86009c1cb93f5285102ee08280bb195d04160ae8104835b08ec6d09101277a340a0d5ccaf1c2608ec229418f804e00ec20681531dce45ec4e68079103a4a2c279847d1cde07840f882fd012e04e41b282750fa629dc3bc4079804e00ec2068ee7139a207c40e954125163ec473781e129ee025c1b280bd00f1050607c8141002a0a948e8818f17e22fe4082c41d07aa2774082418fa2f62fb20c6c4f311664dca0a3c4f3242e22bc0a3418798e24824609414181f20a940c391d1031a05040aec643083e0f542be858313ba116422b85e10c5e3b6439782031fb617120a0c015147628fc4698c288173050c24a93351e6a057405c900b04aa12540a087872669041632183d50e5604120bcc50b0dde0f7a0bbc0f902ee05e40c78f5f005a00ec2068f9f00524744618417781f205dc650818f9ebe2ff20bbc0f902ee02c47af801523a254f4614417781f2029c206818f1ebe05dc8e893f1004e14cc6574177804e00ec2068ee7139a0a74943881f103a5504134823303ba07c40f08fb11cde0abc15594f7012e19141bd8365017a09d43e987d70f6e04f4282817708fa0bf45748778831f126c152818f145606ac60f86430e5614a423b41aba2f6474460a418f8076103424d82a50a1a061c8e8818f1f3e00a46578a310e5630d20c7c73d0a522444321818d94a6295c4698cae830f45ec0bfd1d117d905de377817681f340b407c82a5231232848c480b102ea32748c4917b02f747446484179994200b464f40f99e9600546418c7d01f2323c9f8827b1ed654f465740f9a2f627341348c7f01f217347f5417587aa397c2a7925107fa15f422688390b3d03ee1228f951f3603ec7a640f9802a320c01d840d07fa46c4083825718fa143424d8efd139a4414aaf8821104e09a409387890f8249d406d8e81000e01641bd918303ba0ab423d8c8f19121074322861d1b1d00ce12280330322) (q (ReplayFast.packedGroup 6 0xe5c09081c509de066c2614203838e318427f8c688197090c1018027040e08341098f2b22564a3c1b980cb029d084e71a82c91af10836121839719ca2a8c3894207865e090c0fc83fb14ce423c2ee9333166608bc010801b032e41740d5807326e2041c830820705ea4252101cbfb0486299c060908f0356080a105c42d103a20847378789040a31ac40d8c2e840b0f04809420383fa071a0d0c64b034107fe6988c1d09fe30920fec38918c107a627c8cec83c713e463641dba12e00847dd41c989f23c320e3cc63185a00ec0e341c5885a20843c48bf9028300ec7498bec809b01340a08b768383010439e8523061a12641a4834b1df506fe06d8c92834b0fec2ee8251295e469c89f87da828301340a081a5035b02b49d041a5809a1f8c0a0418f9a2e45ec1a18d0082e71034279847d02e5063647b84d90c7105060a08bef1dce207c7d894f7190105ce52a81579cde205c04c84d104d24eaa0a0cbef004e103401d93fd084e08cc40e88271eae39bc7fb80990277041c0ab413980820714488410380f237948bd8d9680f300dc7618567049a06444fc81be809b013403c80fa80d739bc03540fb802a2de203cc04d00f103be7d887ad273a467203cc10300f102e61fe80fa80f30a9403c81390172029c09d8b85020a03bc206910104f64744a138243032a087432283a10852063440f802b10622e2c5cc8fa3176503be88080ee82772db45ad9149027502e6152807902722d5c5c2841d1706050405c8fd123a22b445c58bb3264e3e14ac240b981723f445ba4141970605040828bdd23a24f5c5d64141a42e207c40e8fb128da471488091d1171504ee8808b58827300b45c2407980f2040e8168b4516e645245b840ef974245245cb406b826201ac0b84079854a2d5c03c80ef0272040c24d80ef00f2029c09c8b89024a04ea09cc49b02720504205817316e904e609c8505081610a440e8e6f17062e045b98ad3235e2dd42698001207d05ce01591af16e503be03c940501de040e282840b031a10a4003881d16e24ea45c140efa80a141420580c116ea00ac0c64079893601e40778173031d03be0818079014e03bc0c7cb7f170603145b940ef865e090c0d4860909360fec2ee80ef166608bc97a85251d6a227c48b890f0c1622445bf417782260e5c121832f030e0d3434a817682072f8c0c7810280f3126c0d683d502e6050403c8be3020706945bf407984860e5c0899203065e4a340c38079069a0a6415083150b96512c36681030862006492c83b2835b2dfc23e81ad031e06920d6c113072e1824121832f251a0d3413c8277035606dc0d68b74836f0cbc089926927a20b341f983f50a6e4db408181b1803a0f4a0d6cb8115a62e0a0d5c32f0bba097c59f822f07e210e400f90fa834b102c2799217031a2074003946d240a2e5a0c7c40b07f617740608b33073a10a440e8e6f031a00040158097175a04dc5c5418d8852207c7d894cb16e105de38b85e7036d01e6089839704860cbc0c3834d1d52084c0bb8078827722fc24d864b074252b445e4139883638f2099c40b22f2001c9b8406b9dbe487a026c04d00d501e61a683130315013603c813b054a0634099902d168a096c77d8107205a0f549288e5f0a9e157c1fe8fab087e49242e7803b0c12126c074840f0892167c21a813908360f2c1e693470b56007c026933721d605241c984ed055a1c641349296827304e464d4133854a04ec03c818d205a2d1412d8efb020e40b401d840b026646248be8821239a1e241348c8b01b645ec02c8c7f03ba2b9c7b241338b9e102c0998c7d139a4704134881d03823d920c6c3fd205a096c5a28efb020e063c1ea95471f56397c928855f0a9e10fc01d840b0c12126c64f80e9081e1124891859f086a0634869841b07ee0f2c1e685cd0ada4d1c2d5801f009a4cdc0a482f709da0e4c38c82ad04d248dc88d861a831f40b45a2818f193e4524646418f84b63bec083803507fa126c06085dd02662ccc82e85290272106c50d84910892492c89f82b722090636a9e8dbc82f3361c0afd17b1a9d04e693a90f1005232b2099c62b1921030612385dd006e159c761925d05363fa203cc13b0266029c03c8139018217a42058609093600ec5f5850d22fa20744108e6f0f1202641348243028e0e647c582aa828f14a432789108273009c1218139028e3b9c4e6881f04d23ec426981b0828f102c01391af192104e601385cf0476208c02d8f11113605e43c840c187aa126c28288fd172a23da03cc133014e04ec03c82a501820eec2058609093600ec5fd825d23822074737809904d209cca1d852902721434aaf9149253a236c44f88f7047e1f3c3e6882b0fee0ae4472912d122e1844307890f23060f1423f8455120d04e660f917b06863052060c49b028205cc618953d184101e60998027081601e4213881f103a3ec473781b101823c2203cc1332aa201e2099c15f028e04e4099418782263b2a099c5cf0bd20e5c2058609007647348e08269104a20744358e6f27da025c0938bf922f6061c84893cf0266001c945954103ba035c12182ad0c9e063401b89e51ec62fdc1a092b0831b1cf40a98a2d185e455428e85051155061e07f8be88273009c2e785e9072e054c2058609007604e40c38ee7139a0a749439541103e209440e826904e209cc11981dd03e2) (ReplayFast.packedGroup 6 0x2a44134827101b649d4019854b00b2001c29e842f03e21fb424385f28223470440e8e6f0c76321a068c41b07aa277407c83d501a2054c72f855f08364944071844908ae434c1e5838b0b5626f4112893481a3084c05d40bda4a20ff408c9397254a454c8cb80d1003a490a05dd02d1931026e8e88c7e8033013400c8141013600540168ccf002a511411d91d1194d026e15280bd013600b40138105017649d48e8802d02bd02ee93a8d8681370a94082809b27ae3d7c0bd409b813602ea05ec2a5020a059405e815d083a0fe47a6848f081a00b40ff40bd854a04140b2815d030a4f5c0a980270c1210344e68ee72a824a2c40f881d060e07847d88e6f1fee3fc41b280bd04ea1f4c3e887b123a206c4904811083632bfc5808778830b0a9408293e1017505960b2802d1c764744016917b1b6d05960b291d1004e06149eb8db51dce207473792092202341a0c2ce33195e05e6206818482cb47440b293d7195505960138caf081a08ec7778ad10631050600c831b054a10340828bf9084e20843c491d1028105761fc9574828f1c2432585d281db0e5c10b407388164f62031c3f904ba1c54090806280330134039801901da0c6c013823d040903b614080151c06005407681471c0103b600a80ed1bfe45ec4e68ee71b3e09a440f8fb11fee134c24940ed8b323e9c0ae4019809a01cc0ef80ed054a080c00c83f9004e106c9b082131ca62d5493a858b1b1a4d140b281072ade370a00cd3611ebe00641208165014e2b840dd416584823f9c109848907f2106c7c0851b1e62162c0dd81b1268a059436c81ea80334d841098f5f02f2084c24483f908363e0488f93610a363cc42c59345097a041c8848ff707723ec400c881f0b364e2c185420383be03b411f820301823902101c03b081a03048e08f5f103a35e47379239012e09a4101423f83be08fc127cce322f632aa11fd08f19c906ee7f394c3006e12241fc841b1f0206ec0d841df81da0a940ef823f0432029ca2282331fce530c01b848907f2106c7c081bb03620d84177801d225506c624483f90836162c7c784570362166a0ddc1911cb61b640dd833b05550936798821c847f009c10c80a7047e511411d92751aa108fe109803b0bd2009c11f42198836122428d8f3107f2086211ec51b081a0e5c94d41df81da077c673823d014e00ec2f480271f4e08fe961928b239a08cc0ee8269290d08f601d840d2382473440e82691cde025c101c12703d7106c7f589e507ea3cd42a584570c4613b428e912c83bf03b40f58aa5007610346dc88230f2239bc04b923906ca08ec5a49099018e0c1c0ef80d91f8907ae0f591c113be50f46a541eb881a17a411e8397253607ac101423d8b32057601d80272586277c94591cd2a822bec57c815c843b0fe420d82198b16071e090934481db0a94076840d054a2fd40e38bfd091200ec20d85cf2382473440f881d04d21d947378097024e3cd42a5858b13ca115c89791aa838f2fd415281c7042607142898bea8427106c1ea89dd01f1071e244841b0a362fb4798917b17f203e61ea83f90836162c88f83b30e1e00642cd8fda81db03b420d910717f503b663280c10836423c1fd8a4d038e1444634864b2a0d01ce026807307c60c6c07680151996009c0fc820501f23e9c10c40f9802a009c07c81851b4903e610c859909f20054013927900b62074410823b1cde1e245778af123c503b61f180f901d9081693a80b081db005470480ed1b4245ec2a140f989f200541f180f901da333a07cc31b03f210a440e8e6f247209a4904802700b608cc00a83e3251e348484780f8828f051c0608d9e828f00542964073809a0a940398213028e07e41028cef043a4704a1e8c9a843b0e5c2e780270bd247043cd89df04064a6c412881d1042147c4358e6f0f12193c9f6859929862bfc8f14205807607e410e82052abe3282102c03b004e47043cd91cd103a08cc1348e6f251e081210ec1f9043a0864a6180270f3608c611d8cb2843b08642cc94c30b9e009c8e0879b13be209440e882110d639bc3c493ed14ee478a10cc3970bd208643278203804e1e6c11982028433147c94d4213828e07e41098bf6842f090c3894213884e2074737901324123622106cbf70076557c5f541b7836e0d32101c03b004e4a2c8e6946b2535061627c9570828f2fd401385e903f20614710852108524dc440e81071cde080c0538309028d080e1cb8202830b2fd401d8399004e07e421391cd250e55043cd881f103a09a40ee80d7046608ec7d88e6f055a0aac7fb8097014e041c09381850ed20d4c106920919c1083610684d3190d08361978d0684171aac1e84207864e0ccc223844505a20b8c89294a0819718149b78361218101ce065807303f207fe213881d1cde32349048cec83c738d48c38d34833739bc40e81e3085901ce12181f907f6423c2ee933316661ce40ff80270336029c0398ab50e2a081c277820b020e3ef2105c3fb098613041f889a307562772103d371020e0fec2938ea10986245455789a280e701ccad3937083370fec2ee8b330182090c1cb82070e2a04840a8835706622ad42a985630e2a0fec0cd8ec9098a0b8c8c742079c42009c0fc93710852041c40e8e6f03f21484101c03b1326494a0ffc3fb0bba2ccc84780c10406081c0ff820a840f1c5484780c107f6))))) (q (q (q (ReplayFast.packedGroup 6 0x60c0168019028213cc5f08b6717ba54bc5d64141805a00640a0818f96da0e145d84141805a07e400c818502822d9a0c2c323003105d65728075002e00640ba8b65175600cc1c2417595ca01d400b802d03f2006403a850516ae3bb43d24017805a0064143801702ea060e5b28bab21f24cbc5ec4175805a006400b850502ea0a1c20d81a482eb00644f7838513f5005e1ea841b160a005c1e684570cc2156c1fd85dd0e6903ee827879b0056514200dc5dd07f608bc302801b24b25662057c019050e02bc2918f0f11a101d600c828700ea0d6407d411d8ca21a8c03840fb803203ec08e94fd256a32c208ec075006a4b3c03a803507fa0f5472f8f4101f60064572818502ea00641438183031e3a9477d811d0159063e1199025257239bc0f2881d1b6e485c6de41858abe153c1ea83b315ca106c13189dd1fb6167c72e849107960fdc2b685cd1302060e6e184431c8103ee03a80e780320a1c144407580ea03ec5fd4075803203ec03a80e682df0a1ca7e821b11a903ee03a8019050e00b403c821b29fa02a407d88d50caa05bc9b085dd119a060c11985710756489c193814b05aa23020c1d4fd005a4ae463784f9038905be016803b14da05e207dc03b2592426c657407580320a1c206803b015205bc03a80fb18da066c8128ff1246e10f49048c79024e09a41478c0e81f705bc03a8a5b07762b941098c650a0a09ac63c8443014e30c203acae5030601d40818cf503d209aa03ac18307aa4b1c03a8e4103c639e407d832f1b6e288479e4075804e103403a805b1dda10a49b88233103a041c0868e6f247209a49468d4501f6342a03ac28700ea13cc0098e4d0c82393a0c1c3d515ca106c109944513ba08cc11a92c7030636dc7209421140206442b084eb0afa10cc1674183a58e511411a823307aa106c4ee8ae5004e00ec20691af193e50140c185e30afe15f473c822f08ae08ac1988269059e48dc68595010f3d060e0e78d4482df0a1c01685dd07aa2c142ad94ab07f6006c128816e82f74ae40f28bec82f3319c2218c3282df2ad43029305045e1c441b6912921a60a1205fc41f017d059617281a917a5050690b881d1cde09bc89a88730bb504b600a802d19a1046696380188067141401940cb824e165205fc7290c8218ba026cfe7083a0fe42f181911e9a12342458e272016404200cc01916ee02fc56d804c817f006402680bf005a330422e803b081a032c5f780270f3604b48e640cb854a040c065815d004e00ec206879b084e4a2c8e68233047620748f382691cde4a3c0d3410387f220142be83d5002e1aac1d98f830899032e1fc82a51472309c8bd8c3f0bc20ec47f240bf8282013400c80bf0152032c0818027002a059420680790ca237ac3cd804104661cf435881bd1239040e00a816500f23102065cfe7081a00542f481190ca2010406580270e7a17a432888a1033200ec35e91cd0f364a1c213891d04d208cc40f881d10421a747d88e6f05761e247fb91e3020e246c3168eb508c612e419f822881971cf47f38c3f0d7a3f8a05fc141009a006400a8179196e05bc05480bf081a032c0818027243213e440f881d1dde3ec473782331fee3fc490490af020e049c0c782690e3e3af2065cd9922f637aa05fc3d507f20a946608b050ab652ac00b8ead088e082c86080bf198a009c152851127fa23dc11984b5019505e600c8bee82df2fbc0b78b1b163a234c6cd416f93be32920a0c019081a0134054814082cb530c0228dce82832fbc01384272a82207c40e80d71f6239bc7fb8ff1020e049c0c181be8233530c65b40fb87aa11349a140a78c1216641ea857d0b063eac2b085df08ae23ec47c852b0af2212441e85490cfa19fc343867b11fe23843978f1b2151013600c804d1975006600c80a701f504469b4873a814f029c01a804d00321dfc5be40a78032013415280a702222d5c8e8802d170604140168141081a2e7c65785132ae504465be811923a204420a0cb8327ae2dd2088c02d0bc653ac5c18b7f02222dd209dd3e1195d04660828b6923a200b45b58b5d0a8a103420e83f90bc61a8c7a694eb16de11ec2478b670a2210ac5ac8825103a04dc3be881709aa1c6420e827b0bc61a8c31c8b6f0ada527a053c2a5003201345be80a702322d5c2068b8326c203045b98b7516fe144c015910326e22dc4083848f20c104665c28b8326c2091c5bf81a1243213e45c3881d102e47ac5338b70814f0a9400c804d16fa04640538b57170a05942068b7f16e605040688427026209045b8866f0276505a0b2c165170227cc5698b75048206ea0b2c213298605065bf8b7516e614040fd4119854a2e1410c81410231057e0c8824124d604540b7839709a60cbc17981b6828327cc076411996fe03445b84111805605e2068c137090a13e4206921922f24bbc40e403389f22f4a00cc04d003200cc26680d123a232aa068c029205a49d464c40338032013401984cd07c500ce00c804d006502ee09490ef223100ce01984cd017649d406880c119c903460148caa8067133401981f9205a3c3c211881d1cde326406893231c6d03469cc9279103a39bc9918ce080670a9406884cd006503ae0148cb280671324152902d1932093c673811101d6102c2e791c1104a21ac9f688210f122074737881f0eca0ff48d8803b239a49ec94e8a9519c6) (ReplayFast.packedGroup 6 0x1034023801516f2016400c8287002e17a420e802500e200cc1fc80750a2204b4075804080eb022c019c071004a016400c80a7002e08e402380330a0a14445ed9009144e3ebc07d4071804a016420e8077120201d2012c059083a029c03e8019050e02a400b85e920560094040809107f2240409686a10bc63d340389051091a010448884a109721d9c22840918102005c00c80a7205608e42148eed01222074737800100b2178c8a6809704d2049c91440918032005c0538239103e3ec402c804716e240840488baa8103006400b80a7205600047768059008e0144040808b019627dc0268b988197011caaf8b7e8117057402c4081814e011c5be8019002e08e4023932916e501662068015008e2de402c80a700320a1c08c80170bd204e404083f901961444020808b0ca2194c1ea840510c6077429e85c707623f4a065c11909de0064053811d002d020600c80170472011c019841b080a218c0ee853d0196471404080250a0a3c645d540cb803209bc00b87911f6239bc7e7913508f6032a09cc0590232011c50a8a1309f214145f0821d17b1016608c84ef0032029c00b805900ee01d408ec139020e047209cc3f90b9e08e495286e724023c4442e80012a1d04760538019121a005a08cc019014e005c11c8047085a207c40e8fb11cde02040008e8b170902be3f181ac814f05040238b5680ef011c27c8513173901d602385050a262e6a02ccba3008f006402392c900e9011e0b2801900ea4b2408e814100320a1c0548047002e17a42068427103a39bc02c83f9139a4094106826902322ff420e85e3286624ec026405980ea00640f78017023a0504206842710421e2402c80d7103a39bc412877d0fbe0a1c05480470bd2072403b81390ca201c420e85e3139a285c8fb8269004a049c05381911f224a9c14b837b031206043b186390ada0f242d38473095e23d44678903078e427c1a78022814f05040e48047038901de0a0811d039201d400c81ef002e103421388210f12016406b80a7050e02a402380af0a4605d40b78f3f213e00dc20e81910bc6053c03b88c51dee087c489831711d6056c60e8c1b00764c7c23683c902e5047600c80752592047420d814100320a1c0548075008e05e42f1817b0306022c03887290a3a011c00c8287213e3cfc20689cd084e09a440e86391cde39848fb81271289060e0c194390881060e0a08019050e02a40238ea7123a05043588bfe82f7106c0a08019050e02a40f7804711aa233403887290a3a10344e6842704d2207431c8e6f078a1ddc8fb417980320504a9c8bea823b00640a082870152005c2f480470ca201d40f788d513f2237c2878f3f023a106c0c881790466074c1458ec127b623b41f785e5062e070c72d8457253105e600c801702820a1c05485e9008e1944342416f828200642068427103a39bca9c9025184504760a08019050e02a403a8047002e17a40b786510bc653aca1c814100320a1c0548047043607bc00b85e902de1944038872911ae178c4668575078a233c08e851d11a2139c235812700b21e1473791f6823b011c00c8287002e05bc038873d0bd219443048141043607bc08e88c9046e08e40bad5391829047619488cb068a0cbcad388ba82330a1c08e816e80eb01d40a0804717f103ae3508070814f20843c4881f0f8607bc11b80290659011e03a80a7023203ac023831b025b15f49598102808f01d408c801517e2005c00c80a700ea046420680eb008e10a440f8765103a17a41ea8583083a20142be844d13ba4d0c01c844b256640642f0853d025a055c0b983e713d617d2096cc2f08863182075c11900ea0c6c08c80eb298600640538075025a0724135412d823203aca61812d07aa4d0c21f856100320a1c0548075002e319c0f9889d07b223e2096c119014e01d400c8c6f1e1a09aa075c017003201d408c80eb17da08dc0bd40eb823201d400c8c3301d64ada08cc12d0232103400c842710421e24908845a823300d496783d5014e1f8c00c8287053d029e0ba8183003200541438119015205e40cc841b07aa277447e808b014d05e60c1801900ea3b9c40e8e6f204a2ff208cc18302ea006414380a902f204640ba81830afa201401c858300320a1c054841b07aa01d477385e3103a20847378789205e30b420680990a0a09a40c641198306006414380a902ea01d408c817988360f544ee88fd011603e208cc019023205e20c1c7e3006a05d41ea83fd076a153c20d83b300320a1c056805104c6167c1e585ab11f904b6409812c82eb01d40b2c01517e205063f18019050e06b2096ca710031011e00c8287002e17a478180471c4101d600b86f30031005e00a8075002e2de203ac017013e005c08c812c802f005c03a8b8281cf160c2f08641017e010200bc01701ce0064143956081cf005c0168019050e039ca61807881cf01d400b9361003200b40738b6d176211e45f040e795ca01d400b8019005a0a1c512821b1d8e0944533865516ea1c5400c826f26c20a1c05483ff01ce05044f78b6916b2268c0f381371fa607420a0c4790031039e00c8b671e3a2f7200bc0e7005a0064143801724ae01e200bc02d00ea2b9400c8017028205940c2818302e906160c78018830700b4216881d03f206145ad806b16cd05d65b28385175505065728075002e00b400c828702ea)) (q (ReplayFast.packedGroup 6 0x1441eb804b041610346118c790a8e07dc99395111821016e00b8047000a020c048805b096e35e2048c0470121016e04180a7002e0f5c20d8047000a03a494a84b70816005c6db935b0056144c02d93710466499c67f40e98816005c8658db70056144c9519370814f005c0758047000a12dc6324083808e02440418017008e001425b8c9e8107020c205801707ae012c20d83cd08b23c7c0238005235e00ac05393471e4603a4a39907481d30a4c00b40a787ae3fbc1fd8cb08107011c002801707ae012c20d83cd08ae03ac028820b01060b145fd4087a0ea0b7c4d54083802e0f5c0758fef07f62fea023c01707ae012c105803100ba555c04780a52006400417682eb007a41d472d952d24fd001600281f9008e17a404184bb0852207c418876500be02ac02c8041010e1cf46f18ddd1aaa149438d813112be0ddc4ec40878bd20164020801707ae494421f80871eda37a202fc05f002d021e2f4801707ae397c02c853d294e0102041c01700960f5c0758083010e029c07d8db8814f020c00280871c6e35ec280801701d607ec6334087802e03ac1eb804b01f6021c04180050bd2005c040801707ae012c10a8f2300e214f47338caa810f173c041801701d600142f4804b07ae318460d81fd0262437caaf881d001a39bc9c0921f181209a40438f2320a60854151935b01d208aa043cc6121be209c3e0801701ae01c40b0853d020e3abc119928c810700140418087002e0f5c02580eb21da029c00b4087810e3284aa9823b018a36fa043c01701d607e42f483d7291631bc6118131010e4d6c214881d1cde487c13480e92901020e00b80eb00960f5c04180fba1da029e12a8209006206446b38f628107005c00285e90106020407d801707ae012c10a8f2300e214f40538f0f1d5d03ee0629553047632b2075c3d70142397c2a69250810f005c04380a117f9020e00285e9002e020c040801700960f5c043821501423c8c60e948b00e211f490b853d103e207475787651cde531411994a7246e51246124083800a07e42f4801722fa207c40e876501060202074c3d7032e4a541f594f881cb3ad486490748103012c1eb803101025462041c50d0b9e005c02583d7010e08540508f2300e214f4a5385f30dce020c326817118e1020e00b80870142173c2f485230b5a22cc1b194a518e102061f58f1f0d5e0f32038c04b07ae40c2002c047000a01c46f18091000a01c46bd80170a26014400c8c6703f636e2038c005194201c404080050462020a065c35d27ce0494072802305f20c842e5853d0bf21bc41c188010ffe05343fb86b7070e2544113895280e3005c1eb804b08360f3422c8051003200c404880708107554c040c005002e014400c8bfc80ef0f5c0258f2304160efc20d83cd08ae116407286bb0b96157c7ed8f7f06721c9c37d86e4800b001404080770122020c11d8caa8107020c5a98d4a8107144c93c881f1f6247146554081800a005c028801917e9001603b8081000a024404180a784763242048c2410115020e00b83d708363c7c2b685050b9e102c00b92791d5e207c412853d1f6221ac7f791c5010618541f78c17110900162e7808100ee102c00b83d708363c7c2b684c900a2043c286917d235e4ca4099881f104a001401582330906120423f883110d6022c9f686150c2609a41b380a71fde49fc1f7843f226612ac39085f10de2528c446852f1562214a040c0770816173c00b841b1e3e15b4028801907ae009493c8825103a21ac30a8269010208cc04880a71fde0fbc11694a3064a31f4a038ffe812301dc04082330816173c00b841b1e3e15b40288019004a49e4412886b0c261c6430a826907ae012c1e68459014e3fbc04883ed07de1cf4116852909d20dbca518148814f0f5c025841b079a115c78f820b0a62029c8c083ef045608b475a83311fb5029e1d682630b3d02462b685cf081649e4412886b0c2a09a440f8831002e0f5c7f7927f07de10fc11592cb1d6a0854a5194411825022e00b83d70096106c1e684591e3e014400c820921da022c298856128e61642045c3d70096106c1e68457041600c493f80e90579020620585cf002e106c78f856d00a200640129279104a21ac309861506ce09a440f876500ee132402383d710be3abc9d7853d25e63fbc44a83ef1da2020461282d30732090ca5188a722ae31f2040c40b0b9e005c20d8f1f0ada014400c802524f2209443586130c2a217c40f876507ae3abc29e927f087e1c6441880772596005c1eb8fef07de4ebc37382690b9e4a4c60b8c1318020204732864d1819020600b8c1318020e6473282430eda30342d9944080ef00cc00b4075806201c60558f00808f17a400b8287008e01dc1438075008e07e42f4801707ae397c92880590a7a10fc020873d09be14942148eaf00e2207c11b8765283e1b9c25495491b6a064c6a54075808e0a1c2f4801700ea01de055805f810e194402f873d008101d602381f9050e17a400b83d71cbe494429e843f00b2010439e84df0a4a01c471b8d7b0262140a038d0d70dde46b4119881f1df620c4a984059802e0f5c9288e5f0096194410785ab1e463aeca124047802e0a1c019c051003202ac00b803107ae106c0259137079900962828513183500661eb804b08360f3422b8f1f04160ff472f92510a621a5c88f867a802f) (ReplayFast.packedGroup 6 0xf6c047803100b2399c579804680b3005caab801f0abe0f6c04780311482011e7ed9003008309e419b403f800a333c00b800107f247fc29e896100362fc40508ea504661bd200dce67194d001600b800107f20f5c0259181267e03ac2a680a5000a00fc64f801707f2460401883d700962584188933f088a082c0478fdb0a9e14f40208e6701f23534068801b18f9010600b896107f2460401883d700960c4499f84450416023c7ed854f01f2006c60e80d118f9001600b800107f2460499f854d014a0f5c02580eb000a00fe07d800c80674a548a8894e801b0fe4a8c400580020034289801707f2460401883d700962584188933f088a082c0478fdb0a9e102c0298429103e3ec400287a5005601fc00d9488800b102c214881f0eca005c1fc918100620f5c025896106224cfc222820b011e3f6c29e85cf1cce3abc2f982330dce001407c8c7f01a232b2006c017000203ac5fd85130019006e0fa82430009003600b82152a560fe48c083d700964cfc222820b011e3f6c29e8eaf24f208cc412886b01f2179c75d94250ada4d3c1348f5a800b046c1998354800300141f18041002a0002003c25d04be0cbc8938497003500060038001000a1052000c001000e0014006802b2582005c02e825d07f6432c002803129961774599905d002e01740528ccd1906334ca02826c801b005c02e907d17e100060038005001a02c4205801522fa20747378033063646bc0008e8b196d00ce05880152292005c1618c82801b001c00280b1002a003420a840b0ab100360028015002e181c5f84007800a02cc002809f000a00cc058801700ba02948138505000a00cc058801700ba029493c881f104a20744358e6f008e017c119800700b2005c1048e6f0b9e102c0dc936304d2193c7e49237243e1cf4006803f298a0da49b9813d0902224a02cc2330eca3ec42e7801500b60162003d279103a39bc40f8fb1002a120c9d494c5000e228444f90912996193c28e8c4a80b7005c02e839700b605dc089832f24061b9c946834d0be609a429e921f2462049c067901c80bf49e440f80b1002e3abc29e92930eca4ebc3738fb10b9e102c00a8017014a090c02d889b22ae016202dc3970486061a02ccc05238a340a023d279103a39bc40f87650816005c052808f2aae0f6c10a8039013209a4159847110be529c119853d0556171c7ea40338066001400a80471ba2385420691491a46024c9958c50808f00540028ccf00660014023850d24f2207c3b283fd0b9e102c00b951100b6016402f853d294e17cca7986f10dd6173c2869279103a05c42059511104a21ac9f68e6f002a12fc55b8d1f0daa3f3c44591350ade11fc0978815111e4bca02fc24b1d4a0f9472f405987fa024c28692790816544440f8015002e00c425f8ab700b22b7404a405b87fa005400b954923fe14f475782331df6045c02cc4bf046e340a023c153006602ac2058005008e0164328805b265208e422e405b8a1a22848bc847f090249e420595110b9e209443593ed103a39bc40f8765002a30dc51d8c05189a1b5489a83010ade04bc32e832f0ff60ae4473405982a635f400b40478a1a49e440f8fb1081600540239329238a4f7c6c84047802a30dc51d8c29046e217c04a40338066010600280b2806700cc888801680670014205850d08522074737801522920c6c8d78001005602641348ca709a6320a002c0830116016c0238017000a01f401980ab0c7d00ce002807d008e016c01980ab00bd001600b8041000a559c21f863f008e016c0198031015601646c193d52491016600b8041000a18fc023805b015600c49ea8041000a005c1eb83fb1fde158c2a9804700a2012c10580312ace432c31f805b03ae19ec01990811e1e10fc92480ab03f2005c214881f104a20c43ef84a50dfe120c0354005808e016c0198005002e0f5c6c08c211ab636340808059085a0b2c00940418082005cab3843f0c7e011c02d8033015601cc0fc80170a1a00c4214881f10624b2c9ea9249218e34f2039c01707ae0fec7f785630aa6011c028804b041600c4ab390cb0c7e016c05581d70cf600cc0fc843f21021434214881f104a20c43ef92cb21aa041c92484ab0dce01ae1298311218e342469c8d1503ce09bc19892af052901060238005008231e48a480931a8901060198047000a01cc286805b0852207c418805f002e0f5c03580ab04d2494402c843f00824b2c2cb80931a7501ae0198047000a143402d805f01560164020873d0a4a265c1378cc08067005c023803300b7005c02d804700a2029c035808b808e0014672406b80b6005c023800500a2022c03580e9014e3632074c017014e043c02583d71c9a20dc21f918107d6135c1e6406b802e016c023805100d6029e1eb83fb1fde158c2a9863f2ace012c1058547219600c412381d701ca19eca128ebb1e460a6415480fd0db6174a035c06b008e001464f406b8116016c0fc806b002e559c21f8837210246bc0158cac80d7022c02d8047000a005c0fc80eb00960f5c07d917d235e2074015806b1b7902468d7802b1961022e00b80eb008e00145fd8083896e005a02dc017008e001402d8083096e3902041c05b002e011c0028083096e3632041c017096e011c002805b0106024404582332aa50246023800500b6103404185591b85020e20d801701d6))) (q (q (ReplayFast.packedGroup 6 0x34e201fcc7d1b16226402b40099a6635dc0948008807b00940009427032e44048e8801b081a005402780b1007e32bc68f803d047604a4079403f816200540009427003e44048e8801b002e0f6c10a86431e4650a428980d706f6521401f8ed302c500f6000802d002e00c46578dff04760fe401e903c809f006c012800123a2005c2dd813a804b00942cc8001284e065c00f80632202474400d8017011e00b4018804f07ae10747b7820b29f23c7c80183ed27ae126c8e8888500b2143406280731959016663e849b23a214140398d631a99013e00d8015004a166400091d1009e02c406f8ca6809f005424d800104863e5413d8017011e02941cb805f05560ac432285bd0fd214842728cd2804b0004a13801f00c6440400d8017011e00c401283d70416400c9eb8017000247440168599001a006c2068d4b1a0e0424094866f292e10a40278dba804b006c000910123a2009405893d7002a103443f8d02804b00542cc8001284e065c01082431f2a09ec8e8801b002e023c0168031014a0e5c02f82ab0562009432285bd07f204843f4903d00de4f5c0c08af31b4e136c95f840280af2b446bf404f802e000401691d723a200345688f0e807b005c1ed8371195d009600a93d71b3d006e0008017005a44445fd801b002e000401285bb2222023c082828101624404027402580ba016400082431f2a0cac880802d002e015c20e8f1f0b1253e41f6804b07ae3dbc888801b007a009403985230296256c206842307823074a888c0a80e7107456884590a5205244da861f09d101660009101002e015c20e8f1f0ada012c1eb8f6f0896444400d803d004a318c6168c1b18123b9c2068545104a20743be88170b4604ac3588c6115a231a202bc0172222006c01e80b10502000488080172222013e8a48015180900f600b9111011e000401880a5009e082412a81b9007a06f413f827d01c2287c814404f802e0294047800100ae0f5c025804f20a6082c0318e6c80af016400b9111072e0294000802d0036023c01885e3048609ec880942727f23e541558539032e19142de832500ae017c20687e90a42108c31c881f07d61eb481e806f0312062c0938347020e0dd480a8c1280bf09ec2f1841f1276017a02cc0172222006c04780010062293402c806d87ae01ae801806384860cac7ca4059949a005c624805900bf107c1cb80a50bc6090c13d94271f2a0aac010801f0a72065419582110c7239b40a280d509b2062202ed1d100010166a4d8c6080af141402b401b8002474400d403d8c8a0ad200dc001005a005c00d91d70019006e00b80310efe0c6a002c3f9083e12240e3851b16290006002803d000a0054000801b19a1000602f8059002a01f400b800b000a00041fc806b00b90166002800100b24b3400d82fe80b3000400b803100b20eec00692cf00c5016600b8005000200c400a92cf18a1006e000801712c2017c005805107f200c41eb804b2112460499f854d0036082c22281b3268e02ac805920f284a0164381406b83aa334202ec07d002e0014000801500ba01aa031c599002e017c005800500020fe4055806280bf001402f803d807a02ca02fc0050002005c02f801500e601b402f800500f6328467a8cb30a2607ea03dc001002e00c4002877f17f901ce00b803100021dfc002805f002a166402e820900363342036c9610412384400dc3f923024cfca958557003501762cc8005002e0004006805c80bf005c052805f1cf60014059405f8002005c052800507f2017c00a806b0d663342035c00d1c21018e62886b318e9017e00080171f8200142cc800d002a017670a8c5127ae3692002c0150009016e1fc92330bb21812011c25d0e2a0e5c090835700460b8c32f82d08047097438a839702a204841ab820707f2018c22380228083157c1ed8fdb008201ea002c05b000a00f40008343002e00c4a89800b0162102c5338bf1290a00fca2e405b800a030400b8005000200f42058ab52196016c05885630bd22b9412381a10d7a17a457282470002068400b80a5007a1c549b4812102220e5c3168403165d016e28980170c0e299c0a98bf1290a4dc401fc02b194d00f62f48ae5002e432c00083f900620f5c025908923024cfc31f908104161764222855329de1bf4019800b0156016400d952b268e5094178803c80674cfc2a9863f2302432c052801b2a560aa4151860280370f5c018803300364bfc06482df0b2200f200dc08728490016002803f199e000400d92cd000a00fc02d8cb7297608e45f8405b800a00fc000801700362584328800b00a214f465b81910002005c919844510fa25841fc80311e322804124806d044206d48668a410385006e000801b008f1f9400b401b800a00fc2058001003602246e7401b80b6011c00d8c290a8a313202dc017001602c420583f923fe14f400d8dcf189e144c170401b802e002c058801b185230dc11b86f480b30fe420d86d708420fdc37180bc807f005c00083f923024cfc2a6800b00624b3c0554023872e04849c78ef1019e2e441684005800a333c01f8005000201640c8801725260824047803104aa459c3c08a01266e2a1c7e5900b004602dc75f82f680b3005c1fc8047221e2fc2023c9df194d00fe0028001007e02c4667801700620fe41ed83b312c23f0422291ff002e555c00f855f0a7a) (ReplayFast.packedGroup 6 0x1e5c0f081350f1220cc0118054806f044c03280470322173c02d80370832182404580eb00a200ec0af839702424cdc05e8223228e04dc02b88a301ae14ec3274065808e122428d808b0836093202dc0a51cf6022a024c0071f4e001c0608007009204e41dd83dd050e0a9401b841925422034408883b0f4e016c0328085023a045c857844f07d211f4278860f09a1021602184190b9e3f7c042406582264a8440887a7101e21ac2b980430832173c368861300ca0404267809680cb15cc1dd83dd0c123f9c1fc94b70a7a155c2c7811f13761ab4032864e80b70eec1ee80370992016c0898085a542203c435857307760a1c20c86090b9e3fec36882730c26120412a839722ce266c4dd864f0e7a1c8444482d280b7011c2b983bb07ba00dc30483f9296e146c1d9853d0b1e047c4d9817308d23cbc4d640498272044c7fd82690371008e06e80d905b21de43db87f9027a04341c683871ffd007e2cc83dd0045001e0128017000e002c02e803d00a244e48124007802e001c00f8419050e0a94023805d0092014484781130476208c3cc879110c239bca158f091fe203841348127048603fca2089b701790126a338397014a08540d182430cbe19a435286a702923da438b823b12fa04ca003c00700160122003c01f050e0a9400b805d00b604e40238609000e07b474390ff0116091c08681ab0179001e023815107f6037c028820101164a842b98809101e3ec43be85dd000e2ccc05e80e1021a0214358905a80b7017402d813880af009c82640238002429a00fc023003e012602e80511eba00f2011c057003e008c1fc805100ba009406f908f022608ec41187990f222184737812101da02f49048a7f01d5010611d80c6803f007c0058024803f008c14382a5004a029406f8e8500620f6c1fc801f00920ed402083b28047008c04880c5195e32fc7ae8b80818b02440118057025e009c062803c825f2dd4a978b76818b53f43a4409180460174048813900ae00ac20c8051004a00ec0f68e871d2612c40458785024e4d8473780eb1e1204dc13481db0179024602e813900ae016e56981128047008c0058c9d0c12033c0558e8d02b60e52011c05d00ae0a1c152860902f61c54011812f0066024412e871507f20a1c152812f072a016c29e814702ca0312011c0a5004505ee09c800d0247048c11d81128247044c16d808a8147028c00b87e5024505a606d80508247054c0b480ad024505e609880a682eb3a3404541738ae6047c4d98475126505be27192a082d3106401a8245241e017402880bd01b600a4094904c82cb1ac408f409d9e560274a60415d8af64cfa0adc63f001900ce1fc85470065047e7e391b52541028e0238057804a015c00b8051023e10047df80a3007a3d547ae805c800300040e54151800207620a6c001290505260008b3a828b0004521414180022a2a09dc00116c504e60008cd8826700045a0412f80022b52095c0011c5504760008bce823300046fb411780023892089c00119b504460008dd28203000470d40fd8002315a07dc0011c5103e60008bca81e7000454640eb8002335a074c00119b903860008cde81bf000454740d580022a22068c0011ba9033e0008d528193000469440c5800235ca05ec001190902de0008d2a8167000469640b180023412053c0011a4d02860008d24813f0004697409980022e3a04ac0011a25024e0008bcc812300046b7408f800237e2045c001198d02260008bc0810f00046fa40838002311a03dc0011be101d60008dc680e70004592406f80022f22036c00117a101ae0008bb680c700046c9405f80022ea202ec001195101660008a4480af00041604041888a0102028c00116f5011e0008cd4807b000465c40258002325a00bc00117e5005606b802480130e5c14382a52696017a000c017002a00240058051007a0004023804f883a3c7c2c4804b07ae3dbc8eb803107fa397c928859f03ae20e475d92db094d011e05586b8807f0efc7a64015809e005c004800b008e01f405580150d72000200ac03f0a26011c00a840d0002015c11c8429229a09a47d482e080af00540048cb6808f00040238017083a3c7c2c4803d00960f5c10591d70012002c028803100ae397c928856903ae25fc2244057808e00f400b804b07ae00047b780090016015a023c31b007e005402391490126320a023c015008e332202bd0ed019201d201fc0170012002c058803d00960f5c0008f6f007e3be435c80ab1cbe06bc928403f802e002400580b1002e012c1eb80011ede115c22c803d04160024005805100623c0498780ab07fa397c2b48f7a807b000400b841d1e3e16248eb83d70012002c016803102d240f41fe80aa803700c4036400980ba00fc01e8001005a006c004840d012100f6000803d003600fc004802d1a9e00ac993881f1f62132a01ec017011e0004018803d07ae012c105806a807f017401f8009003600040168017007a475c0068d791b6e00ac7a7881f1f624a8c03f404f800200b404f403f802e00042dd8009005a00f40068ce4807b00040168009013d009609493e88013006c00b808f000200b401891d104864404a1380631f2a007c1928025007a0f5c8eb8f6f001a082c2259003002e475c03e886f23a232bc015807f0f2239ac737823b083a10340048453007e225c41f8d4315a2)) (q (ReplayFast.packedGroup 6 0x142014c41f0472104c021907f02da39d405e812704d212542f184ed078618e200cc00d0226005c11c80eb0032011c07892d880330034089801704720a1c055814101be00a404586b9009a0062014d07f00d202f200ac033029622d2006c03d0056005419e800c802b005401e402187fa013c8eb9518802b0054888800d801a005a00ac02b00a2011c06d80210a1200541ee80e3126214a43228934802b142406d8021002a00340148f4b0116104c04b40298106190c020802902fd010620f84b30fd5008600a800d00260084028402fa3a2017a010c047002e0ff401a8021020e4452010ce8f0042008e8e8805c8043142406d803b017a04a40b0813913e21ef200ac00d0a460054011810101f2008428480db083a0f7407189308047014487881071e92005a010c0fd020203e428480db01721e2c0534015801a004c075801500de417c0444015a1e24c8c08387a110164c247a4808280270a94082400d8226008c01e802102a20a940178013002a00340204015854a0084017801302a201040a8919d0f2239ac03e849b024a043c28483d701024d6c78f9303002a09ec1218f95064a03d405880a704763ca4294894c802b126c01880bb0029004e0a880070026010604590e7017900560038015016500360068046805f4404015c00701d1005609480070a124de4077808f0f760054a9540218042008e01e800723a203a2010c113003301440b4804100b9004e08280e88023208c7d9881a800f0244022803500fa00440038013005600bc4fe40138026011401580210046006402b4023802600ac010804507fa55248ff853d0032044c045805d0b9e395c11b85f68043011400880ae8027011403e80130042008c017d0cb005e015a010c04500fa0084008806b01a200bc89d8074805f12dc840802e8027011401a8011000e1824015826f00921944009873d06fe1454293919f133a1c6475592cf0381012601580230c1209bc02283fd0022001caa483db23fe1f9492886970a46112421980490116014e075905f008d01261ed85ad284a24bc2d58065002614544cb4023808a00840088007015a038c0b480f910aa13f409888b7004622d2022c0210022001c30480ab0056011402480510c7e015a024d0cb00a101160158011000e02ac010860900a20114024805300ad0196a3a828505da4e8a029c15d07f2014a024c65100261cf428a85271221011600b80110042014400380ab008a0544024405782ea04e2029c03107ae106c78f80bb200101161248154806704a40bc402f8936028a010c02100a500ae008803c8043001c0128021004e004420c80db09ba4134137812702523cac04a40218022001c20c8021019e09bc3c686668043004420c80db1f42137413781108023004404880db00ca009c20c904d025202f4032809101b61064010809100ca1064015841900ca0244017849501b6009c26e8afd209900be06d80271f42518c080402180425302015c0db004e3e84022904c804309a426e4011802201447d3813903220a1c1528209005e001c3c09337135654ac060865909a609a413b808500e60bda008c0510056423c089802b00660084032805d238a1e64430823b0b9e085400880572a563e340384057800e0194048814d238a1e4411d85cf00ae05c4075405780f60404098816c8023001c032805d00620f6c10a8287054a01fc025952b0836073422c8011008e015c070864d00ed004602380d7000e0194048814d238a1e5c7a9823b0b9e01f4143850900ae00440b08163013e1934065407f800e01940a6807f07b64c3c8e287911cde08ec0458b4b02d901fe03280910b9e47143c88e6f017a403c008807a805700cc09c40218066008484781388043008402883f9050e0a94018800d05ce0f5c025933f2302153c2af820b0622111433d8f7f04864afc19894d304590086032809100ba008408480bd0116044c04e8e7123890086019805d00a200c403283f90122001c304808707b647fc1d9802107f247fc29e802b00fe02843cc85cf047621842fa402184860cbc795912b251e046c0be8021016a033413c8701096a1c341179093029d028608c90e7016d021e0958087047605b4a37808720fe0322022c129014100ce02280c5006612dc02840338c1201441fd8287054a559c1eb804b267e111410591250dfa00ca062c0c101164a8440887a71cea09a42ee94a28183022c048816f017902ee72d9347018902061f59518808b16640328609017600c412180c1001a0f5c040804b26b6106c1e7804501ca1644062d52d076d0306032812300b902ee08e8ad300bd021684e92a080cb0194029c091002e02140038053168a106406d8509012f025c05e4085810a4b340234097821602ea048c00700490216051804680f3455c3cf917e80cb01448888016800f1f8c0a9800680b7105c0ab4057805653b200cd4e1003101560ce8a5e809f53840274013850e004a022c1952191008e0b390b8800f005c003802300aa0114005860900f1015601b8027009300f408980d501e6034a01bc00b00a1008e0038fa7000e03040248287054a005c003805b006e044c14382a50046090424d80510076009c07580df277a0e5c05e926902ee061c19783f50bca10c479040238992173c20c80510076009ca02813901aa03cc05e810d299643fc87287910f2a) (q (ReplayFast.packedGroup 5 0x55a40068009001e011c01e808b1eea1e5c05e88330bc6019c0054009802e00040038005000655a4006858300120044023803d1eea1e5c419800b017900462f180be8013201400e9334800b001c0008009002e003c00282870026000420f808b017a4c4c086856d20b100160028046801f50140014005850e000c15280048013000c2dd8050800f001c00480170272067c01e40098012005a005d58501c1002609c8021000f000c003800900160064054813b01260f7411c88d90492007a004c00700a2000400180a50011001e001803700060004003841f2ad2003c56880110036005404c80f702b201b200dc3d70035004603783d70021006e4ee8287054a006a008c41f13ba0a1c152801b00dd003e0288143083e125479a8287054a00c41eb900304f60e3c3988334800f04ec02c81450036002a000c113000e005c00880010b32003a003c00700190066005806a8023005c0038003083a002c000812d07aa15f422689dd2566406429e801101a203e408082391eea1e64430904701ce03ea008c44d203214f42be92b3083a0f544ee85e12686201401c844b0b0604b4001800b082e006411c80111eea199c3c88269102e015431c86410e3245847108576802301bc02f847d09e20044868401980d60444031847d09e2208c008c05b0f21000600380170002000c0688011033e33aa008c00b16fd000620b8003000e002c00b803d0472014401d8f750cce1e5413487891f5200047964007802e001c00185bb050e0a9408285990045001e07580170032001c01d8027277a440406480110135001e00c8017000e13c48808024800f000c0038015082e44041418098800f02940034019808e005c0018287054a00642cc81030b76008e028800f81e60354075808b082e4c2440488111f621e3c3d3800e8033006409c80218022008a00cc01900a2000c052800701d6008407084fb004b022c3e380bc804300c48288003014a123c08a813901d60384045813f0d62113c230890a803301440018645014a030a00ac23b005d003e4408f36801b00dc0014007883a012c1eb8e7b20a60f3403880611cb1000e012802b005a001c074800d00320054ac18047000605a428480510f162d1405e400382260ff4010808b074a104c02180290272436405e826500f2403c87b83250b9a1e7c00780031f321f0c0b5805c8053107c1fe814101be00fa00ac019001a0a1c0148053011600845a280e3015a05a400a402981d6006401a800d050e00a407180ad02d2023400a4029804244ec04540198226003414380ab002e08e400c9569008e05349f792d901c21e443948e6f100e00a404586b91f42) (ReplayFast.packedGroup 0 0x15802d00021f8c0014001822600040038005002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33009 : (runProg 6 (evenMask 217) (s33009,get4 s33009 0) p33009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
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
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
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
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h10 h36 h38 h44 h56 h71 h74 h85 h94 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s33009 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1021,(R Z5998 u104 104),Z1021,Z1021⟩,⟨(R u101 Z1940 101),Z6918,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2802,Z7784,Z2802,Z2802⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3874,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u85 Z1187 85),(R (R Z6186 u10 10) u74 74),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z2284 37),(R (R Z7176 u10 10) u74 74),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z668 u69 69),(R (R Z4867 u8 8) u36 36),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1399 27),Z6383,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2444,Z7308,Z2444,Z2444⟩,(R u94 Z3194 94)⟩,⟨⟨Z824,Z5463,Z824,Z824⟩,⟨(R Z1627 u30 30),(R (R Z6760 u10 10) u74 74),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2623,Z7480,Z2623,Z2623⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1041,Z6038,Z1041,Z1041⟩,⟨(R (R Z2009 u71 71) u104 104),Z6943,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2839,(R Z7807 u104 104),Z2839,Z2839⟩⟩,⟨⟨Z391,(R (R Z4035 u8 8) u56 56),Z391,Z391⟩,⟨Z1237,(R (R Z6222 u10 10) u74 74),Z1237,Z1237⟩,⟨Z2345,(R (R Z7200 u10 10) u74 74),Z2345,Z2345⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u94 Z713 94),(R (R Z4900 u8 8) u56 56),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u91 Z1430 91),(R Z6570 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7367,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3234⟩,⟨⟨Z890,Z5736,Z890,Z890⟩,⟨Z1652,Z6790,Z1652,Z1652⟩,⟨Z2662,Z7534,Z2662,Z2662⟩,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3763,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u85 Z1122 85),Z6068,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u44 Z2129 44),Z6979,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2890,Z7840,Z2890,Z2890⟩⟩,⟨⟨(R u27 Z531 27),(R Z4768 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6277,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2378,(R (R Z7235 u10 10) u74 74),Z2378,Z2378⟩,(R Z3101 u108 108)⟩,⟨⟨Z753,Z5029,Z753,Z753⟩,⟨(R u94 Z1532 94),(R Z6628 u104 104),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2548,Z7393,Z2548,Z2548⟩,Z3267⟩,⟨⟨Z933,Z5789,Z933,Z933⟩,⟨(R Z1788 u36 36),(R Z6848 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2693,Z7560,Z2693,Z2693⟩,Z3475⟩⟩,⟨⟨⟨Z175,Z3816,Z175,Z175⟩,⟨(R u94 Z1138 94),Z6095,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R Z2221 u108 108),Z7022,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2931 121)⟩,⟨⟨Z608,(R (R Z4828 u8 8) u36 36),Z608,Z608⟩,⟨(R u91 Z1381 91),Z6340,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2421,(R (R Z7278 u10 10) u74 74),Z2421,Z2421⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z799 u8 8),Z5321,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1565 27),Z6722,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u98 Z2583 98),Z7455,(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3296⟩,⟨⟨Z999,(R Z5853 u56 56),Z999,Z999⟩,⟨(R u37 Z1880 37),Z6876,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2740 101),Z7675,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3644,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1027,Z6016,Z1027,Z1027⟩,⟨(R u37 Z1960 37),Z6926,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2806,Z7788,Z2806,Z2806⟩⟩,⟨⟨Z287,Z3880,Z287,Z287⟩,⟨Z1202,(R (R (R Z6201 u10 10) u74 74) u104 104),Z1202,Z1202⟩,⟨(R u101 Z2304 101),(R (R Z7183 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2973 121)⟩,⟨⟨Z673,(R (R Z4879 u8 8) u56 56),Z673,Z673⟩,⟨(R u27 Z1403 27),Z6397,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2448 44),Z7315,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3198⟩,⟨⟨Z828,(R Z5490 u56 56),Z828,Z828⟩,⟨Z1631,Z6764,Z1631,Z1631⟩,⟨Z2632,Z7484,Z2632,Z2632⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6043,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6950,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2845,(R Z7811 u104 104),Z2845,Z2845⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R Z4515 u36 36),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1246,(R (R Z6227 u10 10) u74 74),Z1246,Z1246⟩,⟨(R Z2354 u38 38),(R (R (R Z7207 u10 10) u74 74) u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u7 Z726 7),Z4945,(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R (R Z1469 u21 21) u30 30),Z6579,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7373 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3245⟩,⟨⟨Z906,(R Z5749 u56 56),Z906,Z906⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6798 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z7540 u104 104),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3405⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3786,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 (R u85 Z1126 85) 94),Z6078,(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R (R Z2166 u74 74) u108 108),Z7003,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2898,Z7844,Z2898,Z2898⟩⟩,⟨⟨(R u91 Z548 91),(R Z4784 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1330 u10 10) u30 30),Z6283,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨Z2382,(R (R Z7259 u10 10) u74 74),Z2382,Z2382⟩,(R u57 Z3110 57)⟩,⟨⟨(R Z771 u71 71),Z5039,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u94 Z1541 94),Z6667,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R Z2565 u34 34),Z7399,(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3274⟩,⟨⟨(R u27 Z945 27),(R Z5811 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1811,(R Z6857 u104 104),Z1811,Z1811⟩,⟨Z2698,Z7654,Z2698,Z2698⟩,Z3508⟩⟩,⟨⟨⟨Z184,Z3823,Z184,Z184⟩,⟨Z1148,Z6099,Z1148,Z1148⟩,⟨(R u44 Z2229 44),Z7026,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2935 121)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4849 u8 8) u36 36),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1385 91),Z6345,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2432,(R (R Z7282 u10 10) u74 74),Z2432,Z2432⟩,Z3160⟩,⟨⟨Z808,(R (R Z5378 u36 36) u56 56),Z808,Z808⟩,⟨(R u27 Z1572 27),Z6727,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u98 Z2587 98),Z7460,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3304⟩,⟨⟨Z1003,(R Z5870 u56 56),Z1003,Z1003⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6901 u10 10) u74 74),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2753,Z7680,Z2753,Z2753⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,Z6020,Z1032,Z1032⟩,⟨(R u37 Z1970 37),Z6930,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2824,Z7792,Z2824,Z2824⟩⟩,⟨⟨(R Z297 u69 69),Z3884,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z6209 u10 10) u74 74),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z2313 101),(R (R Z7188 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z694 u10 10) u30 30),(R (R Z4885 u8 8) u56 56),(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨(R u91 Z1422 91),(R Z6464 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2452 44),Z7334,(R u44 Z2452 44),(R u44 Z2452 44)⟩,(R u94 Z3202 94)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5507,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1642,Z6773,Z1642,Z1642⟩,⟨Z2642,Z7503,Z2642,Z2642⟩,Z3372⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3743,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z6048,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u57 Z2076 57),Z6956,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2854,(R Z7817 u104 104),Z2854,Z2854⟩⟩,⟨⟨Z406,(R (R Z4575 u36 36) u56 56),Z406,Z406⟩,⟨Z1251,Z6237,Z1251,Z1251⟩,⟨Z2361,(R (R Z7212 u10 10) u74 74),Z2361,Z2361⟩,(R u44 Z3069 44)⟩,⟨⟨(R u7 Z733 7),(R Z5014 u36 36),(R u7 Z733 7),(R u7 Z733 7)⟩,⟨(R u94 (R u85 Z1482 85) 94),(R Z6606 u104 104),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R u121 Z2516 121),Z7383,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3257⟩,⟨⟨Z918,(R Z5765 u36 36),Z918,Z918⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6804,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2680,(R Z7544 u104 104),Z2680,Z2680⟩,Z3452⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3794,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u94 (R u85 Z1130 85) 94),Z6082,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u44 Z2179 44),Z7007,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R Z2908 u104 104),Z7848,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4792 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1357 u74 74),Z6316,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2403,(R (R Z7263 u10 10) u74 74),Z2403,Z2403⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z776 u71 71),Z5099,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u94 Z1549 94),Z6676,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2571,Z7409,Z2571,Z2571⟩,Z3283⟩,⟨⟨(R u91 Z971 91),(R Z5828 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1815 u97 97),(R Z6862 u104 104),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u37 Z2706 37),Z7658,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3538⟩⟩,⟨⟨⟨Z188,Z3835,Z188,Z188⟩,⟨(R u7 Z1167 7),(R (R Z6172 u10 10) u74 74),(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u44 Z2236 44),Z7030,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z639 u5 5),(R Z4857 u8 8),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1390 91),Z6367,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2436 44),(R (R Z7287 u10 10) u74 74),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3175⟩,⟨⟨Z814,Z5400,Z814,Z814⟩,⟨(R u91 Z1592 91),(R (R Z6748 u10 10) u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2597,(R Z7466 u104 104),Z2597,Z2597⟩,Z3314⟩,⟨⟨Z1009,(R (R Z5962 u10 10) u74 74),Z1009,Z1009⟩,⟨(R u101 Z1895 101),(R (R Z6908 u10 10) u74 74),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2771,(R Z7770 u104 104),Z2771,Z2771⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1037,(R (R Z6033 u10 10) u74 74),Z1037,Z1037⟩,⟨(R u37 (R u7 Z1974 7) 37),(R Z6938 u104 104),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨(R Z2831 u56 56),Z7796,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z3891,(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨Z1233,(R (R Z6216 u10 10) u74 74),Z1233,Z1233⟩,⟨(R u101 Z2322 101),(R (R Z7196 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z706,(R (R Z4890 u8 8) u56 56),Z706,Z706⟩,⟨(R u91 Z1426 91),Z6484,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2464,Z7340,Z2464,Z2464⟩,Z3211⟩,⟨⟨Z883,(R (R Z5613 u36 36) u56 56),Z883,Z883⟩,⟨(R u94 Z1647 94),Z6779,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2647,Z7509,Z2647,Z2647⟩,Z3378⟩⟩,⟨⟨⟨Z88,Z3750,Z88,Z88⟩,⟨Z1111,Z6056,Z1111,Z1111⟩,⟨(R u121 Z2102 121),(R Z6974 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2858,Z7836,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4747 u8 8) u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6262 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2369,(R (R (R Z7230 u10 10) u74 74) u104 104),Z2369,Z2369⟩,Z3089⟩,⟨⟨(R u7 Z742 7),(R Z5019 u36 36),(R u7 Z742 7),(R u7 Z742 7)⟩,⟨(R u85 Z1493 85),(R Z6616 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u121 Z2529 121),Z7388,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3262⟩,⟨⟨Z929,(R (R Z5775 u36 36) u56 56),Z929,Z929⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6823,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2688,Z7555,Z2688,Z2688⟩,Z3469⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3805,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1134,Z6088,Z1134,Z1134⟩,⟨Z2214,(R Z7012 u104 104),Z2214,Z2214⟩,(R u57 Z2915 57)⟩,⟨⟨(R u44 Z574 44),(R (R Z4803 u8 8) u36 36),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1377 27),Z6328,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2414,(R (R (R Z7268 u10 10) u74 74) u104 104),Z2414,Z2414⟩,(R u121 Z3137 121)⟩,⟨⟨Z781,(R Z5218 u56 56),Z781,Z781⟩,⟨Z1553,Z6715,Z1553,Z1553⟩,⟨Z2578,Z7430,Z2578,Z2578⟩,(R Z3290 u56 56)⟩,⟨⟨(R u91 Z982 91),(R Z5849 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1854,Z6872,Z1854,Z1854⟩,⟨(R u101 Z2732 101),(R Z7664 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3543⟩⟩,⟨⟨⟨Z192,Z3860,Z192,Z192⟩,⟨(R u85 Z1176 85),(R (R Z6178 u10 10) u74 74),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7034,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 Z2944 121)⟩,⟨⟨Z650,(R (R Z4862 u8 8) u36 36),Z650,Z650⟩,⟨Z1394,Z6377,Z1394,Z1394⟩,⟨(R u44 Z2440 44),(R (R Z7292 u10 10) u74 74),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3187⟩,⟨⟨Z820,(R Z5427 u56 56),Z820,Z820⟩,⟨Z1603,(R (R Z6755 u10 10) u74 74),Z1603,Z1603⟩,⟨Z2615,Z7476,Z2615,Z2615⟩,Z3319⟩,⟨⟨Z1014,Z5974,Z1014,Z1014⟩,⟨(R u101 (R u98 Z1936 98) 101),(R (R Z6913 u10 10) u74 74),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨(R Z2778 u38 38),(R Z7774 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1022,Z6008,Z1022,Z1022⟩,⟨(R u101 Z1941 101),Z6920,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2803,Z7785,Z2803,Z2803⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3875,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u85 Z1189 85),(R (R Z6188 u10 10) u74 74),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z2285 37),(R (R Z7179 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z669 u69 69),(R Z4868 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1400 27),Z6384,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2445,Z7311,Z2445,Z2445⟩,Z3195⟩,⟨⟨Z825,(R Z5466 u36 36),Z825,Z825⟩,⟨(R Z1628 u30 30),(R (R Z6761 u10 10) u74 74),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2626,Z7481,Z2626,Z2626⟩,Z3341⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3692,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u85 Z1069 85),Z6040,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6944,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2840,(R Z7808 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z393,(R Z4239 u56 56),Z393,Z393⟩,⟨Z1239,(R (R Z6224 u10 10) u74 74),Z1239,Z1239⟩,⟨(R Z2350 u38 38),(R (R Z7201 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u94 Z717 94),(R Z4901 u8 8),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1446,(R Z6571 u104 104),Z1446,Z1446⟩,⟨(R (R Z2483 u104 104) u108 108),Z7368,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3237⟩,⟨⟨Z894,Z5737,Z894,Z894⟩,⟨Z1657,Z6791,Z1657,Z1657⟩,⟨(R (R Z2668 u36 36) u56 56),Z7536,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3773,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u94 (R u85 Z1123 85) 94),(R Z6070 u104 104),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R (R Z2142 u10 10) u34 34),Z6980,(R (R Z2142 u10 10) u34 34),(R (R Z2142 u10 10) u34 34)⟩,⟨Z2892,Z7841,Z2892,Z2892⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4774 u8 8) u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6280,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2379,(R (R Z7236 u10 10) u74 74),Z2379,Z2379⟩,(R Z3102 u108 108)⟩,⟨⟨Z754,(R Z5032 u56 56),Z754,Z754⟩,⟨(R u94 Z1533 94),Z6654,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2552,Z7394,Z2552,Z2552⟩,Z3268⟩,⟨⟨Z934,(R Z5792 u56 56),Z934,Z934⟩,⟨Z1791,Z6850,Z1791,Z1791⟩,⟨Z2695,Z7564,Z2695,Z2695⟩,Z3489⟩⟩,⟨⟨⟨Z176,Z3817,Z176,Z176⟩,⟨(R u94 Z1139 94),Z6096,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u44 Z2224 44),Z7023,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4839 u8 8) u36 36),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1382 91),Z6341,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2429,(R (R Z7279 u10 10) u74 74),Z2429,Z2429⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z803 u8 8),(R Z5323 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1566 27),(R Z6723 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u98 Z2584 98),Z7456,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3298⟩,⟨⟨Z1000,(R Z5857 u56 56),Z1000,Z1000⟩,⟨(R u37 Z1882 37),Z6877,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7676,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3645,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1028,Z6017,Z1028,Z1028⟩,⟨(R u37 Z1961 37),Z6927,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2817,Z7789,Z2817,Z2817⟩⟩,⟨⟨(R Z294 u69 69),Z3881,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1203,(R (R (R Z6202 u10 10) u74 74) u104 104),Z1203,Z1203⟩,⟨(R u101 Z2307 101),(R (R Z7184 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2974 121)⟩,⟨⟨Z675,(R Z4880 u8 8),Z675,Z675⟩,⟨(R u27 Z1404 27),Z6399,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2449,Z7317,Z2449,Z2449⟩,(R u94 Z3199 94)⟩,⟨⟨Z829,(R Z5503 u56 56),Z829,Z829⟩,⟨(R Z1632 u30 30),Z6765,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2636,Z7485,Z2636,Z2636⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z6044,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z6951 u104 104),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2847,(R Z7812 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z4527,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1248,(R (R Z6228 u10 10) u74 74),Z1248,Z1248⟩,⟨(R Z2355 u38 38),(R (R Z7209 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z728,(R Z4948 u56 56),Z728,Z728⟩,⟨(R u94 (R u85 Z1475 85) 94),Z6582,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R u57 Z2490 57),(R Z7374 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3246⟩,⟨⟨Z909,(R Z5761 u36 36),Z909,Z909⟩,⟨(R u98 Z1752 98),Z6800,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2674,(R Z7541 u104 104),Z2674,Z2674⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3787,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1127 85),Z6079,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2170,Z7004,Z2170,Z2170⟩,⟨Z2900,Z7845,Z2900,Z2900⟩⟩,⟨⟨(R u91 Z550 91),(R Z4787 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1331 u10 10),Z6284,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2389,(R (R Z7260 u10 10) u74 74),Z2389,Z2389⟩,(R u57 Z3111 57)⟩,⟨⟨(R Z772 u71 71),(R Z5051 u56 56),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u94 Z1542 94),Z6672,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2566 u34 34),Z7405,(R Z2566 u34 34),(R Z2566 u34 34)⟩,Z3276⟩,⟨⟨(R u27 Z954 27),(R Z5819 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1812 u97 97),(R Z6858 u104 104),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2699,Z7655,Z2699,Z2699⟩,Z3510⟩⟩,⟨⟨⟨Z185,Z3824,Z185,Z185⟩,⟨(R u7 Z1154 7),(R (R Z6169 u10 10) u74 74),(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u44 Z2230 44),Z7027,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2936 121)⟩,⟨⟨Z618,(R Z4852 u8 8),Z618,Z618⟩,⟨(R u91 Z1387 91),Z6353,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2433,(R (R Z7283 u10 10) u74 74),Z2433,Z2433⟩,Z3166⟩,⟨⟨Z810,(R Z5386 u56 56),Z810,Z810⟩,⟨(R u91 Z1586 91),Z6728,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2589,(R Z7462 u104 104),Z2589,Z2589⟩,Z3311⟩,⟨⟨Z1004,(R Z5871 u56 56),Z1004,Z1004⟩,⟨(R u101 Z1889 101),(R (R Z6902 u10 10) u74 74),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2758,Z7682,Z2758,Z2758⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3661,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1033,Z6022,Z1033,Z1033⟩,⟨(R u37 (R u7 Z1971 7) 37),Z6931,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨(R Z2827 u56 56),Z7793,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z298 u69 69),Z3885,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z6210 u10 10) u74 74),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z2316 101),(R (R Z7190 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u94 Z700 94),(R Z4886 u8 8),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1423 91),Z6476,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2453 44),(R Z7335 u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,(R u94 Z3203 94)⟩,⟨⟨(R u65 Z866 65),Z5508,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u94 Z1643 94),Z6774,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2644,(R Z7504 u104 104),Z2644,Z2644⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3746,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,Z6053,Z1095,Z1095⟩,⟨(R u121 Z2093 121),Z6957,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2855,Z7833,Z2855,Z2855⟩⟩,⟨⟨(R Z429 u10 10),(R Z4659 u56 56),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1252,Z6238,Z1252,Z1252⟩,⟨Z2362,(R (R Z7213 u10 10) u74 74),Z2362,Z2362⟩,(R u44 Z3071 44)⟩,⟨⟨(R u7 Z735 7),(R Z5016 u36 36),(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R u94 Z1483 94),(R Z6610 u104 104),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u121 Z2519 121),Z7384,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3258⟩,⟨⟨Z922,(R Z5769 u36 36),Z922,Z922⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6805,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2682,(R Z7545 u104 104),Z2682,Z2682⟩,Z3460⟩⟩,⟨⟨⟨Z141,Z3795,Z141,Z141⟩,⟨(R u85 Z1131 85),Z6085,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2181,Z7008,Z2181,Z2181⟩,⟨(R Z2909 u104 104),Z7849,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4793 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1363 27),(R Z6318 u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2404,(R (R Z7264 u10 10) u74 74),Z2404,Z2404⟩,(R u57 Z3123 57)⟩,⟨⟨Z777,Z5135,Z777,Z777⟩,⟨(R u94 Z1550 94),Z6702,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u98 Z2573 98),(R Z7426 u104 104),(R u98 Z2573 98),(R u98 Z2573 98)⟩,(R Z3285 u56 56)⟩,⟨⟨(R u91 Z973 91),(R Z5832 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1817 u97 97),Z6869,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u37 Z2708 37),(R Z7661 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3539⟩⟩,⟨⟨⟨Z189,Z3837,Z189,Z189⟩,⟨(R u7 Z1168 7),(R (R Z6174 u10 10) u74 74),(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R u44 Z2239 44),Z7031,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z640 u5 5),(R Z4858 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1391 91),Z6368,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2437,(R (R Z7288 u10 10) u74 74),Z2437,Z2437⟩,(R Z3181 u30 30)⟩,⟨⟨Z816,(R Z5404 u56 56),Z816,Z816⟩,⟨(R u91 Z1596 91),(R (R Z6749 u10 10) u74 74),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2600,(R Z7467 u104 104),Z2600,Z2600⟩,Z3315⟩,⟨⟨Z1011,(R (R Z5964 u10 10) u74 74),Z1011,Z1011⟩,⟨(R u101 Z1896 101),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7771 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1038,(R (R Z6034 u10 10) u74 74),Z1038,Z1038⟩,⟨(R u101 Z1995 101),Z6940,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2832,(R Z7803 u104 104),Z2832,Z2832⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),(R Z3991 u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨Z1234,(R (R Z6217 u10 10) u74 74),Z1234,Z1234⟩,⟨Z2329,(R (R Z7197 u10 10) u74 74),Z2329,Z2329⟩,(R u121 Z2982 121)⟩,⟨⟨(R u94 Z707 94),(R (R Z4894 u8 8) u56 56),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u91 Z1427 91),Z6485,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2465,(R Z7362 u104 104),Z2465,Z2465⟩,Z3219⟩,⟨⟨Z884,(R Z5712 u36 36),Z884,Z884⟩,⟨(R u94 Z1648 94),Z6787,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2649,Z7510,Z2649,Z2649⟩,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3754,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,Z6065,Z1114,Z1114⟩,⟨(R u121 Z2106 121),Z6976,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2886,Z7837,Z2886,Z2886⟩⟩,⟨⟨(R Z455 u74 74),(R Z4752 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6264 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2374,(R (R Z7232 u10 10) u74 74),Z2374,Z2374⟩,Z3096⟩,⟨⟨(R u7 Z744 7),Z5021,(R u7 Z744 7),(R u7 Z744 7)⟩,⟨(R u94 Z1527 94),(R Z6620 u104 104),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R Z2537 u97 97),Z7389,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3263⟩,⟨⟨Z930,(R (R Z5779 u36 36) u56 56),Z930,Z930⟩,⟨Z1765,Z6824,Z1765,Z1765⟩,⟨Z2690,Z7556,Z2690,Z2690⟩,Z3470⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3809,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u94 Z1135 94),Z6092,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R Z2217 u108 108),(R Z7013 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z2925 57)⟩,⟨⟨(R u44 Z583 44),(R Z4806 u8 8),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1378 91),Z6333,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2415,(R (R (R Z7269 u10 10) u74 74) u104 104),Z2415,Z2415⟩,(R u121 Z3138 121)⟩,⟨⟨Z783,(R Z5270 u36 36),Z783,Z783⟩,⟨(R u27 Z1558 27),Z6716,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u98 Z2579 98),Z7431,(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3291⟩,⟨⟨Z985,Z5850,Z985,Z985⟩,⟨(R u98 Z1860 98),Z6873,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u101 Z2734 101),(R Z7665 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3545⟩⟩,⟨⟨⟨Z193,Z3861,Z193,Z193⟩,⟨(R u85 Z1178 85),(R (R Z6179 u10 10) u74 74),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2276,Z7036,Z2276,Z2276⟩,(R u121 Z2945 121)⟩,⟨⟨Z654,(R (R Z4863 u8 8) u36 36),Z654,Z654⟩,⟨(R u27 Z1395 27),Z6379,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2441 44),Z7293,(R u44 Z2441 44),(R u44 Z2441 44)⟩,(R u94 Z3188 94)⟩,⟨⟨Z821,(R Z5460 u56 56),Z821,Z821⟩,⟨Z1606,(R (R (R Z6756 u10 10) u74 74) u104 104),Z1606,Z1606⟩,⟨Z2616,Z7477,Z2616,Z2616⟩,Z3321⟩,⟨⟨Z1015,Z5976,Z1015,Z1015⟩,⟨(R u101 (R u98 Z1937 98) 101),(R (R Z6914 u10 10) u74 74),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7775 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1025,Z6009,Z1025,Z1025⟩,⟨Z1958,Z6923,Z1958,Z1958⟩,⟨Z2804,Z7786,Z2804,Z2804⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3876,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1199 u71 71),(R (R Z6198 u10 10) u74 74),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u37 Z2291 37),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z670 u69 69),(R (R Z4872 u8 8) u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1401 27),Z6390,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2446 44),(R Z7312 u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3196⟩,⟨⟨Z826,(R (R Z5469 u36 36) u56 56),Z826,Z826⟩,⟨(R Z1629 u30 30),(R (R Z6762 u10 10) u74 74),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2627,Z7482,Z2627,Z2627⟩,Z3351⟩⟩,⟨⟨⟨Z35,Z3694,Z35,Z35⟩,⟨(R u85 Z1070 85),Z6041,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6945,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2841,(R Z7809 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z396,(R Z4299 u56 56),Z396,Z396⟩,⟨Z1240,(R (R Z6225 u10 10) u74 74),Z1240,Z1240⟩,⟨(R Z2351 u38 38),(R (R Z7203 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z719 u74 74),(R Z4902 u8 8),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1447,(R Z6572 u104 104),Z1447,Z1447⟩,⟨(R Z2485 u104 104),(R Z7371 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3239⟩,⟨⟨Z896,(R Z5747 u56 56),Z896,Z896⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6792,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2670 u36 36) u56 56),Z7537,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3776,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1124 85),(R Z6072 u104 104),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u98 Z2148 98),Z6981,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2894,Z7842,Z2894,Z2894⟩⟩,⟨⟨(R u91 Z544 91),(R Z4777 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6281,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2380,(R (R Z7237 u10 10) u74 74),Z2380,Z2380⟩,(R Z3103 u108 108)⟩,⟨⟨Z757,Z5033,Z757,Z757⟩,⟨(R u94 Z1534 94),Z6660,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2554,Z7395,Z2554,Z2554⟩,Z3270⟩,⟨⟨Z935,Z5793,Z935,Z935⟩,⟨Z1799,Z6851,Z1799,Z1799⟩,⟨Z2696,Z7566,Z2696,Z2696⟩,Z3491⟩⟩,⟨⟨⟨Z181,Z3818,Z181,Z181⟩,⟨Z1140,Z6097,Z1140,Z1140⟩,⟨(R u44 Z2226 44),Z7024,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4842 u8 8),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1383 91),Z6342,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2430,(R (R Z7280 u10 10) u74 74),Z2430,Z2430⟩,Z3155⟩,⟨⟨Z805,(R Z5369 u56 56),Z805,Z805⟩,⟨(R u27 Z1570 27),Z6725,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2585,Z7458,Z2585,Z2585⟩,Z3299⟩,⟨⟨Z1001,(R Z5863 u56 56),Z1001,Z1001⟩,⟨(R u37 Z1883 37),Z6878,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7678,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3647,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1029,Z6018,Z1029,Z1029⟩,⟨(R u37 (R u7 Z1962 7) 37),Z6928,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨Z2819,Z7790,Z2819,Z2819⟩⟩,⟨⟨(R Z295 u69 69),Z3882,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1206,(R (R (R Z6203 u10 10) u74 74) u104 104),Z1206,Z1206⟩,⟨(R u101 Z2310 101),(R (R Z7185 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2975 121)⟩,⟨⟨Z680,(R Z4883 u8 8),Z680,Z680⟩,⟨Z1420,Z6458,Z1420,Z1420⟩,⟨Z2450,Z7318,Z2450,Z2450⟩,(R u94 Z3200 94)⟩,⟨⟨Z830,(R Z5504 u56 56),Z830,Z830⟩,⟨(R u94 Z1634 94),Z6770,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2639,Z7486,Z2639,Z2639⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3727,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z6045,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6953,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2852,(R Z7813 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z4551,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1249,(R (R Z6230 u10 10) u74 74),Z1249,Z1249⟩,⟨Z2356,(R (R Z7210 u10 10) u74 74),Z2356,Z2356⟩,Z3052⟩,⟨⟨(R u7 Z729 7),(R Z4962 u56 56),(R u7 Z729 7),(R u7 Z729 7)⟩,⟨(R u94 Z1476 94),Z6584,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u57 Z2499 57),(R Z7375 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3247⟩,⟨⟨Z913,(R Z5763 u36 36),Z913,Z913⟩,⟨(R u98 Z1755 98),Z6801,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2675,(R Z7542 u104 104),Z2675,Z2675⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3789,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1128 85),Z6080,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u44 Z2172 44),Z7005,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2903,Z7846,Z2903,Z2903⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4789 u8 8) u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 Z1344 94),Z6286,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2395,(R (R Z7261 u10 10) u74 74),Z2395,Z2395⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z774 u71 71),Z5095,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u94 Z1547 94),Z6673,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2568,Z7406,Z2568,Z2568⟩,Z3277⟩,⟨⟨(R u91 Z964 91),Z5820,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1813 u97 97),(R Z6859 u104 104),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2700,Z7656,Z2700,Z2700⟩,Z3527⟩⟩,⟨⟨⟨Z186,Z3825,Z186,Z186⟩,⟨(R u7 Z1156 7),(R (R Z6170 u10 10) u74 74),(R u7 Z1156 7),(R u7 Z1156 7)⟩,⟨(R u44 Z2233 44),Z7028,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2937 121)⟩,⟨⟨Z619,(R (R Z4855 u8 8) u56 56),Z619,Z619⟩,⟨(R u91 Z1388 91),Z6355,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2434,(R (R Z7284 u10 10) u74 74),Z2434,Z2434⟩,Z3169⟩,⟨⟨Z812,(R Z5393 u56 56),Z812,Z812⟩,⟨(R u91 Z1590 91),Z6729,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2594,(R Z7463 u104 104),Z2594,Z2594⟩,Z3312⟩,⟨⟨Z1005,Z5954,Z1005,Z1005⟩,⟨(R u101 Z1891 101),(R (R Z6903 u10 10) u74 74),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2760,Z7683,Z2760,Z2760⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3663,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1034,Z6024,Z1034,Z1034⟩,⟨(R u37 Z1972 37),Z6932,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2829 u56 56),Z7794,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3886,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z6212 u10 10) u74 74),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z2317 101),(R (R Z7193 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z701,(R Z4887 u8 8),Z701,Z701⟩,⟨(R u91 Z1424 91),Z6478,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2454 44),Z7338,(R u44 Z2454 44),(R u44 Z2454 44)⟩,(R u94 Z3204 94)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z5547 u36 36) u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u94 Z1644 94),Z6775,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2645,Z7506,Z2645,Z2645⟩,Z3375⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3747,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1107,Z6054,Z1107,Z1107⟩,⟨(R u121 Z2096 121),Z6958,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2856,Z7834,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z443 65),(R Z4734 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1253,Z6240,Z1253,Z1253⟩,⟨Z2367,(R (R Z7214 u10 10) u74 74),Z2367,Z2367⟩,(R u44 Z3072 44)⟩,⟨⟨(R u7 Z738 7),(R (R Z5017 u36 36) u56 56),(R u7 Z738 7),(R u7 Z738 7)⟩,⟨(R u85 Z1487 85),(R Z6612 u104 104),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u121 Z2523 121),Z7385,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3259⟩,⟨⟨Z924,(R (R Z5770 u36 36) u56 56),Z924,Z924⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6820,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2684,Z7552,Z2684,Z2684⟩,Z3463⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3799,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u94 Z1132 94),Z6086,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2196,(R Z7010 u104 104),Z2196,Z2196⟩,⟨(R Z2910 u104 104),Z7852,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z560,(R (R Z4795 u8 8) u56 56),Z560,Z560⟩,⟨(R u27 Z1364 27),(R Z6320 u104 104),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2406,(R (R (R Z7266 u10 10) u74 74) u104 104),Z2406,Z2406⟩,(R u121 Z3132 121)⟩,⟨⟨Z778,(R Z5188 u56 56),Z778,Z778⟩,⟨(R u94 Z1551 94),Z6704,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2574,Z7428,Z2574,Z2574⟩,(R Z3288 u56 56)⟩,⟨⟨(R u91 Z977 91),(R Z5847 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 Z1847 98),Z6870,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2722 u21 21),(R Z7662 u104 104),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3540⟩⟩,⟨⟨⟨Z190,Z3841,Z190,Z190⟩,⟨(R Z1170 u21 21),(R (R Z6176 u10 10) u74 74),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u44 Z2242 44),Z7032,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z642 u5 5),(R (R Z4860 u8 8) u36 36),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1392 91),(R Z6370 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2438,(R (R Z7290 u10 10) u74 74),Z2438,Z2438⟩,(R Z3182 u30 30)⟩,⟨⟨Z817,(R Z5408 u56 56),Z817,Z817⟩,⟨(R u91 Z1597 91),(R (R Z6750 u10 10) u74 74),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2604,Z7474,Z2604,Z2604⟩,Z3316⟩,⟨⟨Z1012,Z5966,Z1012,Z1012⟩,⟨(R u101 Z1901 101),(R (R Z6911 u10 10) u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7772 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1039,(R (R Z6035 u10 10) u74 74),Z1039,Z1039⟩,⟨(R u101 Z1996 101),Z6941,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2834,(R Z7804 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),(R (R Z4011 u8 8) u36 36),(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨Z1235,(R (R Z6220 u10 10) u74 74),Z1235,Z1235⟩,⟨Z2332,(R (R Z7198 u10 10) u74 74),Z2332,Z2332⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u94 Z711 94),(R (R Z4898 u8 8) u56 56),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u91 Z1428 91),Z6487,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2471,Z7365,Z2471,Z2471⟩,Z3225⟩,⟨⟨Z887,(R Z5734 u56 56),Z887,Z887⟩,⟨Z1649,Z6788,Z1649,Z1649⟩,⟨Z2651,(R Z7531 u104 104),Z2651,Z2651⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1117 u21 21) u30 30),Z6066,(R (R Z1117 u21 21) u30 30),(R (R Z1117 u21 21) u30 30)⟩,⟨(R Z2112 u97 97),Z6977,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2887,Z7838,Z2887,Z2887⟩⟩,⟨⟨(R u27 Z518 27),(R Z4761 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6270,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2376,(R (R Z7233 u10 10) u74 74),Z2376,Z2376⟩,(R Z3099 u108 108)⟩,⟨⟨Z747,Z5022,Z747,Z747⟩,⟨(R u94 Z1529 94),(R Z6622 u104 104),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2541,Z7390,Z2541,Z2541⟩,Z3264⟩,⟨⟨Z931,(R (R Z5783 u36 36) u56 56),Z931,Z931⟩,⟨(R Z1786 u36 36),Z6825,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2691,Z7558,Z2691,Z2691⟩,Z3471⟩⟩,⟨⟨⟨Z172,Z3810,Z172,Z172⟩,⟨(R u94 Z1136 94),Z6093,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R Z2219 u108 108),(R Z7014 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u44 Z585 44),(R (R Z4809 u8 8) u56 56),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1379 91),Z6335,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2416,(R (R (R Z7270 u10 10) u74 74) u104 104),Z2416,Z2416⟩,(R u121 Z3142 121)⟩,⟨⟨Z784,(R (R Z5273 u36 36) u56 56),Z784,Z784⟩,⟨(R u27 Z1559 27),Z6717,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2580,Z7432,Z2580,Z2580⟩,Z3293⟩,⟨⟨Z989,Z5851,Z989,Z989⟩,⟨(R (R Z1869 u104 104) u108 108),Z6874,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7673,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3546⟩⟩,⟨⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z1181,(R (R Z6180 u10 10) u74 74),Z1181,Z1181⟩,⟨(R u37 Z2278 37),(R (R Z7173 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z2946⟩,⟨⟨(R Z665 u69 69),(R (R (R Z4864 u8 8) u36 36) u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1396 27),Z6380,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2442 44),Z7303,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3192⟩,⟨⟨Z822,Z5461,Z822,Z822⟩,⟨Z1624,(R (R Z6758 u10 10) u74 74),Z1624,Z1624⟩,⟨Z2618,Z7478,Z2618,Z2618⟩,Z3326⟩,⟨⟨Z1016,Z5982,Z1016,Z1016⟩,⟨(R u101 (R u98 Z1938 98) 101),(R (R Z6915 u10 10) u74 74),(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨Z2800,Z7782,Z2800,Z2800⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1026,Z6014,Z1026,Z1026⟩,⟨(R u37 Z1959 37),(R Z6924 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2805,Z7787,Z2805,Z2805⟩⟩,⟨⟨Z285,Z3879,Z285,Z285⟩,⟨Z1201,(R (R Z6200 u10 10) u74 74),Z1201,Z1201⟩,⟨Z2299,(R (R Z7182 u10 10) u74 74),Z2299,Z2299⟩,(R u57 Z2955 57)⟩,⟨⟨Z671,(R Z4876 u8 8),Z671,Z671⟩,⟨(R u27 Z1402 27),Z6395,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2447 44),Z7314,(R u44 Z2447 44),(R u44 Z2447 44)⟩,(R u94 Z3197 94)⟩,⟨⟨Z827,(R Z5484 u56 56),Z827,Z827⟩,⟨(R Z1630 u30 30),(R (R Z6763 u10 10) u74 74),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2630,Z7483,Z2630,Z2630⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1073 85),Z6042,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6947,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2842,(R Z7810 u104 104),Z2842,Z2842⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z4327,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨Z1245,(R (R Z6226 u10 10) u74 74),Z1245,Z1245⟩,⟨(R Z2353 u38 38),(R (R Z7206 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z724,(R Z4903 u8 8),Z724,Z724⟩,⟨(R (R Z1468 u21 21) u30 30),Z6577,(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7372 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3240⟩,⟨⟨Z905,(R Z5748 u56 56),Z905,Z905⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6794,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2672 u36 36) u56 56),Z7538,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3783,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1125 85),Z6077,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u98 Z2160 98),(R Z7001 u104 104),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2896,Z7843,Z2896,Z2896⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4780 u8 8) u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1322,Z6282,Z1322,Z1322⟩,⟨Z2381,(R (R (R Z7257 u10 10) u74 74) u104 104),Z2381,Z2381⟩,(R u57 Z3106 57)⟩,⟨⟨Z760,(R Z5038 u56 56),Z760,Z760⟩,⟨(R u94 Z1536 94),Z6664,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2559,Z7396,Z2559,Z2559⟩,Z3271⟩,⟨⟨(R u27 Z941 27),Z5799,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1801,Z6852,Z1801,Z1801⟩,⟨Z2697,(R Z7652 u104 104),Z2697,Z2697⟩,Z3496⟩⟩,⟨⟨⟨Z182,Z3820,Z182,Z182⟩,⟨(R u94 Z1141 94),Z6098,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u44 Z2227 44),Z7025,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2934 121)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4845 u8 8) u56 56),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1384 91),Z6343,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2431,(R (R Z7281 u10 10) u74 74),Z2431,Z2431⟩,Z3158⟩,⟨⟨Z807,(R Z5375 u36 36),Z807,Z807⟩,⟨(R u27 Z1571 27),Z6726,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u98 Z2586 98),Z7459,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3300⟩,⟨⟨Z1002,(R Z5869 u56 56),Z1002,Z1002⟩,⟨(R u37 Z1885 37),Z6882,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7679,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1031,Z6019,Z1031,Z1031⟩,⟨(R u37 Z1969 37),Z6929,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2821,Z7791,Z2821,Z2821⟩⟩,⟨⟨(R Z296 u69 69),Z3883,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1212,(R (R (R Z6204 u10 10) u74 74) u104 104),Z1212,Z1212⟩,⟨(R u101 Z2311 101),(R (R Z7186 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z2976 121)⟩,⟨⟨Z686,(R Z4884 u8 8),Z686,Z686⟩,⟨(R u91 Z1421 91),(R Z6462 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2451,Z7319,Z2451,Z2451⟩,Z3201⟩,⟨⟨(R u65 Z859 65),Z5506,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1640,(R Z6771 u104 104),Z1640,Z1640⟩,⟨Z2641,Z7487,Z2641,Z2641⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3741,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z6046,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z2064,Z6954,Z2064,Z2064⟩,⟨Z2853,(R Z7814 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R Z405 u104 104),(R Z4563 u36 36),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1250,(R (R Z6232 u10 10) u74 74),Z1250,Z1250⟩,⟨Z2358,(R (R Z7211 u10 10) u74 74),Z2358,Z2358⟩,(R u44 Z3066 44)⟩,⟨⟨(R u7 Z732 7),(R Z5013 u36 36),(R u7 Z732 7),(R u7 Z732 7)⟩,⟨(R u94 (R u85 Z1481 85) 94),Z6600,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2511,(R Z7376 u104 104),Z2511,Z2511⟩,Z3251⟩,⟨⟨Z916,(R (R Z5764 u36 36) u56 56),Z916,Z916⟩,⟨(R u98 Z1758 98),Z6803,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2677,(R Z7543 u104 104),Z2677,Z2677⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3792,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 (R u85 Z1129 85) 94),Z6081,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u44 Z2175 44),Z7006,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R Z2906 u104 104),Z7847,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4791 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 Z1351 94),Z6304,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2398,(R (R Z7262 u10 10) u74 74),Z2398,Z2398⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z775 u71 71),Z5097,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u94 Z1548 94),Z6675,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u98 Z2570 98),Z7408,(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3280⟩,⟨⟨(R u91 Z967 91),(R Z5824 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1814 u97 97),(R Z6860 u104 104),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u37 Z2703 37),Z7657,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3530⟩⟩,⟨⟨⟨Z187,Z3830,Z187,Z187⟩,⟨(R u7 Z1158 7),(R (R Z6171 u10 10) u74 74),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u44 Z2235 44),Z7029,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z2938 121)⟩,⟨⟨Z631,(R Z4856 u8 8),Z631,Z631⟩,⟨(R u91 Z1389 91),Z6365,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2435,(R (R Z7285 u10 10) u74 74),Z2435,Z2435⟩,Z3172⟩,⟨⟨Z813,(R Z5399 u56 56),Z813,Z813⟩,⟨(R u91 Z1591 91),Z6730,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2595,(R Z7464 u104 104),Z2595,Z2595⟩,Z3313⟩,⟨⟨Z1008,Z5956,Z1008,Z1008⟩,⟨(R u101 Z1892 101),(R (R Z6905 u10 10) u74 74),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2762,Z7685,Z2762,Z2762⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1035,Z6026,Z1035,Z1035⟩,⟨(R u37 (R u7 Z1973 7) 37),Z6934,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨(R Z2830 u56 56),Z7795,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z3890,(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z6213 u10 10) u74 74),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z2320 101),(R (R (R Z7194 u10 10) u74 74) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u94 Z705 94),(R Z4888 u8 8),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u91 Z1425 91),Z6480,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2455,Z7339,Z2455,Z2455⟩,Z3205⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5568 u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u94 Z1646 94),Z6776,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2646,Z7507,Z2646,Z2646⟩,Z3376⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3749,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1108,Z6055,Z1108,Z1108⟩,⟨(R u121 Z2100 121),Z6973,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2857,Z7835,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z447 65),(R Z4744 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6257,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2368,(R (R Z7229 u10 10) u74 74),Z2368,Z2368⟩,Z3074⟩,⟨⟨(R u7 Z739 7),(R Z5018 u36 36),(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u85 Z1488 85),(R Z6614 u104 104),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u121 Z2525 121),Z7386,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3260⟩,⟨⟨Z925,(R Z5771 u36 36),Z925,Z925⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z6821 u104 104),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2686,Z7554,Z2686,Z2686⟩,Z3465⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3803,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1133,Z6087,Z1133,Z1133⟩,⟨Z2207,(R Z7011 u104 104),Z2207,Z2207⟩,(R Z2911 u104 104)⟩,⟨⟨Z565,(R Z4798 u8 8),Z565,Z565⟩,⟨(R u27 Z1368 27),Z6325,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2411,(R (R (R Z7267 u10 10) u74 74) u104 104),Z2411,Z2411⟩,(R u121 Z3136 121)⟩,⟨⟨Z780,(R Z5204 u56 56),Z780,Z780⟩,⟨(R u94 Z1552 94),(R (R Z6714 u10 10) u74 74),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u98 Z2577 98),Z7429,(R u98 Z2577 98),(R u98 Z2577 98)⟩,(R Z3289 u56 56)⟩,⟨⟨(R u91 Z980 91),(R Z5848 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 Z1848 98),Z6871,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u101 Z2729 101),(R Z7663 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3542⟩⟩,⟨⟨⟨Z191,Z3854,Z191,Z191⟩,⟨(R u85 Z1175 85),(R (R Z6177 u10 10) u74 74),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7033,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z643 u5 5),(R (R Z4861 u8 8) u36 36),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1393 91),(R Z6372 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2439,(R (R Z7291 u10 10) u74 74),Z2439,Z2439⟩,(R Z3184 u30 30)⟩,⟨⟨Z818,(R Z5412 u56 56),Z818,Z818⟩,⟨(R u91 Z1598 91),(R (R Z6752 u10 10) u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2606,Z7475,Z2606,Z2606⟩,Z3317⟩,⟨⟨Z1013,Z5972,Z1013,Z1013⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R Z6912 u10 10) u74 74),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7773 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1040,(R (R Z6036 u10 10) u74 74),Z1040,Z1040⟩,⟨(R u101 Z1998 101),Z6942,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2837,(R Z7806 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z390,(R Z4023 u8 8),Z390,Z390⟩,⟨Z1236,(R (R Z6221 u10 10) u74 74),Z1236,Z1236⟩,⟨Z2333,(R (R Z7199 u10 10) u74 74),Z2333,Z2333⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z712,(R (R Z4899 u8 8) u56 56),Z712,Z712⟩,⟨(R u91 Z1429 91),(R Z6569 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2477,Z7366,Z2477,Z2477⟩,Z3233⟩,⟨⟨Z888,Z5735,Z888,Z888⟩,⟨Z1651,Z6789,Z1651,Z1651⟩,⟨Z2656,Z7533,Z2656,Z2656⟩,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3757,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1119 u21 21) u30 30),Z6067,(R (R Z1119 u21 21) u30 30),(R (R Z1119 u21 21) u30 30)⟩,⟨Z2117,Z6978,Z2117,Z2117⟩,⟨Z2889,Z7839,Z2889,Z2889⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4764 u8 8) u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6272,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2377,(R (R Z7234 u10 10) u74 74),Z2377,Z2377⟩,Z3100⟩,⟨⟨Z751,Z5026,Z751,Z751⟩,⟨(R u94 Z1530 94),(R Z6626 u104 104),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2545,Z7392,Z2545,Z2545⟩,Z3265⟩,⟨⟨Z932,(R (R Z5784 u36 36) u56 56),Z932,Z932⟩,⟨(R Z1787 u36 36),Z6826,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2692,Z7559,Z2692,Z2692⟩,Z3472⟩⟩,⟨⟨⟨Z174,Z3811,Z174,Z174⟩,⟨Z1137,Z6094,Z1137,Z1137⟩,⟨(R Z2220 u108 108),(R Z7015 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2930 121)⟩,⟨⟨Z596,(R (R Z4822 u8 8) u56 56),Z596,Z596⟩,⟨(R u91 Z1380 91),Z6337,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2420,(R (R (R Z7271 u10 10) u74 74) u104 104),Z2420,Z2420⟩,(R u121 Z3143 121)⟩,⟨⟨Z793,(R Z5294 u56 56),Z793,Z793⟩,⟨(R u27 Z1560 27),Z6719,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u98 Z2581 98),(R Z7453 u104 104),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3294⟩,⟨⟨Z992,Z5852,Z992,Z992⟩,⟨(R u37 Z1879 37),Z6875,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2738 101),Z7674,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3550⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3868,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1183,(R (R Z6185 u10 10) u74 74),Z1183,Z1183⟩,⟨(R u37 Z2281 37),(R (R Z7174 u10 10) u74 74),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z666 u69 69),(R (R Z4865 u8 8) u36 36),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1398 27),Z6381,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2443,Z7304,Z2443,Z2443⟩,(R u94 Z3193 94)⟩,⟨⟨Z823,Z5462,Z823,Z823⟩,⟨Z1626,(R (R Z6759 u10 10) u74 74),Z1626,Z1626⟩,⟨Z2621,Z7479,Z2621,Z2621⟩,Z3327⟩,⟨⟨Z1018,Z5984,Z1018,Z1018⟩,⟨(R u101 Z1939 101),(R (R Z6916 u10 10) u74 74),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2801,Z7783,Z2801,Z2801⟩,Z3614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33009 ok33009)
