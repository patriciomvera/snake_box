import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s34235 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1157564759124410560) (lf 8781695110963702595632) (lf 57349)) (node (lf 125906229436549) (lf 105565196386356) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325179) (lf 1044942873676283972) (lf 17114325179) (lf 17114325179)) (node (lf 1153045214564941984) (lf 7231862345302922264590) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 110512261111941) (lf 3473729) (lf 110512261111941) (lf 110512261111941)) (node (lf 3288703013) (lf 9150422815860589019164) (lf 3288703013) (lf 3288703013)) (node (lf 8486466154191170060422) (lf 9127460872) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899593) (lf 122056528871456) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 85231410240267290920763402) (lf 3441021) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 483379) (lf 8265105231896812109908) (lf 483379) (lf 483379)) (node (lf 134705007206597) (lf 8560280116893024223240) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023669) (lf 7305649328194964455450) (lf 2023669) (lf 2023669))) (node (node (lf 122606218076303) (lf 1008923970718318603) (lf 122606218076303) (lf 122606218076303)) (node (lf 12685107355) (lf 16577232932) (lf 12685107355) (lf 12685107355)) (node (lf 139103053766813) (lf 8560081960708442816524) (lf 139103053766813) (lf 139103053766813)) (node (lf 17114816747) (lf 1153009474127659040) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1335431) (lf 3244301) (lf 990899676335702084) (lf 1335431)) (node (lf 15503581351) (lf 16644636792) (lf 15503581351) (lf 15503581351)) (node (lf 106115691323553) (lf 999920075568562268) (lf 106115691323553) (lf 106115691323553)) (node (lf 7852564549) (lf 7231970431693979353102) (lf 7852564549) (lf 7852564549))) (node (node (lf 94568470126724) (lf 3244363) (lf 94568470126724) (lf 94568470126724)) (node (lf 103915728511117) (lf 9150539910550412492830) (lf 103915728511117) (lf 103915728511117)) (node (lf 12175328519692063621130) (lf 9445426594857286320136) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1925347) (lf 108863462883376) (lf 1925347) (lf 1925347))) (node (node (lf 33537319477275) (lf 13087703092) (lf 33537319477275) (lf 33537319477275)) (node (lf 1098981675520925874) (lf 806229004821676040) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1108003719927611542) (lf 8190993956846249820172) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007157) (lf 8781532969282489057306) (lf 2007157) (lf 2007157))) (node (node (lf 53330676293657) (lf 94568200896536) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723839311925) (lf 15570231400) (lf 68723839311925) (lf 68723839311925)) (node (lf 1826911) (lf 8560181039900245147660) (lf 1826911) (lf 1826911)) (node (lf 141304224719069) (lf 7231970443788607258660) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11074117765) (lf 3211553) (lf 1153030364848586822) (lf 11074117765)) (node (lf 97318121824393) (lf 6346391613663047041048) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602264933327044768) (lf 6051162634893771505672) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1892455) (lf 9445624756539425865742) (lf 1892455) (lf 1892455))) (node (node (lf 10109185075051814371347) (lf 3293533) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 131404458762415) (lf 8265096202707324796972) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695823) (lf 8781388844198808289288) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 13153992772) (lf 7449927727) (lf 7449927727))) (node (node (lf 103914654638221) (lf 878288799225069596) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564823) (lf 1112511162878771208) (lf 1564823) (lf 1564823)) (node (lf 1549304248956256280) (lf 140746884644876) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16443547861) (lf 7231862355198526914592) (lf 16443547861) (lf 16443547861))) (node (node (lf 864779649745649816) (lf 136349911810076) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139100906021021) (lf 98417028759584) (lf 139100906021021) (lf 139100906021021)) (node (lf 8265145767599913156766) (lf 84671925010446) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358887615) (lf 999889283538616356) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10134610055) (lf 3391797) (lf 1153043558988234832) (lf 10134610055)) (node (lf 8560118005452542083208) (lf 8265096191712208519192) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 125908377182341) (lf 6936615357632695353352) (lf 125908377182341) (lf 125908377182341)) (node (lf 1908841) (lf 103364428267546) (lf 1908841) (lf 1908841))) (node (node (lf 14429642887) (lf 3375473) (lf 14429642887) (lf 14429642887)) (node (lf 3288703017) (lf 9150539925943575281722) (lf 3288703017) (lf 3288703017)) (node (lf 16040714383) (lf 882780299124572168) (lf 16040714383) (lf 16040714383)) (node (lf 909361) (lf 17180917840) (lf 909361) (lf 909361))) (node (node (lf 34636696870927) (lf 1026927929504596020) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953526453) (lf 1152998479011143692) (lf 12953526453) (lf 12953526453)) (node (lf 16846119067) (lf 8781370831999322030092) (lf 16846119067) (lf 16846119067)) (node (lf 141303956283577) (lf 7305757417884556427296) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 55528894308389) (lf 117659019165736) (lf 55528894308389) (lf 55528894308389)) (node (lf 1564735) (lf 891809491229130800) (lf 1564735) (lf 1564735)) (node (lf 6510321745) (lf 7305604285601620901902) (lf 6510321745) (lf 6510321745)) (node (lf 8658067553) (lf 8560172052492199690288) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 155655) (lf 1157563659344150720) (lf 8781532987974186729532) (lf 155655)) (node (lf 8412526037914533249156) (lf 13423296570) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581121) (lf 1112519963132674118) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 8191093037137563779086) (lf 7181492323) (lf 7181492323))) (node (node (lf 900812293645844612) (lf 3195205) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 33538124849165) (lf 1135017067730141212) (lf 33538124849165) (lf 33538124849165)) (node (lf 128106595147913) (lf 130851011411976) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129425608) (lf 96768029491236) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 85232590957989897410068490) (lf 3383707) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1532083) (lf 9298167936022699835476) (lf 1532083) (lf 1532083)) (node (lf 134154714497220) (lf 8781650052977196253192) (lf 134154714497220) (lf 134154714497220)) (node (lf 2007219) (lf 6936768489915630878746) (lf 2007219) (lf 2007219))) (node (node (lf 8191075032088930599054) (lf 1135030264486920288) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16845889723) (lf 16577495108) (lf 16845889723) (lf 16845889723)) (node (lf 123709890863261) (lf 8117414146134136815628) (lf 123709890863261) (lf 123709890863261)) (node (lf 9372081034554964132026) (lf 9445723845626832846880) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1597603) (lf 3162383) (lf 8191345268403510935620) (lf 1597603)) (node (lf 22542605918217) (lf 125358553464916) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197728441) (lf 1153043562411065438) (lf 141300197728441) (lf 141300197728441)) (node (lf 128108474425509) (lf 7305793436785970806798) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 918828892453707908) (lf 3211601) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26941189316623) (lf 7896071247040891846696) (lf 26941189316623) (lf 26941189316623)) (node (lf 1925325) (lf 720650712538939400) (lf 1925325) (lf 1925325)) (node (lf 876589) (lf 127555160834096) (lf 876589) (lf 876589))) (node (node (lf 51131384569883) (lf 14228676692) (lf 51131384569883) (lf 51131384569883)) (node (lf 466983) (lf 1112479277041090568) (lf 466983) (lf 466983)) (node (lf 8120885333) (lf 84671790792716) (lf 8120885333) (lf 8120885333)) (node (lf 8121131061) (lf 8560181047596826542106) (lf 8121131061) (lf 8121131061))) (node (node (lf 10625756967207516225560) (lf 13423018008) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 95507501207548606221221916) (lf 15972884590) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 69825498701855) (lf 1044912086343876620) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153060609606975676) (lf 7305793448880598712356) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1006706695) (lf 3195173) (lf 9445723866517553774662) (lf 1006706695)) (node (lf 97318121808009) (lf 8264916047727113371672) (lf 97318121808009) (lf 97318121808009)) (node (lf 680003) (lf 7305541231908302716936) (lf 680003) (lf 680003)) (node (lf 128108608643271) (lf 1152999578523009038) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 945853788618670227) (lf 3318163) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12819226767) (lf 9298167914032467279916) (lf 12819226767) (lf 12819226767)) (node (lf 5436465167) (lf 7305703361494888349704) (lf 5436465167) (lf 5436465167)) (node (lf 140203773485287) (lf 130855037943876) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 846764701413228684) (lf 878296495940796446) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 2023575) (lf 1112467182681440268) (lf 2023575) (lf 2023575)) (node (lf 8255152219) (lf 7231817308207136849932) (lf 8255152219) (lf 8255152219)) (node (lf 991351) (lf 8191093047033168429088) (lf 991351) (lf 991351))) (node (node (lf 1008911880453079192) (lf 95668115193886) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115557073053) (lf 891811143516471332) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371950412022486253726) (lf 103363622961166) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 140203773386943) (lf 8781641061171104284708) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 8560289170271767347292) (lf 13356032135)) (node (lf 12550791341) (lf 8412724187497681911832) (lf 12550791341) (lf 12550791341)) (node (lf 8412670170696942895236) (lf 8117206978352254140424) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121032807) (lf 120956614574106) (lf 8121032807) (lf 8121032807))) (node (node (lf 2214797321) (lf 3506547) (lf 2214797321) (lf 2214797321)) (node (lf 97318524526761) (lf 1117002671636545600) (lf 97318524526761) (lf 97318524526761)) (node (lf 102157552558725185994768402) (lf 9445615746041636225032) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1056873) (lf 127558247841886) (lf 1056873) (lf 1056873))) (node (node (lf 86441664369572614550798358) (lf 1144021520219095098) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953526441) (lf 806241099852414990) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057749) (lf 7231862344203410636812) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315284664) (lf 8117450185926272122912) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88255274414894044227608580) (lf 102266124582956) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523358271) (lf 990888683031461936) (lf 8523358271) (lf 8523358271)) (node (lf 53332555735073) (lf 6493974567954688507918) (lf 53332555735073) (lf 53332555735073)) (node (lf 8657838145) (lf 8560181059691454447664) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 8781541995173441486908) (lf 548883)) (node (lf 3154452519) (lf 138550948364346) (lf 3154452519) (lf 3154452519)) (node (lf 70922862567473) (lf 122057803939920) (lf 70922862567473) (lf 70922862567473)) (node (lf 15772475619) (lf 6936768483318561112078) (lf 15772475619) (lf 15772475619))) (node (node (lf 106507) (lf 3342661) (lf 106507) (lf 106507)) (node (lf 11879686309) (lf 7822194193255813709854) (lf 11879686309) (lf 11879686309)) (node (lf 1044945627757707400) (lf 6936669400828223897608) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117020815994978472) (lf 11006509092) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 120409073901723) (lf 3539327) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538930286629) (lf 8486529212276024311894) (lf 33538930286629) (lf 33538930286629)) (node (lf 6376054867) (lf 78074720927756) (lf 6376054867) (lf 6376054867)) (node (lf 2023603) (lf 8191147086930162090010) (lf 2023603) (lf 2023603))) (node (node (lf 8191210140077751713934) (lf 1135032463510175844) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738222026805) (lf 974928) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053717661) (lf 882782498147827724) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067517) (lf 9445777888822361391136) (lf 8658067517) (lf 8658067517)))) (node (node (node (lf 2483101701) (lf 3326223) (lf 8781650085962545086532) (lf 2483101701)) (node (lf 57727112224777) (lf 138552827412566) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115288670369) (lf 1112519965414375528) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108474179749) (lf 8560172033800502018062) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9961593105863866925062) (lf 3195219) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 91277957943850287122137102) (lf 9150539916047970631720) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1794243) (lf 8781370829800298774536) (lf 1794243) (lf 1794243)) (node (lf 827437) (lf 108864268189756) (lf 827437) (lf 827437))) (node (node (lf 51131384569869) (lf 15436636262) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564857) (lf 1112496869227397128) (lf 1564857) (lf 1564857)) (node (lf 8120885273) (lf 103363488743436) (lf 8120885273) (lf 8120885273)) (node (lf 7852433461) (lf 1044919782925271066) (lf 7852433461) (lf 7852433461))) (node (node (lf 123705863954589) (lf 136349643374616) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557187765) (lf 846775146571595802) (lf 106115557187765) (lf 106115557187765)) (node (lf 105784551419033653416149022) (lf 8781641047976964751372) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2089087) (lf 8781532974780047196196) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1543626759) (lf 3424553) (lf 9445777909713082318918) (lf 1543626759)) (node (lf 128104447385737) (lf 9297969744653746339864) (lf 128104447385737) (lf 128104447385737)) (node (lf 1859779) (lf 8559919828922833928200) (lf 1859779) (lf 1859779)) (node (lf 131407143526599) (lf 8781650056275731136526) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10268893331) (lf 3408231) (lf 10268893331) (lf 10268893331)) (node (lf 131404458745999) (lf 900825490267832366) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449862223) (lf 8560081958509419560968) (lf 7449862223) (lf 7449862223)) (node (lf 1144045712696983726) (lf 122059079008326) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 990895282651873420) (lf 1116999921246863400) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 3825639465) (lf 1112485874379390988) (lf 3825639465) (lf 3825639465)) (node (lf 14967087323) (lf 8559982881516640485388) (lf 14967087323) (lf 14967087323)) (node (lf 2040055) (lf 7305703374689027883040) (lf 2040055) (lf 2040055))) (node (node (lf 11208532131) (lf 125354929586206) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971885) (lf 90167940087844) (lf 139100905971885) (lf 139100905971885)) (node (lf 70925010329693) (lf 120955809267726) (lf 70925010329693) (lf 70925010329693)) (node (lf 2105473) (lf 9445804912619148918820) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1188972292462395396) (lf 3522875) (lf 9445777921807710224476) (lf 1188972292462395396)) (node (lf 15772115119) (lf 9150359765465805717532) (lf 15772115119) (lf 15772115119)) (node (lf 12027664488512300269574) (lf 9445372551661757775880) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66527500738601) (lf 140747824168986) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 828750302635278472) (lf 3424633) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 864788446912544936) (lf 9298276011418640646208) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698602707) (lf 8781541966586139164680) (lf 14698602707) (lf 14698602707)) (node (lf 1056817) (lf 140753461313646) (lf 1056817) (lf 1056817))) (node (node (lf 122606352326811) (lf 1135014321366990912) (lf 122606352326811) (lf 122606352326811)) (node (lf 16711622825) (lf 98415820800014) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441861204) (lf 8191093036038052151308) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8523849851) (lf 9445615759235775758368) (lf 8523849851) (lf 8523849851))) (node (node (lf 99517413531813) (lf 117659287601196) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341871) (lf 1112519962461585468) (lf 8523341871) (lf 8523341871)) (node (lf 8657838113) (lf 720654011073822734) (lf 8657838113) (lf 8657838113)) (node (lf 141304358969569) (lf 1044931877553176624) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 8191246189211708604484) (lf 1204357)) (node (lf 15503532199) (lf 14362935382) (lf 15503532199) (lf 15503532199)) (node (lf 96718788228421268019740704) (lf 130853897093200) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 6778806341) (lf 8117360104038119899150) (lf 6778806341) (lf 6778806341))) (node (node (lf 1206980094170578948) (lf 3260743) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11611185293) (lf 900815593589293086) (lf 11611185293) (lf 11611185293)) (node (lf 876623) (lf 8117261021547782684680) (lf 876623) (lf 876623)) (node (lf 1007723) (lf 130852890460196) (lf 1007723) (lf 1007723))) (node (node (lf 981886983818403986) (lf 13087604776) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103916265447589) (lf 806222407751811080) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631447) (lf 7231763265011608305676) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859795) (lf 7305793443383040573466) (lf 1859795) (lf 1859795))) (node (node (lf 53328528793629) (lf 1135043458626453624) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570860085) (lf 14899634270) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298167940976811344028) (lf 9445615748240659480588) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 114852675792889672658288700) (lf 792723699739787300) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630814725) (lf 3277083) (lf 990900775847329862) (lf 4630814725)) (node (lf 89464347826477860678582280) (lf 139653010145376) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7121298999747529801888) (lf 5239505895649074839560) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1044961022799544484) (lf 8117459183229922230286) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 113260302033030) (lf 3178845) (lf 113260302033030) (lf 113260302033030)) (node (lf 16040468655) (lf 8412526040109193527340) (lf 16040468655) (lf 16040468655)) (node (lf 14832738501) (lf 7305649318299359805448) (lf 14832738501) (lf 14832738501)) (node (lf 1957999) (lf 127555966140476) (lf 1957999) (lf 1957999))) (node (node (lf 121506840682651) (lf 878287699444989976) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564851) (lf 98415418146824) (lf 1564851) (lf 1564851)) (node (lf 8120967193) (lf 120955675049996) (lf 8120967193) (lf 8120967193)) (node (lf 16712114357) (lf 8781650062872800903194) (lf 16712114357) (lf 16712114357))) (node (node (lf 106113677893785) (lf 105563585773596) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399665309) (lf 1112511164086730778) (lf 103916399665309) (lf 103916399665309)) (node (lf 123710025162911) (lf 9445732841830971326476) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304358985967) (lf 8191246171619522560036) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 9597689991) (lf 3457327) (lf 1071977664975962192) (lf 9597689991)) (node (lf 128105521160329) (lf 1008916277895102488) (lf 128105521160329) (lf 128105521160329)) (node (lf 1459221259480481796) (lf 5682236760618164142088) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9076870068535266394278) (lf 9445804900524521013262) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10671546515) (lf 3244397) (lf 10671546515) (lf 10671546515)) (node (lf 3288719405) (lf 1144024268192858158) (lf 3288719405) (lf 3288719405)) (node (lf 16040714439) (lf 8117414143935113560072) (lf 16040714439) (lf 16040714439)) (node (lf 9372022478413690945710) (lf 14764703824) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 52229017165851) (lf 1026927928967725100) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362543129) (lf 1071933684510515212) (lf 4362543129) (lf 4362543129)) (node (lf 14967070931) (lf 720652911562194956) (lf 14967070931) (lf 14967070931)) (node (lf 2039929) (lf 8560081971703559094304) (lf 2039929) (lf 2039929))) (node (node (lf 1859747) (lf 94569274638376) (lf 1859747) (lf 1859747)) (node (lf 9298023808194401697964) (lf 1071955128611618852) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6510338081) (lf 140747018862606) (lf 6510338081) (lf 6510338081)) (node (lf 8658083937) (lf 7305793455477668479024) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 92919001325703) (lf 3350935) (lf 92919001325703) (lf 92919001325703)) (node (lf 128655344107682) (lf 6862999529118679597084) (lf 128655344107682) (lf 128655344107682)) (node (lf 118210990497927) (lf 96766150443016) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108608659625) (lf 107762877497376) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 828750302635278472) (lf 3219847) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105564995961000) (lf 1117015866312949856) (lf 105564995961000) (lf 105564995961000)) (node (lf 51132995625029) (lf 1044909887320621064) (lf 51132995625029) (lf 51132995625029)) (node (lf 13577380159482652917808) (lf 8117288053041151606810) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 122606352326799) (lf 1008922877850550356) (lf 122606352326799) (lf 122606352326799)) (node (lf 11585104751533025091634) (lf 1112519959374577678) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12839492374438441811996) (lf 7305703363693911605260) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17114833147) (lf 990879885126402080) (lf 17114833147) (lf 17114833147))) (node (node (lf 125906229469349) (lf 138550008840236) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575583) (lf 107764152664132) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490593) (lf 8781370833098833657870) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224751809) (lf 8781641067768174051376) (lf 141304224751809) (lf 141304224751809)))))) (node (node (node (node (node (lf 155653) (lf 9482770506747171569856) (lf 9445777897618454413360) (lf 155653)) (node (lf 6641602578041397330052) (lf 13423247412) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819226783) (lf 1071964475467087940) (lf 12819226783) (lf 12819226783)) (node (lf 140752589668512) (lf 7305649321597894688782) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 110512261243017) (lf 3522881) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538393350157) (lf 9297996768450533867548) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486466157489704943750) (lf 120955406614536) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899561) (lf 127554087092256) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 85232590831888008332066826) (lf 3473789) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 417827) (lf 9150548947436481200212) (lf 417827) (lf 417827)) (node (lf 1098999269653364932) (lf 8781641045777941495816) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056437) (lf 738675006653104154) (lf 2056437) (lf 2056437))) (node (node (lf 122606218043535) (lf 1144031966183538774) (lf 122606218043535) (lf 122606218043535)) (node (lf 16845873339) (lf 12013928496) (lf 16845873339) (lf 16845873339)) (node (lf 123709890928845) (lf 8781442889593360089100) (lf 123709890928845) (lf 123709890928845)) (node (lf 17114816731) (lf 8191345248612301635616) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1597575) (lf 3260685) (lf 999906875724660804) (lf 1597575)) (node (lf 15503515783) (lf 16913072252) (lf 15503515783) (lf 15503515783)) (node (lf 141300197744817) (lf 1071977665580089436) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852564517) (lf 7305757407988951777294) (lf 7852564517) (lf 7852564517))) (node (node (lf 112160656171140) (lf 3260747) (lf 112160656171140) (lf 112160656171140)) (node (lf 103915460010125) (lf 8412724190796216795166) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695949) (lf 6051252706886319079432) (lf 1695949) (lf 1695949)) (node (lf 2056427) (lf 11811815472) (lf 2056427) (lf 2056427))) (node (node (lf 51129505521691) (lf 13087752250) (lf 51129505521691) (lf 51129505521691)) (node (lf 1098979476296319140) (lf 720650710592782344) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1108007568553853078) (lf 8559928838321111941132) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389599349) (lf 891797393983979546) (lf 8389599349) (lf 8389599349))) (node (node (lf 10625612834976808796184) (lf 98966247473176) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723839311917) (lf 16577790056) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332690034775) (lf 8781541968785162420236) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304224719037) (lf 7305757420083579682852) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13221601413) (lf 3244321) (lf 8191345269503022563398) (lf 13221601413)) (node (lf 128104984289447) (lf 8412471985918548705304) (lf 128104984289447) (lf 128104984289447)) (node (lf 9445602263833815416992) (lf 6493884492663606050824) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029942616135) (lf 990869989521752078) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10403111059) (lf 3342685) (lf 10403111059) (lf 10403111059)) (node (lf 131403519221903) (lf 9150539918246993887276) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465223) (lf 9445471630853560107016) (lf 5436465223) (lf 5436465223)) (node (lf 8523735087) (lf 120959433146436) (lf 8523735087) (lf 8523735087))) (node (node (lf 121506840682637) (lf 878300893853155356) (lf 121506840682637) (lf 121506840682637)) (node (lf 2023615) (lf 1044909887320383496) (lf 2023615) (lf 2023615)) (node (lf 1794139) (lf 5903651734897633214476) (lf 1794139) (lf 1794139)) (node (lf 16443547829) (lf 7305649331493499338784) (lf 16443547829) (lf 16443547829))) (node (node (lf 1008894837821505688) (lf 138548935098396) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557138605) (lf 87968916832288) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918371161194654) (lf 87970459942926) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358756543) (lf 1044925280483409956) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 11208351879) (lf 3424565) (lf 1071984262045827152) (lf 11208351879)) (node (lf 8560118009301034123400) (lf 9150539907251877609496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8412670172896167502018) (lf 7231763262812585050120) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274597) (lf 107762474844186) (lf 7047274597) (lf 7047274597))) (node (node (lf 7895918115861830975622) (lf 3482023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362477613) (lf 963880284305670208) (lf 4362477613) (lf 4362477613)) (node (lf 6510223439) (lf 8191237149027105013768) (lf 6510223439) (lf 6510223439)) (node (lf 7449944145) (lf 122060555403356) (lf 7449944145) (lf 7449944145))) (node (node (lf 52228882915343) (lf 1116999922052169780) (lf 52228882915343) (lf 52228882915343)) (node (lf 12416622761) (lf 1152998479011700748) (lf 12416622761) (lf 12416622761)) (node (lf 1810525) (lf 9445453618654073847820) (lf 1810525) (lf 1810525)) (node (lf 141303956185273) (lf 8117414157129253093408) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 55528894341157) (lf 123156577386536) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592315) (lf 96762392371248) (lf 4362592315) (lf 4362592315)) (node (lf 8657838173) (lf 693632413309550606) (lf 8657838173) (lf 8657838173)) (node (lf 8658067521) (lf 8781532981377116962864) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 286727) (lf 3162371) (lf 8117459208518689669180) (lf 286727)) (node (lf 8412526040113556504708) (lf 116560715481146) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738356260897) (lf 1153030368271532102) (lf 35738356260897) (lf 35738356260897)) (node (lf 15504023779) (lf 8560027918612425900046) (lf 15504023779) (lf 15504023779))) (node (node (lf 7379454317793297612932) (lf 3227973) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4094009381) (lf 9372080982320913285148) (lf 4094009381) (lf 4094009381)) (node (lf 128106595131529) (lf 140746616209416) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020816129425576) (lf 103365099356196) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 87421711769747) (lf 3408255) (lf 87421711769747) (lf 87421711769747)) (node (lf 1466531) (lf 9298185950421209350228) (lf 1466531) (lf 1466531)) (node (lf 1098999269653364932) (lf 8781695088973470040072) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056439) (lf 7231916395095520575514) (lf 2056439) (lf 2056439))) (node (node (lf 8191210140627843104918) (lf 1144037463741677664) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16845856923) (lf 13289021510) (lf 16845856923) (lf 16845856923)) (node (lf 139103322218653) (lf 8560136003903971360780) (lf 139103322218653) (lf 139103322218653)) (node (lf 2072701) (lf 8560289137286418513952) (lf 2072701) (lf 2072701)))) (node (node (node (lf 873787397950718084) (lf 3211535) (lf 8560280149878373056580) (lf 873787397950718084)) (node (lf 26940786647049) (lf 138552693194836) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115557105825) (lf 1153057309192093790) (lf 106115557105825) (lf 106115557105825)) (node (lf 125909316706469) (lf 882783597659455502) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1171471) (lf 3244369) (lf 1171471) (lf 1171471)) (node (lf 61026184060943) (lf 1026930677478359080) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695939) (lf 8117288043145546956808) (lf 1695939) (lf 1695939)) (node (lf 8389484645) (lf 130853695766576) (lf 8389484645) (lf 8389484645))) (node (node (lf 33537319477261) (lf 14362894422) (lf 33537319477261) (lf 33537319477261)) (node (lf 516135) (lf 806241099449761800) (lf 516135) (lf 516135)) (node (lf 5839167513) (lf 87970325725196) (lf 5839167513) (lf 5839167513)) (node (lf 8389566565) (lf 8781541976481743814682) (lf 8389566565) (lf 8389566565))) (node (node (lf 10625756967207516209176) (lf 116558433779736) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95509714830349899919622172) (lf 16577839214) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 52232909938719) (lf 1071933684510752780) (lf 52232909938719) (lf 52232909938719)) (node (lf 1153060609606779068) (lf 882795692287361060) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1543577607) (lf 3227941) (lf 8560289158177139441734) (lf 1543577607)) (node (lf 128104984289445) (lf 9150359763266782461976) (lf 128104984289445) (lf 128104984289445)) (node (lf 1614019) (lf 630578719991365640) (lf 1614019) (lf 1614019)) (node (lf 131407277777095) (lf 8560280120191559106574) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2080579607) (lf 3342687) (lf 2080579607) (lf 2080579607)) (node (lf 16040583343) (lf 9298185928430976794668) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 792708306576998408) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452463) (lf 140750642741316) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 990879889489084556) (lf 878300893987373086) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9076653869361316282518) (lf 12013633548) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6241869851) (lf 693631313797922828) (lf 6241869851) (lf 6241869851)) (node (lf 1040503) (lf 8560027928508030550048) (lf 1040503) (lf 1040503))) (node (node (lf 1008911880453062808) (lf 105563719991326) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 139101174472877) (lf 1112497970618089508) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843297) (lf 107761669537806) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106302) (lf 8781650068370359042084) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 7305658333200028598407) (lf 3473719) (lf 8781650099156684619868) (lf 7305658333200028598407)) (node (lf 15772016813) (lf 9150593950447406153752) (lf 15772016813) (lf 15772016813)) (node (lf 8412670172895966150788) (lf 8190993954647226564616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274537) (lf 122056126218266) (lf 7047274537) (lf 7047274537))) (node (node (lf 3825410057) (lf 3252619) (lf 3825410057) (lf 3825410057)) (node (lf 106114751783085) (lf 9150593972437638709312) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430150867) (lf 891787498379329544) (lf 14430150867) (lf 14430150867)) (node (lf 860241) (lf 130856782774366) (lf 860241) (lf 860241))) (node (node (lf 88521357615255) (lf 109964250579008) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953526425) (lf 1112485874513608718) (lf 12953526425) (lf 12953526425)) (node (lf 53332555767837) (lf 7305649320498383061004) (lf 53332555767837) (lf 53332555767837)) (node (lf 1121531563521933496) (lf 8191237162221244547104) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 99517145063587) (lf 105564659515436) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228341791) (lf 1112510066051481648) (lf 4228341791) (lf 4228341791)) (node (lf 70925010313249) (lf 6936696425724523053070) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304359002361) (lf 8781541988576371720240) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 8781695117560772362300) (lf 548899)) (node (lf 6912548903) (lf 13423345728) (lf 6912548903) (lf 6912548903)) (node (lf 70922862469153) (lf 135804584968272) (lf 70922862469153) (lf 70922862469153)) (node (lf 15504007331) (lf 7231916388498450808846) (lf 15504007331) (lf 15504007331))) (node (node (lf 122891) (lf 3162439) (lf 122891) (lf 122891)) (node (lf 12685025453) (lf 8264916051025648255006) (lf 12685025453) (lf 12685025453)) (node (lf 127556839325832) (lf 7231817306008113594376) (lf 127556839325832) (lf 127556839325832)) (node (lf 1925227) (lf 120957285662756) (lf 1925227) (lf 1925227))) (node (node (lf 837756402579759250) (lf 13087473688) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 93091568025198314593337380) (lf 9298276029010826690656) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376054855) (lf 5903597691702104670220) (lf 6376054855) (lf 6376054855)) (node (lf 2056419) (lf 8560081968405024210970) (lf 2056419) (lf 2056419))) (node (node (lf 1318945) (lf 1144039662764933220) (lf 1318945) (lf 1318945)) (node (lf 35738222026797) (lf 2023504) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053652125) (lf 8191237151226128269324) (lf 139103053652125) (lf 139103053652125)) (node (lf 70926889361469) (lf 6936768495413189017636) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 4630585349) (lf 3391763) (lf 8781695121958818873412) (lf 4630585349)) (node (lf 57727649128457) (lf 139652339056726) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197695665) (lf 1153049059969204328) (lf 141300197695665) (lf 141300197695665)) (node (lf 134705543946405) (lf 8781532962685419290638) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 9961593105864873598986) (lf 3211609) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11879702695) (lf 8265105207707556298792) (lf 11879702695) (lf 11879702695)) (node (lf 1925315) (lf 9445453616455050592264) (lf 1925315) (lf 1925315)) (node (lf 1024045) (lf 12617121852) (lf 1024045) (lf 1024045))) (node (node (lf 10478020867438799962124) (lf 16644595832) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1515687) (lf 891787497708085256) (lf 1515687) (lf 1515687)) (node (lf 8120967253) (lf 107761535320076) (lf 8120967253) (lf 8120967253)) (node (lf 16980582645) (lf 1071941381092147226) (lf 16980582645) (lf 16980582645))) (node (node (lf 106113677910169) (lf 138548666662936) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557187757) (lf 98416626106394) (lf 106115557187757) (lf 106115557187757)) (node (lf 105785658228184424664121374) (lf 9445723834631716569100) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 115457138711704186634747966) (lf 9445615761434799013924) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 2617368583) (lf 3457321) (lf 9445804931310846591046) (lf 2617368583)) (node (lf 101716705222793) (lf 900825488791437336) (lf 101716705222793) (lf 101716705222793)) (node (lf 1613893) (lf 8781280757807751200776) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 9445732842930482954254) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10671562903) (lf 3424615) (lf 10671562903) (lf 10671562903)) (node (lf 8781505959783715618958) (lf 963880283097710638) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6375989263) (lf 8781442887394336833544) (lf 6375989263) (lf 6375989263)) (node (lf 1076488969238724782) (lf 127556637229126) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 990895282853224588) (lf 1135014319756378152) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 3825639449) (lf 891789696731340812) (lf 3825639449) (lf 3825639449)) (node (lf 14832853203) (lf 6493974566855176880140) (lf 14832853203) (lf 14832853203)) (node (lf 2089207) (lf 792721500716531744) (lf 2089207) (lf 2089207))) (node (node (lf 1351843) (lf 136350046027806) (lf 1351843) (lf 1351843)) (node (lf 139100905971869) (lf 135800692539428) (lf 139100905971869) (lf 139100905971869)) (node (lf 53332690051105) (lf 122055320911886) (lf 53332690051105) (lf 53332690051105)) (node (lf 8658083965) (lf 7305757426680649449520) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 9740061028098481635332) (lf 3195197) (lf 8781695136252470034526) (lf 9740061028098481635332)) (node (lf 102266259734690) (lf 9297933718055750565916) (lf 102266259734690) (lf 102266259734690)) (node (lf 12027736546106338197510) (lf 84671522357256) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8121032745) (lf 90170691190816) (lf 8121032745) (lf 8121032745))) (node (node (lf 87971199107208) (lf 3449251) (lf 87971199107208) (lf 87971199107208)) (node (lf 864788446912544936) (lf 1008923977697722454) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430134419) (lf 9445624753240890982408) (lf 14430134419) (lf 14430134419)) (node (lf 663601) (lf 6493974574551758274586) (lf 663601) (lf 663601))) (node (node (lf 88521357582479) (lf 123158725681248) (lf 88521357582479) (lf 88521357582479)) (node (lf 16711622809) (lf 135799216144398) (lf 16711622809) (lf 16711622809)) (node (lf 12839366271999406669852) (lf 8781388846397831544844) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389615707) (lf 891800692518862880) (lf 8389615707) (lf 8389615707))) (node (node (lf 95119098552453) (lf 123156845821996) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341855) (lf 891820483057057843) (lf 8523341855) (lf 8523341855)) (node (lf 70925010214945) (lf 8117288046444081840142) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304358969537) (lf 1071953475720052784) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 8560181070686570725444) (lf 1335429)) (node (lf 11745419427) (lf 15034024032) (lf 11745419427) (lf 11745419427)) (node (lf 96718788228420168508112928) (lf 135805658841168) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 7047258181) (lf 8191147080333092323342) (lf 7047258181) (lf 7047258181))) (node (node (lf 1206988890263601156) (lf 3342663) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12684992653) (lf 963880282023968798) (lf 12684992653) (lf 12684992653)) (node (lf 876635) (lf 8191047997842755108872) (lf 876635) (lf 876635)) (node (lf 16040943843) (lf 140748495257636) (lf 16040943843) (lf 16040943843))) (node (node (lf 981886983952621714) (lf 11543273516) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 134702859460773) (lf 1112467182413004808) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976533143) (lf 7305550241306580729868) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859763) (lf 882790194729222170) (lf 1859763) (lf 1859763))) (node (node (lf 53328528793625) (lf 85772107743256) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860061) (lf 16577708126) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298167940976811278492) (lf 891789697402585100) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224768221) (lf 8117360116132747804708) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 9463472261) (lf 3490077) (lf 999907975236288582) (lf 9463472261)) (node (lf 89464347826477860678565896) (lf 136354743648356) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 9445602264933595545776) (lf 76974940848136) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003056068993060733092) (lf 8191246159524894654478) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 113261375774854) (lf 3195229) (lf 113261375774854) (lf 113261375774854)) (node (lf 97318524477583) (lf 8412580083304722071596) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758931085) (lf 738665111048454152) (lf 13758931085) (lf 13758931085)) (node (lf 7449960551) (lf 130854501072956) (lf 7449960551) (lf 7449960551))) (node (node (lf 103914386186381) (lf 954870333587488792) (lf 103914386186381) (lf 103914386186381)) (node (lf 1466535) (lf 74774777298952) (lf 1466535) (lf 1466535)) (node (lf 1549304248956272724) (lf 122055186694156) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16980549861) (lf 9445777885523826507802) (lf 16980549861) (lf 16980549861))) (node (node (lf 123705863938201) (lf 13423050780) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100906021045) (lf 882793492458659872) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202833862815) (lf 8781695091172493295628) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358985951) (lf 8781541981979301953572) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 10134560903) (lf 3522863) (lf 1153042459476590672) (lf 10134560903)) (node (lf 6789194545579406164104) (lf 1117002668952191000) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 11953940565910645915652) (lf 5903597689503081414664) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076843046387410583718) (lf 87971265249306) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14429642899) (lf 3309933) (lf 14429642899) (lf 14429642899)) (node (lf 35737416622121) (lf 8412580087702768582708) (lf 35737416622121) (lf 35737416622121)) (node (lf 13893165199) (lf 8560136001704948105224) (lf 13893165199) (lf 13893165199)) (node (lf 909417) (lf 14898937936) (lf 909417) (lf 909417))) (node (node (lf 18144022421519) (lf 1116987273641484332) (lf 18144022421519) (lf 18144022421519)) (node (lf 8120705081) (lf 1071955127001006092) (lf 8120705081) (lf 8120705081)) (node (lf 16846151899) (lf 8117288045344570212364) (lf 16846151899) (lf 16846151899)) (node (lf 8658034793) (lf 8781442900588476366880) (lf 8658034793) (lf 8658034793))) (node (node (lf 1351717) (lf 95668786282536) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401697948) (lf 1071946879254511652) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010329681) (lf 6051225688587089690638) (lf 70925010329681) (lf 70925010329681)) (node (lf 8658083905) (lf 882802289357127728) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 110511187370119) (lf 3375425) (lf 110511187370119) (lf 110511187370119)) (node (lf 128655344124066) (lf 7084360458003596869660) (lf 128655344124066) (lf 128655344124066)) (node (lf 8486466157489772093634) (lf 103363220307976) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835915977) (lf 108862389141536) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 101165808427144) (lf 3375485) (lf 101165808427144) (lf 101165808427144)) (node (lf 105564995944616) (lf 1035953272043389028) (lf 105564995944616) (lf 105564995944616)) (node (lf 6241820741) (lf 1071931485487497224) (lf 6241820741) (lf 6241820741)) (node (lf 1007733) (lf 8560009910810986151962) (lf 1007733) (lf 1007733))) (node (node (lf 122608365609119) (lf 1117009268907638868) (lf 122608365609119) (lf 122608365609119)) (node (lf 94905178124558541550665754) (lf 12013748250) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890978005) (lf 792710505600253964) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599019) (lf 999887084515360800) (lf 16980599019) (lf 16980599019))) (node (node (lf 99517413499013) (lf 105564793733166) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114341567) (lf 135802840023108) (lf 17114341567) (lf 17114341567)) (node (lf 141302345474209) (lf 9445453619753585475598) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224555201) (lf 9445723854422925869104) (lf 141304224555201) (lf 141304224555201)))))) (node (node (node (node (node (lf 548869) (lf 1157564759124213952) (lf 7305793462074738245692) (lf 548869)) (node (lf 8412526040113757855906) (lf 123157382692916) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325167) (lf 108863664291910) (lf 17114325167) (lf 17114325167)) (node (lf 140752589652128) (lf 738668409583337486) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 756688309476966532) (lf 3547567) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4094042157) (lf 9298023790048298139676) (lf 4094042157) (lf 4094042157)) (node (lf 128106595147973) (lf 122054918258696) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 130852622024736) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 85232590957989897477251082) (lf 3539325) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 417811) (lf 8412724220483030745172) (lf 417811) (lf 417811)) (node (lf 120960574963908) (lf 9445723832432693313544) (lf 120960574963908) (lf 120960574963908)) (node (lf 2007267) (lf 8191093043734633545754) (lf 2007267) (lf 2007267))) (node (node (lf 122608365592719) (lf 1026943873429831776) (lf 122608365592719) (lf 122608365592719)) (node (lf 138001394393243) (lf 16577331248) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218709) (lf 7231970430594467725324) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816699) (lf 8560280130087163756576) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1335443) (lf 3293453) (lf 1044942872669454404) (lf 1335443)) (node (lf 8486285992611741450374) (lf 17047289982) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197744801) (lf 1112516666208354398) (lf 141300197744801) (lf 141300197744801)) (node (lf 6778560549) (lf 8560136005003482988558) (lf 6778560549) (lf 6778560549))) (node (node (lf 112161729912964) (lf 3342667) (lf 112161729912964) (lf 112161729912964)) (node (lf 846773498580074636) (lf 8486276985408123666472) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679555) (lf 6936696422425988169736) (lf 1679555) (lf 1679555)) (node (lf 876645) (lf 120958090969136) (lf 876645) (lf 876645))) (node (node (lf 33537051025421) (lf 13087801408) (lf 33537051025421) (lf 33537051025421)) (node (lf 1098981675319574692) (lf 720650715156185096) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076798001593970114710) (lf 8781289767206029213708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131109) (lf 8117459189826991996954) (lf 8121131109) (lf 8121131109))) (node (node (lf 10625756950164884652056) (lf 102264782405656) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570810925) (lf 15972810803) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701911) (lf 9445624755439914237964) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224522429) (lf 8117414159328276348964) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13221798021) (lf 3277089) (lf 8560280150977884684358) (lf 13221798021)) (node (lf 128104447402121) (lf 9150341748868272947224) (lf 128104447402121) (lf 128104447402121)) (node (lf 565315) (lf 6936606350433440595976) (lf 565315) (lf 565315)) (node (lf 108203214782563847118798886) (lf 1044913185855504398) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14161207443) (lf 3162463) (lf 14161207443) (lf 14161207443)) (node (lf 11745419407) (lf 9298113870836938735660) (lf 11745419407) (lf 11745419407)) (node (lf 6376005711) (lf 6936768480020026228744) (lf 6376005711) (lf 6376005711)) (node (lf 69826438291503) (lf 122058944790596) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 121508719763613) (lf 963877533110681628) (lf 121508719763613) (lf 121508719763613)) (node (lf 1368215) (lf 1044909888327450632) (lf 1368215) (lf 1368215)) (node (lf 6376104027) (lf 6051225687487578062860) (lf 6376104027) (lf 6376104027)) (node (lf 16443416757) (lf 738678305187987488) (lf 16443416757) (lf 16443416757))) (node (node (lf 8265006124671624773784) (lf 92369580261406) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557138589) (lf 135800424103968) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161129118) (lf 90169483231246) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 140204578824415) (lf 1071946878650286116) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 1153049056546455632) (lf 13355835527)) (node (lf 8560118009301034107016) (lf 8265105198911463276568) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7822338331541218279556) (lf 7305550239107557474312) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500755045) (lf 108861986488346) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1253401) (lf 3539313) (lf 1253401) (lf 1253401)) (node (lf 4362477609) (lf 1008916280579457088) (lf 4362477609) (lf 4362477609)) (node (lf 184724396580942) (lf 8560172030501967134728) (lf 184724396580942) (lf 184724396580942)) (node (lf 8657952849) (lf 127558113624156) (lf 8657952849) (lf 8657952849))) (node (node (lf 52228882882575) (lf 1135014320561684532) (lf 52228882882575) (lf 52228882882575)) (node (lf 12416622745) (lf 12013649934) (lf 12416622745) (lf 12416622745)) (node (lf 53332555817045) (lf 6493992581253686394892) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058410315284712) (lf 8560136014899087638560) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88255274378863047984037892) (lf 125355600674856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592303) (lf 96765009854512) (lf 4362592303) (lf 4362592303)) (node (lf 6510321697) (lf 9445426598155821203470) (lf 6510321697) (lf 6510321697)) (node (lf 8658034785) (lf 891809488611885104) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 548871) (lf 3195139) (lf 8191246184813662093372) (lf 548871)) (node (lf 8412526040113757855876) (lf 123157785346106) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738222010401) (lf 120958292295760) (lf 35738222010401) (lf 35738222010401)) (node (lf 15772459235) (lf 8781388847497343172622) (lf 15772459235) (lf 15772459235))) (node (node (lf 900812294652502150) (lf 3260741) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3020201997) (lf 7822176178857304195102) (lf 3020201997) (lf 3020201997)) (node (lf 127556839325892) (lf 6051225685288554807304) (lf 127556839325892) (lf 127556839325892)) (node (lf 1049465172316979368) (lf 107763145932836) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 102815008792731) (lf 3441023) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466515) (lf 8412724221582542372950) (lf 1466515) (lf 1466515)) (node (lf 134155184283844) (lf 9445777875628221857800) (lf 134155184283844) (lf 134155184283844)) (node (lf 2023651) (lf 7305703371390492999706) (lf 2023651) (lf 2023651))) (node (node (lf 8191210140627843104910) (lf 1035953271707844708) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9224227824150620029082) (lf 655411) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717709) (lf 8781496932788888633356) (lf 139103053717709) (lf 139103053717709)) (node (lf 8389615709) (lf 9445732852826087604256) (lf 8389615709) (lf 8389615709)))) (node (node (node (lf 1089541) (lf 3244303) (lf 8781641078763290329156) (lf 1089541)) (node (lf 57727649128485) (lf 123159664394326) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197728433) (lf 1071984262045827123) (lf 141300197728433) (lf 141300197728433)) (node (lf 134705812644037) (lf 8117450176030667472910) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 9961448981879698046982) (lf 3260753) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 61026049777679) (lf 7896161319033439420456) (lf 61026049777679) (lf 61026049777679)) (node (lf 1794255) (lf 8191075019440519381000) (lf 1794255) (lf 1794255)) (node (lf 8389484589) (lf 140749300564016) (lf 8389484589) (lf 8389484589))) (node (node (lf 51129505521677) (lf 15033983072) (lf 51129505521677) (lf 51129505521677)) (node (lf 93696104730989123072213014) (lf 1112485874110955528) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8120967255) (lf 90169349013516) (lf 8120967255) (lf 8120967255)) (node (lf 8389566549) (lf 990876586591518746) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521357631641) (lf 117657945423896) (lf 88521357631641) (lf 88521357631641)) (node (lf 95509714816837451367415836) (lf 17181892736) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 69825364418591) (lf 1152998479011381260) (lf 69825364418591) (lf 69825364418591)) (node (lf 1139548161054572732) (lf 8117450188125295378468) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 8781650087062056714310) (lf 2617319431)) (node (lf 101716168319113) (lf 8264925054926368129048) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630403) (lf 8117197971152999383048) (lf 1630403) (lf 1630403)) (node (lf 131407277777063) (lf 8781641049076476379150) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5838675991) (lf 3514795) (lf 5838675991) (lf 5838675991)) (node (lf 16040452239) (lf 9150620983040286703660) (lf 16040452239) (lf 16040452239)) (node (lf 7449731143) (lf 8117360100739585015816) (lf 7449731143) (lf 7449731143)) (node (lf 131407143362735) (lf 13288210502) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 990895282853224602) (lf 954870333990141982) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1515577) (lf 1112477078286237708) (lf 1515577) (lf 1515577)) (node (lf 8255168603) (lf 8117261023746805940236) (lf 8255168603) (lf 8255168603)) (node (lf 974951) (lf 8781388857392947822624) (lf 974951) (lf 974951))) (node (node (lf 1335331) (lf 117658348077086) (lf 1335331) (lf 1335331)) (node (lf 139101174472861) (lf 90165322604580) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510338141) (lf 108861181181966) (lf 6510338141) (lf 6510338141)) (node (lf 9445881521099733975230) (lf 8781695104366632828964) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1122313) (lf 3522871) (lf 9445732885811436437596) (lf 1122313)) (node (lf 12550774947) (lf 9298167903037351002136) (lf 12550774947) (lf 12550774947)) (node (lf 1630279) (lf 8559928836122088685576) (lf 1630279) (lf 1630279)) (node (lf 8121032805) (lf 127553684439066) (lf 8121032805) (lf 8121032805))) (node (node (lf 88520954929289) (lf 3375481) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751783081) (lf 9298167925027583557696) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698586323) (lf 8191246156226359771144) (lf 14698586323) (lf 14698586323)) (node (lf 860209) (lf 130857453863016) (lf 860209) (lf 860209))) (node (node (lf 88521357615247) (lf 1026927930309902400) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711688377) (lf 846775145766289422) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057693) (lf 738667310071709708) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315186360) (lf 8560172043696106668064) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 125905424130211) (lf 13423181868) (lf 125905424130211) (lf 125905424130211)) (node (lf 8523341883) (lf 1112519961656279088) (lf 8523341883) (lf 8523341883)) (node (lf 8657838161) (lf 7231844330904412749838) (lf 8657838161) (lf 8657838161)) (node (lf 141304359002337) (lf 990888681219424304) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 891820483728162884) (lf 77978150488493595035746308)) (node (lf 6912598055) (lf 123158187999296) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228421268288241712) (lf 127555362160720) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8634112179769926238370) (lf 7305703364793423233038) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 221195) (lf 3211591) (lf 221195) (lf 221195)) (node (lf 11879686285) (lf 8412490003615593103390) (lf 11879686285) (lf 11879686285)) (node (lf 127556839309448) (lf 7305604282303086018568) (lf 127556839309448) (lf 127556839309448)) (node (lf 909419) (lf 122056797306916) (lf 909419) (lf 909419))) (node (node (lf 981871590655615122) (lf 13087506460) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363716799950966136882) (lf 140749501890679) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5839052823) (lf 6051171644292049518604) (lf 5839052823) (lf 5839052823)) (node (lf 2056403) (lf 8781442897289941483546) (lf 2056403) (lf 2056403))) (node (node (lf 18144022470681) (lf 1117019164512288870) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723839311931) (lf 14765416540) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811344076) (lf 8560172032700990390284) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8389566557) (lf 7231916400593078714404) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 2483134469) (lf 3162395) (lf 9445777908613570691140) (lf 2483134469)) (node (lf 89464347826477860678582308) (lf 125359358771296) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 141300197695649) (lf 1153057309863182440) (lf 141300197695649) (lf 141300197695649)) (node (lf 1099005867797004484) (lf 9445615749340171108366) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 81605370723245044522893318) (lf 3227993) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12819243183) (lf 9150548923247225389096) (lf 12819243183) (lf 12819243183)) (node (lf 1925339) (lf 6493992579054663139336) (lf 1925339) (lf 1925339)) (node (lf 8389435437) (lf 120958896275516) (lf 8389435437) (lf 8389435437))) (node (node (lf 88521223397517) (lf 16913031292) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515671) (lf 891787500996575240) (lf 1515671) (lf 1515671)) (node (lf 6510256153) (lf 108861046964236) (lf 6510256153) (lf 6510256153)) (node (lf 16712114405) (lf 8560280126788628873242) (lf 16712114405) (lf 16712114405))) (node (node (lf 123705863954585) (lf 86871887822876) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557187741) (lf 135800021450778) (lf 106115557187741) (lf 106115557187741)) (node (lf 105785658228184424395685918) (lf 8560289126291302236172) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 115457138711704186634616894) (lf 891802891542118436) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4764852231) (lf 3359023) (lf 999920069864292432) (lf 4764852231)) (node (lf 128105521225897) (lf 8265006119719660945432) (lf 128105521225897) (lf 128105521225897)) (node (lf 1459221260487139394) (lf 9445363544462503018504) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 131407143297191) (lf 8781695092272004923406) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10268893319) (lf 3539303) (lf 10268893319) (lf 10268893319)) (node (lf 1450033) (lf 1026930677881012270) (lf 1450033) (lf 1450033)) (node (lf 7449731087) (lf 7231970428395444469768) (lf 7449731087) (lf 7449731087)) (node (lf 1144045712696787118) (lf 130855172161606) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1302559) (lf 878300894926897196) (lf 1302559) (lf 1302559)) (node (lf 8120639541) (lf 891789700019830796) (lf 8120639541) (lf 8120639541)) (node (lf 16846135515) (lf 6936696424625011425292) (lf 16846135515) (lf 16846135515)) (node (lf 2023655) (lf 8117360113933724549152) (lf 2023655) (lf 2023655))) (node (node (lf 15235063971) (lf 138549069316126) (lf 15235063971) (lf 15235063971)) (node (lf 139100905906333) (lf 999897534573559844) (lf 139100905906333) (lf 139100905906333)) (node (lf 6510338129) (lf 127552879132686) (lf 6510338129) (lf 6510338129)) (node (lf 8658083961) (lf 8191201142220318539824) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 1188972293469052934) (lf 3277117) (lf 9445777922907221852254) (lf 1188972293469052934)) (node (lf 128654538801314) (lf 900815593455075356) (lf 128654538801314) (lf 128654538801314)) (node (lf 98531217821735768159698950) (lf 87970057289736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835916005) (lf 96767761055776) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 101165808427158) (lf 3473785) (lf 101165808427158) (lf 101165808427158)) (node (lf 97318457409704) (lf 1117010368754810966) (lf 97318457409704) (lf 97318457409704)) (node (lf 8043744303020015894674) (lf 990866690986868744) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7047094321) (lf 6936696432321592819738) (lf 7047094321) (lf 7047094321))) (node (node (lf 122606352326807) (lf 138551888470140) (lf 122606352326807) (lf 122606352326807)) (node (lf 9150449853405299277976) (lf 999897533097164814) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492374438441861148) (lf 9445471633052583362572) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8389615675) (lf 8117459193125526880288) (lf 8389615675) (lf 8389615675))) (node (node (lf 125905692598437) (lf 125355869110316) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575611) (lf 891820486345408580) (lf 12953575611) (lf 12953575611)) (node (lf 141302345490653) (lf 8191075022739054264334) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358772929) (lf 8191345257408394657840) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 8781541999571487998020) (lf 1597573)) (node (lf 15503515811) (lf 15302459492) (lf 15503515811) (lf 15503515811)) (node (lf 106115691421873) (lf 140749501890640) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047258149) (lf 8560081961807954444302) (lf 7047258149) (lf 7047258149))) (node (node (lf 1206988891270258698) (lf 3162443) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 103915728511141) (lf 1008916278297755678) (lf 103915728511141) (lf 103915728511141)) (node (lf 745483) (lf 8559982879317617229832) (lf 745483) (lf 745483)) (node (lf 16846282987) (lf 103365904662576) (lf 16846282987) (lf 16846282987))) (node (node (lf 1286173) (lf 13087637548) (lf 1286173) (lf 1286173)) (node (lf 846777897163571364) (lf 12013600776) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1108007568553951430) (lf 639588118269378572) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1728691) (lf 8191237158922709663770) (lf 1728691) (lf 1728691))) (node (node (lf 53330676293663) (lf 86871619387416) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221977645) (lf 15570108467) (lf 35738221977645) (lf 35738221977645)) (node (lf 9298154428528259072156) (lf 8117459182130410602508) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224768189) (lf 8191147092427720228900) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 11074084997) (lf 3440927) (lf 1044943972181082182) (lf 11074084997)) (node (lf 97318121824421) (lf 138553766936676) (lf 97318121824421) (lf 97318121824421)) (node (lf 9445602264933595545760) (lf 5682227753418909384712) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1099004218327990436) (lf 8560181040999756775438) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 113261375897743) (lf 3244381) (lf 113261375897743) (lf 113261375897743)) (node (lf 131403519221927) (lf 954873083708735532) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832738445) (lf 8117306057544056471560) (lf 14832738445) (lf 14832738445)) (node (lf 8523735147) (lf 140750105870396) (lf 8523735147) (lf 8523735147))) (node (node (lf 121506572230797) (lf 1008913529116033048) (lf 121506572230797) (lf 121506572230797)) (node (lf 1466519) (lf 135798813491208) (lf 1466519) (lf 1466519)) (node (lf 1549291054145634328) (lf 127552744914956) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980549845) (lf 6493992592248802672672) (lf 16980549845) (lf 16980549845))) (node (node (lf 123708011454621) (lf 116558702215196) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399599773) (lf 882793495881351200) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202699579551) (lf 9445777877827245113356) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358985919) (lf 9445624768634053771300) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 11208302727) (lf 3309873) (lf 1044957166320730192) (lf 11208302727)) (node (lf 8560118009301034123428) (lf 1135017067461705752) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 125908377215173) (lf 6051171642093026263048) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266164902) (lf 90170288537626) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671546503) (lf 3285391) (lf 10671546503) (lf 10671546503)) (node (lf 3288719401) (lf 1026930678283665460) (lf 3288719401) (lf 3288719401)) (node (lf 16040845519) (lf 8781496930589865377800) (lf 16040845519) (lf 16040845519)) (node (lf 1056879) (lf 15570108496) (lf 1056879) (lf 1056879))) (node (node (lf 34636831121423) (lf 1116999921515298860) (lf 34636831121423) (lf 34636831121423)) (node (lf 3825541145) (lf 1071933685114978316) (lf 3825541145) (lf 3825541145)) (node (lf 14967070875) (lf 8191075021639542636556) (lf 14967070875) (lf 14967070875)) (node (lf 113643749955258445950943288) (lf 9445525687243228184608) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 55528088969251) (lf 105564391079976) (lf 55528088969251) (lf 55528088969251)) (node (lf 9298023808194401632412) (lf 882803945067020336) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332689952801) (lf 6493947546356924235790) (lf 53332689952801) (lf 53332689952801)) (node (lf 8658067577) (lf 8117450194722365145136) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 92919001325701) (lf 3408193) (lf 92919001325701) (lf 92919001325701)) (node (lf 1417261) (lf 9297969746852769595420) (lf 1417261) (lf 1417261)) (node (lf 7896134315035445444742) (lf 107761266884616) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915945) (lf 10738073632) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1269787) (lf 3391869) (lf 1269787) (lf 1269787)) (node (lf 1466419) (lf 1117018065336205412) (lf 1466419) (lf 1466419)) (node (lf 7852499029) (lf 1152996279988125704) (lf 7852499029) (lf 7852499029)) (node (lf 1007715) (lf 6493992588950267789338) (lf 1007715) (lf 1007715))) (node (node (lf 87421577519247) (lf 1135023662652096523) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819341499) (lf 12013797408) (lf 12819341499) (lf 12819341499)) (node (lf 139103053766869) (lf 8117360102938608271372) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599003) (lf 1044923081460154400) (lf 16980599003) (lf 16980599003))) (node (node (lf 125906229502117) (lf 13423198254) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325103) (lf 1112510067393658948) (lf 12819325103) (lf 12819325103)) (node (lf 140752589668572) (lf 6493992582353198022670) (lf 140752589668572) (lf 140752589668572)) (node (lf 141303956119745) (lf 8560289146082511536176) (lf 141303956119745) (lf 141303956119745)))))) (node (node (node (node (node (lf 90119) (lf 1157564758855778496) (lf 8560172059089269456956) (lf 90119)) (node (lf 8412490009117514285188) (lf 105565599039546) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325151) (lf 135802974240838) (lf 17114325151) (lf 17114325151)) (node (lf 6913040483) (lf 8117306060842591354894) (lf 6913040483) (lf 6913040483))) (node (node (lf 900803497552822404) (lf 3178821) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288702989) (lf 1008916278163537948) (lf 3288702989) (lf 3288702989)) (node (lf 110514274869385) (lf 127552476479496) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835670185) (lf 140748226822176) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 85232590957988797898440714) (lf 3359103) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1482931) (lf 9150593983432754987092) (lf 1482931) (lf 1482931)) (node (lf 134155184283858) (lf 8560289124092278980616) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007251) (lf 8781388854094412939290) (lf 2007251) (lf 2007251))) (node (node (lf 7010483411371519295630) (lf 1117015865977405536) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325083) (lf 13154803780) (lf 12819325083) (lf 12819325083)) (node (lf 123709890928797) (lf 7305757406889440149516) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846119099) (lf 8781641058972081029152) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597587) (lf 3326221) (lf 1071964470836330564) (lf 1597587)) (node (lf 1384489) (lf 123159530176596) (lf 1384489) (lf 1384489)) (node (lf 106115557171377) (lf 1112519964743286878) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108474425541) (lf 8781496933888400261134) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 112161730035853) (lf 3178833) (lf 112161730035853) (lf 112161730035853)) (node (lf 1433647) (lf 7822257249148155150376) (lf 1433647) (lf 1433647)) (node (lf 1794253) (lf 7305631303900850290696) (lf 1794253) (lf 1794253)) (node (lf 1024107) (lf 122057602613296) (lf 1024107) (lf 1024107))) (node (node (lf 51129237069837) (lf 1638595) (lf 51129237069837) (lf 51129237069837)) (node (lf 516153) (lf 806234502379896840) (lf 516153) (lf 516153)) (node (lf 6510272597) (lf 9445372553860781031436) (lf 6510272597) (lf 6510272597)) (node (lf 8121131093) (lf 8191246166121964421146) (lf 8121131093) (lf 8121131093))) (node (node (lf 10625756967207516225564) (lf 105563317338136) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570810909) (lf 15973376110) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690001951) (lf 990868890010124300) (lf 53332690001951) (lf 53332690001951)) (node (lf 139104664395965) (lf 8560136017098110894116) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1105927) (lf 3326241) (lf 8781641079862801956934) (lf 1105927)) (node (lf 101716705222821) (lf 7822194189957278826520) (lf 101716705222821) (lf 101716705222821)) (node (lf 581699) (lf 7231754255613330292744) (lf 581699) (lf 581699)) (node (lf 131407277777123) (lf 1071934784022380558) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 14161240211) (lf 3277151) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 9150593961442522431532) (lf 16040452263) (lf 16040452263)) (node (lf 7449747535) (lf 7231916385199915925512) (lf 7449747535) (lf 7449747535)) (node (lf 110621361574202983892762670) (lf 127556503011396) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 121508719730829) (lf 1008913529384468508) (lf 121508719730829) (lf 121508719730829)) (node (lf 2023591) (lf 806222408020246540) (lf 2023591) (lf 2023591)) (node (lf 6241869907) (lf 6936669403027247153164) (lf 6241869907) (lf 6241869907)) (node (lf 9298276040562678857908) (lf 8117306070738196004896) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1008911880453079196) (lf 94568603549726) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 139101174472885) (lf 1112511164489383968) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918370892693662) (lf 96766553096206) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 140204578824383) (lf 1153011673150914596) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13355901063) (lf 3408183) (lf 1153052355081388112) (lf 13355901063)) (node (lf 11745468579) (lf 9150548914451132366872) (lf 11745468579) (lf 11745468579)) (node (lf 8412634141899923931268) (lf 639585919246123016) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498665) (lf 10335420442) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1677910025) (lf 3391859) (lf 1677910025) (lf 1677910025)) (node (lf 11215908654132681343016) (lf 1026930679088971840) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6107603027) (lf 8781532959386884407304) (lf 6107603027) (lf 6107603027)) (node (lf 7449747505) (lf 130856648556636) (lf 7449747505) (lf 7449747505))) (node (node (lf 52231030431759) (lf 1144021519816441908) (lf 52231030431759) (lf 52231030431759)) (node (lf 16711622837) (lf 1112477078420455438) (lf 16711622837) (lf 16711622837)) (node (lf 68725718605853) (lf 6936714439023520940044) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445854497302812360888) (lf 8781496943784004911136) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88255274414894044026257412) (lf 98967589650476) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592287) (lf 990888681219186736) (lf 4362592287) (lf 4362592287)) (node (lf 70925010313297) (lf 6051252710184853962766) (lf 70925010313297) (lf 70925010313297)) (node (lf 8658034753) (lf 8117459201921619902512) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 8560181066288524214332) (lf 286739)) (node (lf 1368103) (lf 136351925076026) (lf 1368103) (lf 1368103)) (node (lf 35738221944865) (lf 135804450734160) (lf 35738221944865) (lf 35738221944865)) (node (lf 15369789603) (lf 9445471634152094990350) (lf 15369789603) (lf 15369789603))) (node (node (lf 900812294652502148) (lf 3293509) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 4094009357) (lf 8264898036627138740254) (lf 4094009357) (lf 4094009357)) (node (lf 110514207752328) (lf 6493947543058389352456) (lf 110514207752328) (lf 110514207752328)) (node (lf 1117020816129196200) (lf 108862657576996) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 102815008776339) (lf 3473791) (lf 102815008776339) (lf 102815008776339)) (node (lf 1482805) (lf 9150593984532266614870) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 9445804897225986129928) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 792718202181648410) (lf 2023635) (lf 2023635))) (node (node (lf 8191210140627843072142) (lf 1117018065000661092) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548349) (lf 1466448) (lf 1548349) (lf 1548349)) (node (lf 121510330736797) (lf 7305793435686459179020) (lf 121510330736797) (lf 121510330736797)) (node (lf 8658067549) (lf 8781695102167609573408) (lf 8658067549) (lf 8658067549)))) (node (node (node (lf 872488965) (lf 3260687) (lf 8560289157077627813956) (lf 872488965)) (node (lf 31338833158153) (lf 136353804124246) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197728417) (lf 1071984262649856104) (lf 141300197728417) (lf 141300197728417)) (node (lf 134705812644005) (lf 8191237152325639897102) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 9961593097067773902854) (lf 3342673) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11142328850567662002214) (lf 8265096200508301541416) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1925327) (lf 8560009900915381501960) (lf 1925327) (lf 1925327)) (node (lf 1024101) (lf 107764756545596) (lf 1024101) (lf 1024101))) (node (node (lf 51131384602653) (lf 15302418532) (lf 51131384602653) (lf 51131384602653)) (node (lf 1515699) (lf 882803942382665736) (lf 1515699) (lf 1515699)) (node (lf 6510272537) (lf 96766418878476) (lf 6510272537) (lf 6510272537)) (node (lf 8389566517) (lf 999883785980477466) (lf 8389566517) (lf 8389566517))) (node (node (lf 106113677910173) (lf 123155503644696) (lf 106113677910173) (lf 106113677910173)) (node (lf 95509714830349899516968988) (lf 806234503587856410) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 105785658228184424664186958) (lf 8560280119092047478796) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1153060609204125884) (lf 8191237164420267802660) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 4764803079) (lf 3375401) (lf 8781695123058330501190) (lf 4764803079)) (node (lf 128105521160357) (lf 8264952076524132401176) (lf 128105521160357) (lf 128105521160357)) (node (lf 1728707) (lf 8190984947447971807240) (lf 1728707) (lf 1728707)) (node (lf 128108608413863) (lf 8560289127390813863950) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5838725143) (lf 3359079) (lf 5838725143) (lf 5838725143)) (node (lf 131403384938639) (lf 900818893197967406) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302181903) (lf 8191147077034557440008) (lf 5302181903) (lf 5302181903)) (node (lf 1144045712696983758) (lf 120959567364166) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 8117414157133615939724) (lf 1144021518340046878) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4362543157) (lf 1112479277309526028) (lf 4362543157) (lf 4362543157)) (node (lf 6376087579) (lf 8191048000041778364428) (lf 6376087579) (lf 6376087579)) (node (lf 974935) (lf 7231916398394055458848) (lf 974935) (lf 974935))) (node (node (lf 6644080675) (lf 123155906297886) (lf 6644080675) (lf 6644080675)) (node (lf 103915996946589) (lf 98417297195044) (lf 103915996946589) (lf 103915996946589)) (node (lf 53332690051153) (lf 9530114062) (lf 53332690051153) (lf 53332690051153)) (node (lf 9408965512754617893054) (lf 9445777891021384646692) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1188963496369373188) (lf 3359035) (lf 8781695135152958406748) (lf 1188963496369373188)) (node (lf 15772000419) (lf 8264916049926136627228) (lf 15772000419) (lf 15772000419)) (node (lf 12027736550504854511682) (lf 8781289765007005958152) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047258153) (lf 130852219371546) (lf 7047258153) (lf 7047258153))) (node (node (lf 101715631349897) (lf 3408249) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751766697) (lf 9298185939426093072448) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295916691) (lf 8560181037701221892104) (lf 14295916691) (lf 14295916691)) (node (lf 1056849) (lf 140753058660456) (lf 1056849) (lf 1056849))) (node (node (lf 105014166282395) (lf 1116999922857476160) (lf 105014166282395) (lf 105014166282395)) (node (lf 12416524441) (lf 882803942785318926) (lf 12416524441) (lf 12416524441)) (node (lf 68725718556701) (lf 8117306059743079727116) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056315) (lf 8781532972581023940640) (lf 2056315) (lf 2056315))) (node (node (lf 125906229436579) (lf 116559775957036) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228243487) (lf 999902483382517820) (lf 4228243487) (lf 4228243487)) (node (lf 6510223393) (lf 7305631307199385174030) (lf 6510223393) (lf 6510223393)) (node (lf 141304359002305) (lf 999895880608383024) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 8117459212916736180292) (lf 1106053)) (node (lf 11745435815) (lf 14228717652) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228421268288176160) (lf 135805256138832) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1876069) (lf 792711605111881742) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3227975) (lf 1155085) (lf 1155085)) (node (lf 12684992677) (lf 9150359766565317345310) (lf 12684992677) (lf 12684992677)) (node (lf 745551) (lf 693629114774667272) (lf 745551) (lf 745551)) (node (lf 876643) (lf 127554355527716) (lf 876643) (lf 876643))) (node (node (lf 981886983952629915) (lf 13087522846) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363716797751741530148) (lf 1112466082901360648) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122609976631495) (lf 6493893502061884063756) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056371) (lf 8117414153830718210074) (lf 2056371) (lf 2056371))) (node (node (lf 35736342749213) (lf 1135033563021803622) (lf 35736342749213) (lf 35736342749213)) (node (lf 33539064504365) (lf 16577691740) (lf 33539064504365) (lf 33539064504365)) (node (lf 8265136760400524181660) (lf 8781532961585907662860) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8389369917) (lf 7305703376888051138596) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 4630618117) (lf 3195163) (lf 9445804930211334963268) (lf 4630618117)) (node (lf 89464347790445215167578120) (lf 138553498501216) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 141300197630113) (lf 1153057310265835630) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099005867797004452) (lf 891790796914212878) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 95668115988614) (lf 3277145) (lf 95668115988614) (lf 95668115988614)) (node (lf 11879702671) (lf 9150593959243499175976) (lf 11879702671) (lf 11879702671)) (node (lf 1053962173398220994) (lf 7231862342004387381256) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1639378441198141484) (lf 122058407919676) (lf 1639378441198141484) (lf 1639378441198141484))) (node (node (lf 103914654638235) (lf 17047249022) (lf 103914654638235) (lf 103914654638235)) (node (lf 2023609) (lf 74772159815688) (lf 2023609) (lf 2023609)) (node (lf 8120868889) (lf 9395896332) (lf 8120868889) (lf 8120868889)) (node (lf 16712114389) (lf 8560289133987883630618) (lf 16712114389) (lf 16712114389))) (node (node (lf 123708011454623) (lf 94568469331996) (lf 123708011454623) (lf 123708011454623)) (node (lf 139101174472891) (lf 990890334647713818) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862871) (lf 8781650055176219508748) (lf 140202833862871) (lf 140202833862871)) (node (lf 115457138711701987074490430) (lf 8117459195324550135844) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 4765048839) (lf 3440943) (lf 1044956066809086032) (lf 4765048839)) (node (lf 128104984289417) (lf 963880281621315608) (lf 128104984289417) (lf 128104984289417)) (node (lf 1459212463387459588) (lf 78074452492296) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9076870068535266394310) (lf 9445777878926756741134) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14429659287) (lf 3195245) (lf 14429659287) (lf 14429659287)) (node (lf 26941189365801) (lf 1035937877135769646) (lf 26941189365801) (lf 26941189365801)) (node (lf 14966972615) (lf 7305757404690416893960) (lf 14966972615) (lf 14966972615)) (node (lf 1144045712428351662) (lf 140750776959046) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 18144022454287) (lf 878304193461829676) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362543145) (lf 999897532962947084) (lf 4362543145) (lf 4362543145)) (node (lf 14832853147) (lf 7231844329804901122060) (lf 14832853147) (lf 14832853147)) (node (lf 2023639) (lf 8191147090228696973344) (lf 2023639) (lf 2023639))) (node (node (lf 1368227) (lf 139648580960286) (lf 1368227) (lf 1368227)) (node (lf 7084401006900703232156) (lf 1112511164757819428) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8657838175) (lf 130851414065166) (lf 8657838175) (lf 8657838175)) (node (lf 70927023808609) (lf 8781496952580097933360) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1188972293469052932) (lf 3309885) (lf 9445804950002544263272) (lf 1188972293469052932)) (node (lf 128655344124076) (lf 9297942725255005323292) (lf 128655344124076) (lf 128655344124076)) (node (lf 127008023060679) (lf 90169080578056) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608659657) (lf 103364830920736) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 101165338640520) (lf 3187075) (lf 101165338640520) (lf 101165338640520)) (node (lf 105564995961004) (lf 1135024767264325718) (lf 105564995961004) (lf 105564995961004)) (node (lf 1744981) (lf 999873890375827464) (lf 1744981) (lf 1744981)) (node (lf 8657707057) (lf 720660608143589402) (lf 8657707057) (lf 8657707057))) (node (node (lf 105014166282383) (lf 963886881576763476) (lf 105014166282383) (lf 105014166282383)) (node (lf 1531963) (lf 1112511163281424398) (lf 1531963) (lf 1531963)) (node (lf 12839492372788973043740) (lf 7231916387398939181068) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8523833403) (lf 8781541979780278698016) (lf 8523833403) (lf 8523833403))) (node (node (lf 99517145063557) (lf 136350985551916) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575599) (lf 1112497972765573188) (lf 12953575599) (lf 12953575599)) (node (lf 123710025212065) (lf 8560009904213916385294) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304224751841) (lf 8560280138883256778800) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 9445624786226239815748) (lf 1204359)) (node (lf 11745419399) (lf 15436677222) (lf 11745419399) (lf 11745419399)) (node (lf 106115691421857) (lf 140754065293392) (lf 106115691421857) (lf 106115691421857)) (node (lf 57731139018789) (lf 8781442890692871716878) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9887652997285959254020) (lf 3195211) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318390243469) (lf 1117002669354844190) (lf 97318390243469) (lf 97318390243469)) (node (lf 876555) (lf 8781343808202534502408) (lf 876555) (lf 876555)) (node (lf 1958123) (lf 107763951239216) (lf 1958123) (lf 1958123))) (node (node (lf 18143888236557) (lf 13087653934) (lf 18143888236557) (lf 18143888236557)) (node (lf 9002857885867424759972) (lf 16577003528) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 8117206980551277395980) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9224480056518695862450) (lf 8560172040397571784730) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 53328528777241) (lf 92369177608216) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738221977629) (lf 15570722920) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298167940976408625308) (lf 8191246158425383026700) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139105067049149) (lf 8781442902787499622436) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13221568645) (lf 3178785) (lf 1071965570347958342) (lf 13221568645)) (node (lf 92919941079177) (lf 138555109113976) (lf 92919941079177) (lf 92919941079177)) (node (lf 9445602264933595480224) (lf 5903588682303826657288) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1099005867796758692) (lf 8781541969884674048014) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 927837191354310790) (lf 3277149) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 105015240155279) (lf 1008916279237279788) (lf 105015240155279) (lf 105015240155279)) (node (lf 120960037978252) (lf 8191093033839028895752) (lf 120960037978252) (lf 120960037978252)) (node (lf 8523735143) (lf 108864805060676) (lf 8523735143) (lf 8523735143))) (node (node (lf 121508719730843) (lf 1116999920173121560) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564839) (lf 1112510063367127048) (lf 1564839) (lf 1564839)) (node (lf 1549304248956272664) (lf 130851279847436) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16980549813) (lf 6936714450018637217824) (lf 16980549813) (lf 16980549813))) (node (node (lf 123708011454617) (lf 123155772080156) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100906021037) (lf 87966299349024) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918371161194702) (lf 9445804899425009385484) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358887647) (lf 990882084149657636) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13355786375) (lf 3375413) (lf 1071978764487606352) (lf 13355786375)) (node (lf 8560081976655523119240) (lf 7896161310237346398232) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 125908377247941) (lf 6493893499862860808200) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870067985174806694) (lf 96767358402586) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14429708439) (lf 3309935) (lf 14429708439) (lf 14429708439)) (node (lf 4362477615) (lf 9298185932829023305780) (lf 4362477615) (lf 4362477615)) (node (lf 14966972559) (lf 7305793433487435923464) (lf 14966972559) (lf 14966972559)) (node (lf 909393) (lf 15972810832) (lf 909393) (lf 909393))) (node (node (lf 52229017165839) (lf 954870335466537012) (lf 52229017165839) (lf 52229017165839)) (node (lf 8120639529) (lf 1112519959240359948) (lf 8120639529) (lf 8120639529)) (node (lf 14698569883) (lf 8560009903114404757516) (lf 14698569883) (lf 14698569883)) (node (lf 141303956283625) (lf 7231970441589584003104) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 55528357437477) (lf 13423149096) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808193998979228) (lf 891809487940640816) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 70925010329633) (lf 6936669404126758780942) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889590881) (lf 8191237171017337569328) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 110511187370117) (lf 3440961) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055082509) (lf 7084387479601361141788) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486430125394151096454) (lf 108860778528776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608430249) (lf 120957017227296) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 32437673631771) (lf 3416479) (lf 32437673631771) (lf 32437673631771)) (node (lf 434227) (lf 1117019164847833190) (lf 434227) (lf 434227)) (node (lf 121510330785989) (lf 8191345235418162102280) (lf 121510330785989) (lf 121510330785989)) (node (lf 111830139851395718072385586) (lf 7231862351899992031258) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 105014032031887) (lf 1135023667417153620) (lf 105014032031887) (lf 105014032031887)) (node (lf 138001528627387) (lf 12013830180) (lf 138001528627387) (lf 138001528627387)) (node (lf 121510733455517) (lf 8191147079233580695564) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980598971) (lf 1071944679627030560) (lf 16980598971) (lf 16980598971))) (node (node (lf 125905692565637) (lf 102266661453876) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819325087) (lf 1044942872669356083) (lf 12819325087) (lf 12819325087)) (node (lf 123709958095008) (lf 6936714440123032567822) (lf 123709958095008) (lf 123709958095008)) (node (lf 1157564759124410592) (lf 8781650074967428808752) (lf 1157564759124410592) (lf 1157564759124410592)))))))
set_option maxRecDepth 524288 in
private def p34235 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x479c25b51198eae44628f3c69d0d361c7a8f2c40f034d478e13d8021017d47868af834b0ec620228efd1dd207e134481d51dd898e131482651db8bc615c28ecc55d022d475e0ec827aa2e317e48b847c98f9217128eac7bf0da9474e39987aca36b01048da51d188a21c7a8e7c69f239547362a891a4a3970a6487151c983a609ca8e3c0e9035547160e98202a37f04d48df80a290e723e443951c386d610e28e0c5d10ae946fe2538114a37b006408c51bb896a09ea8dcc0412347074c8d151b78aba046a43ac8dd10e9209e43c8826a36b0a6405451b38f721b52422c8dd108946c634f827b22ea09da8d7c8f9117546b634f86d4a3570b3405e51a9a31a005c05c51a7a19615d28d2c69f096d468e14c8202a34315442e2519d8aa21efc8ce519f8aa246762fa85c4a3370b3434f90e2a3331cf43d45197825e15d28cac44b0976010c3188466a327016405c51918d3e09ea8c7c55d0229463625e81430145462e017809aa3131d5c3a985c8a30f129c25191858eae1d4c2df518389520b140eb8274a303074c015517f86761c6c32c517d8c961b4a41ac099103a207c47b88f9106a205c081800900e145ee16180baa2f300bc03851778702045a41cc8dd107145d60e982a4a2e7074c13d51718f7e17128b7c03f011545b63ce87a30e3d45ae02f848708fd45a639b90dea2cf12a4251864b0d9d459614b916383a6081a8b0c29d05e1230646d88c0a2bf109421a834aa2bb12948adc30d061600aa8acc5e10bde3e0a8abc64b090a11fa8aac2cd0175454e2f08e2c90bb232442e515182f217028a7c8af1186139424b8572a29b45348a785d50bc241b28a7d14d20b61734830514d8bae17b42f19054a2970224043836f01e945260b981770695451e109907891b7232446d5145897602a22e3c36f01f1170e2e384ad0b85450e25784b50b81450606d851e90cb1d4c20088648f9b1d4c3e643bf877e1dfc3d4513f86e2098a89ec7710e961f4c36187b2a2770c1c1b28320a27301bc414c82911ee205289bc3350662064289ac5f70b35229645284a0a26722244545131806e44be04d912d89ca44ae4138879115d14363a8850c920f026c4108071103323ac40c48e391c6241a46bc8f911ad42d63a890b490fb21f418a437b860203fc1bd512986020dea893c909120d44962a781630205448e88a809aa24320ac444c8f91111447e84c881ca23b111488bc037222e0262286c6870a19446e06f911989d6148288bc457222b209c43c8890a227225c475882c90c723cc431486f921221ba888c1271cc5443e10c865aa21b047c73750f78ea20dc487b47678ea21a0c3b3510b880a1b4a854c235065a42a4427510982623ae218ac2ff0629441e18383c706c21cfc190510582c6396a471c90911d9214e4718852a20721fc478c8f311e10c961838324a203214c47188f4a1ff0c1c1b08320a1fb2184477418d880e061a0c4c1890682063287dc81f1cc323e442048839cc2049c75a48119022220a87ccf351b5e047c7c2487d90fa218647f886090cb1e143e6481390262194196485191e62142467c909119d43de3998766a1eb04b472d50f38e2e0d2a878c64d069543be3a18322a1db049c08f8e7ea1d70c243a987850e3d0c7e183831e86470c1c19150e98eea0de61808378a1cf233c484884ea1cb1de43e550e383a609d2525c36f21c5291e5258533148d438e06b80f694d329243588a68a1c3074411250df89d614223d7c55702290c76183831c8f571ebc38187aaa1bb1d5c06b84eb0a3d436e3a8873514c9423639d87ad0e2618da55bc73d0f592ad61f28419155f0cb4854887a8c7f1d4455746398eaa0874309865888871c0c38a850681f718e4382863e81e703ec19a80f2887f110c198843e9567050c558c043014510ce3fa83fb0f99108e21984230695236646c888b91d6222a3b6c36d0ed922ce44488f9116529ae021908c88ff113423f4a67808612ec052450d86e21db2282c5050e0e1432487c7030e2a140a42cc29f01491ede3a583f10f6e0ac4487865d91c62162132c2190cb9097e12f833304c929961b8876a94c729945318a670a4e29aa557c3730ed52ab65568ab5156e149c5584aad955a2acc2948aae955b14b42998aac94cb297c532852914c1297e296853314bd4366110860b0cb1435e39a8764a1ab037c2de84070a3e1c543e650d3817202ec044808701be100c1b79092a1a30ae436950cf888a186c0198458901f026c410880f11161162866c8232197237445f50c9888a189422c50c7888a189401c8458a18b00c41188070a187223c426c8c9109943062ac871ea17f0aac85950bd8aba12da425c0351096026e048809aa17700e485cc22b216f013c03850b58e661da2859c093016142c615b80baa15f008400d90ad84ae0222855c36f04b9224e47b889290bf0cb442f90a992122192853c2a705e942961248088a147015405850a184a2022284fc81d213b23dc414509b81da0d2a84cc8f71069425e41b88f91055212e0f2882111d6212a84ac4dd0dad424e3aa82190695424620087850719423e27080bea11b12ec233508b86d606e407a419d87ce067420c50898ea61b2c843c2210cbd42163608215055d420e10c8658a103035c28f507f84aa090c1a5507d80ce120a83dc34f0722105283cc6070c892b363a4874d1599) (ReplayFast.packedGroup 6 0xa1c8c552a189b211f294fc6290c8e185294dc2c309c202f2936c04900dd48e602490b2a46f12bc13a520f89b6019405f51fd8c9a08928f5c05523bf144c23851dd8556428a8d9c16311ba467600480aea2e3192c23f515780ca22128a3c24104a60d2a892c05508e1447626d80650171445e024881d213a42ca869c4b9253941ee02f844d251141e627091e29deb00bc9364a5f80b2434a484c70b246d23fe048911691fb02448fe48f9888a483a47bc091223923ce148929a901f111440748eb89c248e2474c69d2365239e26e91708f9313743e448dd812a4492466c74d228d1ed629c8a5e8ebb1d3483c46458e9a191222bc44508ad116e222845a88ab111422a4459888a11623a4c7490eb91d2e3a587b48f671d2c3d94475888e11d2084c0950211040604a8100820f02540834105812a0412237c44708dd11ce22384728207025408140b3812602ca189c2ff06250c5e17f8316815b024c05640b5812602d2057c093015d11c6223847091930f8c83d40998122026204ec0910139027e048809e916b22d48ef48c589c247aa45bc4df1de922d626191dc910b13648ab487989ba4672438c88510e1216e442885a906723cc419483190f220c2274c8f909d121a647c8868802b23e400a484991f2212241dc8cd107522c647f88e6818323fc06048a391fe23f242ac90910a921de46488769143237445b489f91d622d244bc8eb112d219e47b8866901723dc405489d91ee231237fc8e90dfd13a645884e88943228c250486b91421282434c89f0941219e44e84a0865b21ac196483390d20cb2406c8670659030641980c0802b203400a480b90160052851c4cf0126428a94ec03f08cd44f61f8913ca21f1d54887514189e64502872c75321c91d9e1b8876688671d4c21950d58ea6435286bc75121ad1db63a8876c94cb1d4453250d98eaa4362132c75504c9120e226848288f7113423d507d889a41f23e7c7530f9d1f2e3a987ca89eb113c27a476b8ea21daa3b2c7510ec91196225846481930c3406447698ea21da2190c3070641196e3aa865aa10f1d54843465f8eaa197a32bc7550cad420e3aa90828cb31d5432c4481889a120223ec44d08f91856228861488c7112c231446b889611aa234c44b08d1119e2258466a1031d5c840451d8eae1472292c7570a49147e3ab851e8a471d5c291528d88964a32167c4e1059d45fe388917ea1b71a0c86d4a6b889629aa94dc2b702da02f425790e2a53313dc2cb529780ca136c85848c791ba231a94ac29121c54a4e4448816a5230a44103528f84061d0c87f522f8496081a40fc09b103e23e4917528d808a12e4280863308d54a2e26c84b6a4a315549285289807a4602943c253048205bc0b5834aa50b144c2508471113e23e444a528385760d2a46fc8c911bd4a06313862d0e3d49fe14882b703a609cc87184af0d460e3405e515189be15442fb9150a4fb138416186d2a2f713848bd527b897a49c2066c43124dd02c602a8093088e205c415889500de01c405780b108e203341f7821124d9203e01b828d0c4a203a93cc093102e20ac03780af01ca05540e1526f80b649ba93bc42105820be293ac4bd24e7050c938c295014d49be02e834aa4db45e4037835d215149ae196886911e6215c157526989ba15442fb85c0a1cf439c11a5267897a050c932c03b0145498e295806e903721e440d4ab389722aca930c1390f5d023e12b808d811a005c047525f8d3e0ae413a525d892e496e3cb8574a4b3013c8bc525781d217940d5420d809e48aa102c20d00360812167c063059e02ea92ac73b0f59494e0be834aa4a3154c38f524f806e203a926c5d923c9477e8ef84cb099a417a925d1e70d9d230646086b6a42b09641a54ef79dee04ac90a4ef79ab2049477b524993de14d44d0486d865a221443651d3900a474c4035247a12247aa41bc8f9106d48fe14c919aa3af1a848eb4e618696018c16280be9177398445d4f638d221a3c305865e9e2f1d7c4044ef58aba060491f4d479dea35546a381231b113bd677a811f025a3c5a77acf63024e3bd2922c817248723e440f5241889601142335219805e4862848c309212122fe45f88dd111948fe08a923d803e02e23c1c7830f9920d60178834a4770cc407b42c985920d2a91cc7c105a21b52917c81700dd35361fc922f031d26e621f89b8871b0c241ff838c9a87350c0958121025e353277cc2cd211d350e77c81310252350a77ccd5b024a3be291bc7130d3a196c36c5235827a061a919c5eb0ae948c6184838ca45f0cd421c45218eae1482916c81f11f2205c915c0e900dd48a6351871ea44f0a64533441188220eaa912c2992447074c13c52218ec6201a469c8f311a5487e34f8276a43b34dc0988ed8a43713ac38f5219846642da473c8e70dfd485e0108206a3c70b3434f91e2a42b04846a55213a3ea1c7a908c1211ccd483e01b861b101d48362f28572a417034c8a5520981d201d2903c1590bb2481607481a4a40746bc4545201889612e48d251f7897247da03bc36b08720d0407b407580ee000403a51ff81ca07228fec4fb223947ee1a08438a3ef112c8fb8594a3f3140427f91e6a3ef140427f91e8a2371d5c88d51f588a21a8425b51f38d4647ba8f8c1d9005547be350871ea3db016405d51eb859a46b289ac5512269211e43c8846a3d3)) (q (ReplayFast.packedGroup 6 0x18c49175459806a515e146809aa8ab000404c5453856e1a7c270917b253612dc010816d28a142563df9094a8a34c4c8c8527f91e649faa27c29103a612d42ab855521c609e415a9230a89b0a7c0545433826a50ca42cc04110b1439e0278817112a01bc038847306ba439aa09c5512825512e09c94498aae165aa23c061084551163a491030829510e2fa9314a88350f4a1fd12b101950f6017943b825a0262a1cc819041950de06084e4a86b155c08c51438f7e18148a1543382e2070a98ac4dd26294c2e9858814a86312848658570a85f1d44345542d89be05e405c542b82f2071aa14c0450c6211aaa13c15510f1508e9219423284b22a42725423809e20744108893103211c4297806ea84310dc17d541f8bd2055ca0ec4c928321392a0dc831115d5066453909d254950460ab80ae901b17a427240c1903622ba00ac0150182203285bd0b708e54d8626194109ec313247b0500d898600bc9b0900ca82f225c455500d809e205c44a900ca82b480c2bc541389be1702a08c04f01322074410889310324036239866b24b13f4e2a588689ec3130c26284c71ec240447e98e23201a503e0bc929aa16f199c85b460f889a183c305802b090211fc26b9140a81b17d42cd53db889a4f6aa05c4d708fd502684e93f0a80f007c04554058aba063a969c03325a5500e41888a4a243448422c53e38e864f8a9acc69f26b150060058070a17700cc85d53ff8efe48c29fed0c303c94fee11382f4a7d30a549f453f9903601c29fbd28327eb060c05c53e9856e029405d84a9004209d285dd3e921754f162ad93c4a7e700e4312845aa7e3015426780aea7df17fc4e753ed912e21aa9f5c8b9117a426444581030006115a9f4c8170c4a4f9e4448458a7cb20c49c353e383fa0c7a9c9c0e927254f868c9840323d94f7e2d8850f08f94f7628d914aa7b713648f453d9855602ca52fc4db00be11fc52f847ca7af00ec9de50bf89aa42fa9eac4bd027a028a9e9c3550e914f462cd85970e7a1dec38f53cf8f0a10043e553cd8aae063c1ff8118a7970e2c3c44aaf955e10529e4d32b270e4f1e41888c2a78b1a8c25b520ba416021a9e1c52708e14f060ab92a4a72701249c953bf852a02a29dec2950149483627d920ca777037c29153b980b242c2459c457116614f290ac24524294bbe2a593a30ba6426497753b789a2219a941c0b9250602ea164c15506ee0402162c2c505914ed629581a4a767060c0c2834aa507100c94153b1807a016485253af89e61482995c5d326554eb69d4820ca30311340329180a757083402792f189964bc29d4c81724864ab228cc51909e94e9e28b84f4a74b07bc0155357a6ae1c7a9d1c1590a9e040a9d0c06100c60d2a929c17f24a5439e10990e711994e7e024922ca73b152c0ab883902054e6e409884f047123fe27b88fea7331efc30253978cba0aba9cac15f03494e4e0af85d927234e1c9c7c1a5108a20ba9c6c815213a4e1a9c5c03d010d4e26034834aa70f134c0af80aea70b03cc4d4538380aa133c0ab811f270302bc84f8098a523074c948537f846242da9bec0e924d94dee01b861b26cb4d9404c50bd8d3e42f28b8c4d922e14de62e88570a6ef20a4038537584fe026a9b9c1d90c294d4e39c9352a63700f498d53718e720c829b7c4d302c602ca9b6c17909be464a9b5c4e1059e45248c9536980b24d9e2709154a6cb445422c536390564d86921809aa6bf1d0c192535d88e60a9c32086d2a6b7225c45e5359859a09ea9abc561071604629aac4d324714d0e2699342a6a70d9c3b45351804a081a9a7c36706414d36239911321454d2e8c5924522f14d262af871ea68f491404d5345a5360b0c167817702e6452483f843105f14d0e0b180aea683427c851533fa486027a98cc03f26314cf68a38084a67720ac921809ca673012403853379012201c3bc87cea66b10043c287cea667182c32c5331817201841a5532f89d6147a973c4d525cd4cb61b18320a65715142b9509b81de426a97ec54525f94ca64138098a64f115c992c893110d187e30f8458a6470ff491853218b62231c44c531f912a490c04c531d80820a7c050531b84a2021298cc48700be021a98bc8e70f7e4b9298ac7bf0b7d4c4e3c3838ca6230d2c987c0d901ba00aa986c155110e4c2e84e80ae907320e441780aea6131e2c35b5307852a4c1400d80a0a60b0a5492f53038c9611ea8d5c4e1235542f626e90bca603119497fc7410c6d4bf62e68572a5f7017c01552f9896a239a97bd0dd08f94bd6018822b00e14bce9498458a5e3144c40a889308e14bae02092eaa5df22e42b952eda4de0212975c29901412ac625d8ab0a5d30a5453352e7809242fa972c4b50d9d4b8e15c82f8a53f075494f52e1886e072296fc7150a414b7612b82f8a5b71b642e192d98c824b5e2878474a5ab0adc05e52d389f6115a968c1d100554b3e2a58104a59b10dc17c52cb90e22442964c6510c294b1e24d8574a58b006c13a52c38c5618cc38f52c18aba239a95fc7350cea182c31b52bd8f7e201295dc7c1257303b48a352b7807e017c2438088a56742642a592b302054ad6419890c820f42642a581072567004443352af807a4aba958c22700e14abe1248084819b108406652ad805e0262955c36506954aa683f82f8a54f1a7c8bec4d922f94a9602480aea547) (ReplayFast.packedGroup 6 0x11e48f1c76b0f69299621a84b1095a18d438d860b22be52cc9768a6500ce120c5b4c0db00552996248851d0a6107ce89b8af3057207dc0a18145096a491c13c82a504fa16048f182a7095a155c57c857f023a29940f98209002e00b40228b69253e4dcc32894ad1a7a1bb469754ad8aae154404f881d213a52b48518ecd099248e40598c9502c633b2a56d4ad1c3a4dec74f54ad8dda1bcc7224b69854e050c2c0811d24a253645318b4b013e207484e94ad16e21bcc5b454ad8aa20cf42a984ad295a147c24154d9865e154c2a8876b067a147ca6d864b29b1536e256848329b32d2c89fc09f103a4274a568b6483e70ae416385530aa212d425884ad03e644fc928833d065e52dc8ad82630c965364343851f08f5536634494d188f21ed289fc2b9058e4a7c9b9913f14c5299689b8af3057207dc0a18145096a491c13c82a50b02478c8ba8a6523e1491e18581d924a147c60e9803d0411478e87f832106ce20228bac03d0aa6155c25884ad00be41ec8ad80c901b653449284a6584a212b425a855703ee051457c803d226e074c13c80dd0afe2bcc2c0917526e6299453151758aa61544928910f067a14940e494b30f692bce5798b00a26f155c2aa81f7028a1604848946510092be616680bb0042491c8c841f783ee2be48f14af58de63b72579c4b5095a1d543a986d883ef155c2a881c3226e2bcc8ba8af5262610bc3d283df23e216640fb94c98e8a0c8a57ad1750aa2155c0e184b504f209dca5f801b0616074c0ec82b9059647c40c8834924a21e8457a94b113f21abc4fa54b1a96253247c9c28f051a3e4aa58d4c91a5d51464f989f10a5a27da8bac55703865144a5880dd0f4245d42cc54b18aa2155c0e18af328a244dc253801b03e6464416382b904b649940e5842f0549514698983b303952bce0e185570aa212c4579945129620ffc136930f032152d606c802aa963514457981c301ba1e84a58859881bb155c2a884b129ae06441a480dd01b22c04133802aa963070c57994510afa45d68ba8737101145d62ab8551094e12c42178425086e028c0c880dd01b245d4015545195e6070c2ab8551096a12b48f8931304f209dc010830b03b20b2c0c8834901be49443d085990a021cdc531907d010a123c29851f18aae1544258842f0f4a0f7c1ee8599060e1d141ff81910692037406c91f124a12bce2ab81c3096a006c579827915f24c4a579c01b0386155c579829305725142579caf315f310bc0e54af3a96a2be457981c30aa2155c00d8a570322037c1a4833d096a12b498991910d960a9483e9373007a011492887a10b321cdca5854b595f22bcc0e185510aae006c52b819101be12b4933829b0086072c98987ef0fe64644531907d29631a2c248853095f32bcc0e185510aae006c52b819101be0d2419e9137096a12b430b81ff15ea4944a68860b15f2189c36982a7057209a4a5882a524ce072c3f7859909ee52d2a58c42f0f4a0c8c1ed4af983fe03ec0e5842f086e2acc1524af58f421d042cc4af3838615442ab801b14ae064406f8349067a2bcc2be8af4815b01240564af583961fe43da4af3896a12b436785510aae44dc2cc87ff0e6e52c49284a5b94461abc50e4a5788060ffc8c8453194ae14c452c852d14b514c6298852f15f1295e5798a570a722bd2a6bc34308062c02a6ac4c90165534e02a84cf01695346328907c95ff2bfc4ef54cf885e2022a66d4c51d3d532e4078e88a9930a1c14082851acd4f4e39493d2a98f21bc47d4aff8ce619ac57f54c5806e448c22b54c3896a12b4a60c7550ea61b3aa5fc4b5094e02a400d8278a97b049404e54bb80ce11faa5cd24f1d3d52de258833d00d6456aa5ad4b50de63a846e390a31056222422a8e9ea96b32047608ecd1d2242ec75154af8aae52bc3758e66a96712d425687f30d9d52c6323876aa95f3c4c3798f30a12f42748514b0f8dd63aca583c6eb0dda3fba581d36f212e2372580d19123ae0c2c9284a638d961ffa3daca630f6a2c04297852b160d2c065818535161d1ed629b87b50a622c02a56d0a31715514e937808aa3c715542ab84a7096212b4166945323c64c4c8d89191003646328f1c1c528ca478aa55c695098e219aa54c6a710cd529e3548866a94b05542e054a3a33a040a1fec27904ea0ff4163834aa94315142628868a93f152c091920ca93b0154239459f8baa13922ccc599094e167aa4dc5e109c9520e921909d29060262a4cc0dd01a6021aa4bc0372875525642281a4a92722744435491856e10ac17b548f807e121c52f548da1364cf2a45c8bf0aed522635786a52861521e22b88bf0ae552160178049247202bc8bc806f07de032c16b82111de9520e00080aea90312a425383810232009413c547f89f615c2a3ec04f08e151ee2f084fb09ca44cc22b5479824e51de01b8098a8eb0e0408c54738e061da23bec2210cb110ce3bc85b70865086e015915b04360d2a3bdc77b0efa12daa38c3f10f650b461688177017951be244805f22e151b622584b9096d51ae25e81430b2d51a640388050e662992927c445249d519e34f9294a8cb0fd4918546380ca136c05d47718ee21eca1e9c3d322755186086838ca8bf1aac433545d8ef21f328e0c5452381500e04981630a9e500c05750e79042490c44590c921ce1162a2dc55109ba12da917c04503a6))) (q (q (ReplayFast.packedGroup 6 0x155c2aa9175101212b42a88a9721ba07ec0f9855323620b1c53194c32186457c83e8509091e1d0452d4a4183ee290406e4a9b85360f7a230ca9d153e14b454d41fb83ee03740fd857d08c229061b5880888c307ec572846103ee15f4280857f148207cc06e85550aae12d407b834901a649449b98a63160245d421781c695cb07ec280857d148207dc06e8809086a03dc1a4924716e9216e42d88d495c72b94574852d15c507ee54b8a4103e607dc06e85530aa2129c2c087a116de07ec98391b504be420457a8ea90dd63e64665823115592bd63768af496eb12c4532c0d501a200aa0fdc1f30f422dbc3af85530aaa155c25a84a7095a07ec2358a6529864b0a5b7c4b504c62db6a61925083f71e842aa8557096a12b400d804503f61d5457c8b0115ff424436a4af985720b2c152923104f1299631b81d90c1607ee36786d3212207ea520c0dd0aa6155c25384b101da00fc0648a6508d6119403d848b148200ac0ec8a970f4218da54bc1f701ba16640dc880894cb155c2a980dd01da032401f80ef03e607dc2be85010ffe12c43a987c1248e49bc01541f383ee03742ab8551096a129c258830d06120cf418583390e122bcc13c82b9059a06440f98a6524ce00fc015807b00f2119494e857f0afa071c531842f054a18c457f8b9e83e71c241848af90c2e2bcc16682b9054e037407285570aa207cc5b68bf916e230445d9803300922a5a5b6cb6d09920124859882d10322d5c3798bdc96db2dbc5ba8033098a175422c913309c92d5e019806e968f0a6c75941f38e120c2c25a830904f21c6c57c863504fa2bcc16682a70aa6155c2a88b1d24ce51bc284875f16f62d5c5c391e316f62d1c0f98b6c96af2dec5ab8bef03e704940f951e3a6de20ac9218b4b1f2700dc04d4af98e120c2457982b9061612d413c832f067a0c1c18680dd01ee154c7c98af8a36713248595139899243ae024913921652be693382a50a121d7a532ca6501b92a5e037882926dd2996197833d01ed1d8616382cb06951d7e0a287a50b3107fe0a2842f0f4a0f6a0fbc1f701ba0dcc3a88553096a1dac0ff8145085e1e9440285990a12098c92890eb060e0f6a131c62704c507fe0fb80dd06e61dac3a881ff0286499c07b833d01a6494432394b3038d07fe1b9876b0aa615448408751248e155c25a84ad0ebe1a0433a86d308f61b3c15c909104f20b3413e84b5095a19d436787eb0da60a9c3a88553054a18c40ff8509023a16623afc321248e12d41319251061a0c2419e8af304f203dc15c8f930549098e323937283ef03741b985570aa212b43d087370ebe1ce439a8599023a05140a18af9152e299425a82630ec20a1c0fb50c3858e0b2c84d4f93948201e48f849ed854a27b2532c0dd0f421cdc2cc81b9028a1d7c38483730ea212d425682b9289e4b3440286d304321f0484d826083ef29940fb8c8f8dd63b1a0fbc09d1042222c40e8037218607dc7364a978aaa155c25a84a7251a118c235801b00fe03dc1a09231232207ee13c82b9054907de7748b031ba903762ab855503ee05140a181fb05aa037454b91b081bb07dc08e8c8f03f6037425684b50aae15540a28af90b0215fc2a882cb246246cc8f1924914c61bcc3768f931db94926143875f0de629928f1c1f7028a323c0fd828705aa050c2bf82a5249227ca8d9c1f7028a155c2aa82cb2462323c0fd828705aa03740a185810afe12d4253928d054a09e400d846b0e8627a44fc89e70de60e647594f9383a618bc13c868b03e21d1a647c1fb03ee050c3b04a4189624a223b0c6f31a6d07ee06e84ad094e12d42ab81f7028a050c57c85810afe04742a88a4103f61d7c3b0873904c610dc15c944f100a424413b919104fa006c2358c8f1a6e38463758d3c991f04742ab8551013a20844458a650dd63a5c763803521912c1e3758dd494cb2994715937b1c89299604e881d1dba2994581937b20452c0e84c909d09a646ca532d37b1e35098e7518dc71a5e299413e8f9303a6438c1058205058e00f41314a65813a490c4548a65160e3ff2532c4c90b3d07ee52080dd0e121c0425684b50aae15540fb814502862be42c0857f023a15442a18747227e45d418791b1054e0b2c4048d2f081210d4048831d03a64a3413c8e9f04fa07c40fd844528ee4bb4412881d10ee42745328b031c22386c1d784c528be493a581c4c92472333c5818c8e94cb385c7f78b031e1d29062ab84ad03ee05140a18af90b02037439a913f14ca15fc5205175a12251944014a418aae15446e38ea71cbe34bc74e87350c2e2904147928d297129060b182a51f26290289fc437101144de21a92eca187186c22c4a97a8c251940e44a91a22a027a520ca97152214dc5204a65835e202206ec1f70afe299406e41e988b2430c0f44b03a6de2c0c4158003267d29963ab87510f6911e601b936483ff12d494f863124a22d2c0f9d13f006e2e1a06ec4ad096212d42ab81f7028a050c57c9137248e09e457982b9054a07cc0ff80dd03ea0b1c2bf81c908f24a7c928915b14ca52dc32594b329a21a3a532c4b5253e494419e85530aa245d404685250d021ed223cc4ad096a155c2aa81f7028a050c57c9137248e09e457982b9054a07cc0ff80dd039210d40fa82cb058e15fc2a9855114ca4b0c19e847922ea14948f144798962456c2538465296e) (ReplayFast.packedGroup 6 0x54e639b863eaa6f1f0c0bd85c4aa6b0d0428f48cb919616c2a99c36f069554c61e4843eaa5f4494453552d825a0272a95c03d063209341015529807653aaa93c29b103d54960a39510aa4704f40545375806a4dd2870c64f21c151d62ab9474aa431e9c38f5377a6ee4b9a8bbc557027e45da162c34b058a0df4139551f82aa02b2a8ec0650055093e18c824f0405546e15391ce953b134c54e5519889a4732a8bc29b014d54460209510aa2b1c7c8f3845128b5544e02082a30149544615180a8aa1f0d9418e550d8d3e1b62a85c05f011154262878482a407480c2ba52378586518a0adc295246d0146028815b015d541e39c913aa6174c2c037550582aa10240d35217802e485aa81c0210c7211fa9bfc03126fd540626694b8a9ff00f494854fd80be11faa7dc60b0cad232e4658831015d53e61398025023104162a58157020953de08d802504e553d602c82530482452405b54f382820a8405054f1897a04f4932416b818605ac08a54ef86c60c72a76c29b29d7050405054e980ca45c2a73c23f03a2080aa72c12702054336866809ca9c7092417d54e1807e11a29f4c36501ed42de01988a9114e22ac4448893103242dc22c535d870209da892c4cf22492dee2f780e916f54b1602a909d11264d748595237856e4b140528017003648dc05d52c5856e128c25492c527d14f968f5805527ca226aa6fc54b0246040aa6ec12f0ba6536e2a2925aa9b300cc22b54d78bda1392a52c48b25394f7e2a2889d213a174c9c3815f008e4f7a892c893213a015489280af0a1e5292a68c1d3070209e2a5cc04f08e552de143809aa967115c08e92988a83150476f54af805e04b49d654ad88ae517e45f8570935303cc07489a8a89302e40e4806100c6457aa05c0d722954ca62ba932911854d962ae8517267f031c27a5289917a4326445845494d3447c04c454189863b542648dd700ca131494484c109c64d942648dd70a8234fc53493b121920a3474c528b884e0bca864d0c9051e3aea864c2871d56092c13e86ef1de210b415b82f28a83130c76a85411d9212149d8454189863b54a0584c91bae1314944911d02f23a140c2818300ca2e9c5d5854101ca03a4644803b0912021477691470dea3aaa2a0c4c91bae131494484c31daa44740c08e6f02f23a140aa84e3092e150427d8ee7097a4a2c86481a51082210c41b881902060024037933f1911432625e811d014601048648e98a517223444888451036069408e8121014649940538ebb00824a2c1508e9900ea08ac75545418a82223422b540b8066322424493b18dd63bb22a0c845114206940d485410242048c20487590fce3aec7738ef10f4a17d4404536588fa44742dc8a1a94d313246eb84c31daa2e9c5348c8926ca523c7644a69a81629a49d88e84a8173b249d8940aa4831214920540b80da130c76a84c91bae01942629289098203cc74285ef01d21bcc3758eab1dda0adc24280bf08fa29662dc8a58a76313246eb84c31daa1314944938982f24472534c4c525124d9494594c509f63b9c01b809b1042222c22c8617032617bc07480f30de6203c3778eab1d323bc414885f514d14d96a62933f89f63b9c99f84bd26c94cfe262928909863b5427d8ee70aa213246eb844d098212dc99f93659a7e130c76a84c91bae4c0c379880f1dda3aac74c848927614cfe260803b23da09ac05253038dd61b6c76f528b9902131c64452899db6131c7755249804a030c923ca57031d48ee0178b7a80cf019c9c451e3897611928bac13d289116fe2a884d70b7d44fe0928b02958f010c2354ac1958e14dc56050c3898a139278bc44d2515304602484c9254a20a45ab4bef823e51da5eec06509b611f25d9c4d92605148606b852083bf077c0f083ae96f70124264943700dd1b2e02486ca96eb270429989be96df12e42354b6d82aa423a580c4c315f317bc2724a0187262802579c03f08d52ba6267912495cb172c54fc4c909c92a760b192a495370a640524a5b8512027a510c4b908c526ee25e8143014d22064408e010c36382a440c6250c3a38c240fc4bd028e02a23b0c5212816147a32ec1d1096200f402e802a8b034b0c2bec04508d51186024930b00e107fe262859e83f70c2418381fe83ef1e8478b41f3828a0f7206ec4b503e626ec3d0846101ba4a7c5b640dd93761e842be81fb03e607dc06e84b5095a160421a87ef29861b3c36a92510ca2430c3b0849101ae285c51085291431160606e89bb0f4a1e8432e8581038d1b2e017881e8cbb155c2a8931329ae2bcc1668a5a88c326ec3d287a10d9611842aa8557096a0a9432e94c3248d1b2e2ab84b5095a0ae457f8af28cbb2be413a46478cba2202230d26713761e9406e85550aae11849188341247511864dd8581260e499c3d081fb03e607dc06e85570aa22bcc16382cd0596296c54d87550d96494440386470ca2457c06b849108c12a6e2a8855701ba26ec3d08af3059a0b2c52d8581096a12b436787ef038d2a5e3798c7894c71bcc74f4a5b81a60642520c03325e62d5a4ddc1fb0aa62a5c28484a714b62a5c2bf80dd153a028c00b855121ba12b40fb85570aaa29048da94c9153645d400d919114c6120c89f9267058e096c0d981fb0e82123c348846188c252bc4dd80ff14112a760fb8808953710bc54d4a5b83ee533c06e81f7227e)) (q (ReplayFast.packedGroup 6 0x3d2e312861b1e9552ae2a294aaac77085c01d824d22b958e636f86f326d23aaab1bc7bf0bea201a8d1c365234558d64548889218e3a228aec34b05324572b19c0c3005558c62f48ff4ac5f000ca6f515da2ba0292b16c03928f558ae126823f069558a6863888b11562c02a5fc513297d589e069834aac4b02ec25584af09be00ac13d80b7021f03640875623852e466ab10c6eb1eb1587e379961d8dd63604a378d838dbe360a899d133218d586e45488892c33431c69656178dd6585636f9000a0071bac3779002ac271bcc69751e582424792af8c4db2be158463df88c4a47b137c0c0923d0235582e2a5960a917706ac45d8578ac1f1ec4462560d897a04f48da560b824615caa91c4bd2a4547f60eb91fcac0f074cb0356098186046ab03c381052e09caae3c8db0d6d52fe0ac854f0b6146f614d838102765204a5f91bd015110a621495c6ac0b04f4b01c557022d578e04a95e2ac034f4425b55ff827e1662087c3ff021e062aafec12f0ba6537445d91e49e2f12f478b55fb825639f287ac059007a456a876d0ed21ea39a29d2c20127494d4600c9350abf3011c9589216a7eb01849fa55f78a96049c2ba55f5889a124449355f388560f7a941c063250557c63aa875700ca120aaf7c16d022d39de73f81311ced445604f911508ad0afe15f8177016d57b62a5854519350206a3182bf05764e2426d80650102122423f847d011a1d54840871d213557ae26384c319e152d621584371d7945fe218825505f53e362e785e71f19297e3aa84828103518c15f911d09b64e4402c825704a6297c040847f08fa45fc06f909294bf094c12b9463057e0aec88e84db089a4e4402c915b14be572424187550c7252d2af4c48d0111579e096932aa16f013c85b55e5ab7255a2af1c54f10cd573612395ccabc3152c2a28f2ea7ef137c02c93f6abbf0c341848118abbb131c2a0506d8bba17cc83655db82aa1ec42d955d9849a0212aebc6432a014d262b09348a64709e49918274abab1314a3d55d3804a044aae8c4df02f202f2ae7c01d0052080aae6c31904094cc68a49330ab97180c2cd55c98eae037c1a555c787b204341ef542f8eaa50baae2c2f505ee0da413054b580b2451c04094b4ab871164ae0d1332b05558606980f4a7fb00e49fe460f8e1a183aa01c4d328054e76091939c820f025408352b3812a4acaaadc2e52ab5447e093911ea7cb133c9f25249a4920622aacc4c310194d860179360a5df048c977531789ba4c5a87ec03324550d561aa90fc820b048c08255378bf254daaa6c7dd2ab147ae26791eaa97b0a3ca5e40dd8bf60372274c0390c3d112622484e8a9cf198cab0431386aa0c4aa68c03d29cd5276267949c87db0fb4aa652c1852e5342131c6a104c51d7e2fd875ea45f0a4491742d189c20b42466c1712581199e33388ccaa4b12f4a9251e38086478a563c4bb158d4dce3509372a9930d94a6443d38e7e0f4aadfc0d722314a7e34d929ea2831d5c8a047678e6a1d9aadec2b3056a426aaddc42b05f5240e42989029e2f155c78b55b9a2661162adbc3f705a556d645495b38bde2a7aad8c5450b6156be3a18634ab5b0ae417b535d85724d72ad5c4c928f5442e88586ceaaa700f4aa9416f82de10840e355a98c1619e484155a78aa217dc2cb55a5854e438aad1c4bb10b145160219144ab43121c94e4b57809e2d5aacfc4c329714ae6acf808725720222acfc05d00b6426c8a3808cab3705c4acd559d85260df415a8272ab37157409b8114ab33176428984cb0b61429601e90a4ab2f0dcc3b450ad807e122c856559580aa4f0aac9c4c9293556463528866ab1f135c25b558d80760a54050558b822a12b405c5263a4c611c2ac4c4d3054e48e297ec4fb25f9561e4438891213a206ca425279809249e2ac2c06f07de08440658ef4ab0713142e784e4aad31314ab4558180924e1aabfc5450ae955f614388f8a3a3113c8e8538d80924e3491553f984664fe4867557b806651ea3b2c7370ec947a6a8d90a28af7112c27f857b23d155e6261802f2846026a9fdc2a727f5434634f90d0a43300bc90c9245296d55de22385450996219aabac8191156526aab9c8ab15f155c602791deaadf013c40e956d9126477aab5c4d327bd506601f848708c94c4e2649419101945d625e91748223044498953fda7fa1162ab4c5dd09c9232e0af84d30ba61514465556789922032ab2c4d3015d4fe69fc8890a9b713ac28e53b78a8a4eda9c8c05922f54b2e0af93909213242491846d787da1ddc1bc92cb0f651b4636b84af0da143f618990fd27a552ae2e794ab1172536a968c44d00d24b428efc4cb23bd519e15c94669a8f1dd43cc4d439a86351aab1c7452275558610a86c10eb919c639286712abf0d7c3a4419181be0642aaec86f21d1556e1ab86730e521f9ca2255598e4619cc3a443158e5e0c52189c7290625555e39f831ea16b1fe41b690b4aaab0514aa755538492081a99ec17502f64cf2aa8d1270f6553962fb81c4a23f152ca72911f0139553e3d2859aaa9b1ddc3a5554b805e01249d48070aa930d8c3a181f90645551639c9544aa8f110c55b554586ce1daaaa1c3670e720c7a962c4cf258921d643a8822aa83222c435553f889a113c290553d925a00aaa9dc7eb216946fe0b68135237e028c00f84a30171526604494992429) (q (ReplayFast.packedGroup 6 0x3b648c9936b1d9a148c76f8f970a261a54b3a854313e205b409c95ef04d202da1d7c53b006e1bcc1d794b710422064b45968f11423202b47c6f323055a36023922aad171bcc73e43af8a760ebcb4554bf8bb252fa9dac52727690ebe37983af0c4a3a421d7c53b050e493c3798e7d0a7600dca5b882510ee185c01e86f32d1a09440e991f1040e0c3c14b83af1d655a3630d8edcad170a1c9275689823e0692abfc5d32afd57fe3d295fead0b016457b536b80b23fec9b55681898a1754898567f8bde130c898563589ee58d435b56759db6578c73342c9a41e0b2413943af850e04ac20783aea9d7238c92754a9a4a6483a534c6e10dda418a2a6c11f14d215329d1d3a304e9075622881d500554e8e1c082a491c7189430d8fc2875f1abc1d74621823e3b6c0c08e668c33155c08d454d823e4e8a273d4a90ae911c647187b280af1bac36f803701221114927809b298a44c431086190d4a2074433889309ce15342d188b108e211bc46880570c8923ae475834aa85b130c87353eb8d4609d28dfc16d28bd46ae1b0834aa31b222486350a18c2e493a7ebc3090616464257bc03d21412af602094ea8a772bdc29d8abd2d0a399c595cb2b237d2af657b853b2d0a2af400b8041285a46348c18fd6a31b59d455ec53b2d0a025457b918d27d6447455e91ab2cfe152cb4094ed1d6604a43cb86e11f8a13ecb3cd48b218d2af629d968527d644748c6809515ee1114a758eb32d122af47f68ff31fca13ec2a581290f2e3e5c45c8576957b2bdc29d968529d63acc9f5911d231a03f422982851db20a64b3c848f09f6141455e5689a47e5a12b3ec4fb2d114fae29d9685231a2bdc0aa967d2cfe152ca768eb302521e5c27d93eb0aed59f6270967d0a7605e4b42918d15ee5a2c2a584fb29da0b3475991ed02521e5ca4590c725a632eab45d0551f7e431c4438893059a4d9ca31804723be40e2b3ed685247e2bdcb3e5689a9164b4ab43c88725a5578e26895e2ad0b2bdc69b56838bee15443e45681888a3e647f98fe5218e3e5c443567fa0b21b847f64fd7888a3fbc7cc8ff309a23f5ab3ed1831d4559b6a768eb2ab17137c0bc80bea8bf4b041c08137096a045a788c69f232209d414b909111892bde29d961315ee1bcc788915d8dbe3aaa7ebc0950a9e1a54b364fd5a2be071a788d675088a46fcb398f11098a17547ea854525a613ec443888d219615c43cb86a72bc653b47844fd5a31a3a92788d18d237e3fd478892d309f617842a5888d219615c43cb94ed1fa9334e3778eac998b1a9422c4b2b802e00640b681352b152bde29d961315ee2cac596c6f30dbe334a595d36d0076499c3798b2b165a173c2a286df17da13eca76915d1fae3e7c3cb945f218d2cb636f8ffe96571b7c7fc4af78de659d416882cf09c24da45968b2b26620cd422991bf231a33349b3802100ca332424782cd29da57448c88cc5199e148c91887970a261dfc57b567ba82e477aa75c2a329d5170e3ab87530b8559e601d915d0532074c38580a509524c8ab3bc8a92b0559d600b9366ace70b34ae85671a42a426c046566f82f221e2b36d541218d48862fc87bf22be4882b35c797025215d2b34c7ef21c949860b69260accf0f7c13483daaccb1d0c1905641aac60c8439f8598a327113426d9463223a05dc8a4821b0442450424150f580b23fec01e9641010a113426d95f1223a08fc87a817726613fee01e80ef2bb122ce1fb843a8a77464c29d8ffb1165598e004922a875710241d54ffb9ff63a8ab30c45911b3236435b564d912655c2b22c695276d58d63c58598ac2346f473354019eba3d127fdcc811eba3fec74853fda5a63b628aad64508b13fee91f91829f2f1a5426688669ebb00cc8638625050208ac44893fd10365002459c53b1a6d228691584e1008e455229dd1932c2614ecaee86f30a7622844598ef38dbe3d6a459d63515f122863798e7518f2593457c453b8de614ec4508f57098a48fc79e90c7111622ac2cf48a18de62a5c29d923f1142131475348a180662284af286251d112286ab98f9c8a772a5c27086f308a648fc7cb806511663cf4863888d1142432c166920f03023bccb2f850f0b7216f4b318f5509f617842a5853b0ae21bbc3ac878b0ffe3d72459c06500661384229965f0a1e59842f786ef01d222cc27d96111ff5598622684e12cc14b9615386d09f2f13847cb8f511e7a130c86388871116224c455947d2972143c32084c309ca1bbc2e58f5d0f7e4b927cbcf97218e222c4558af909863a827cbd65d1f2d54563cd87a12a294b969729314aae7431c4459572acc71134b30c4bd2399597e23e84830c961252b2ec5ef0066130cb2dd4370419596632a8482acaf22249695655a5a63edaaedc4e1059a2314aed80bea38f17bc8e356538952472ab28c007276d593e0ea8614ac9b00cc454888908b2185cb1dc8ab103203a4b1d807496db011c5b6564b8b9e32b2a06c551281959263258482ac8f46f463956458c2e458ab1dc22722c7010414c9162ac7322c44688666aa1b2224a6c53e18f5a20028d1c4e10ea61d54166950ca32758e4751963926d2460e3708edea2bb00ec02c829903a602948c184a3094a4f848c991ed0056036401d915d2c76468c042556d800255b2b21c0032132537ab20c08726361232b1fc62527f958f61fc83c90871) (ReplayFast.packedGroup 6 0x478476e861b006e1164448881b110e10dc04884452562158c47c827d051e3accb2280ad28ce513a056c03701594ac676e861b006e1164448881b086e56f413e828f1d665a2c2fd8cf5015b519c02492b101595a2e21b9645838a519c36d8cfa838b186c01b84591122206c443909d009201bc9bd807101ca047411381c52d220bcaadec8f91db94ff615c93fcab0b203c70251e1874e373a607c0d3038d0e9e1d381fb12071bac2d5c80f1d2d0e9e1d381fb28ce16ac37584372a3e1dce36f8d0a8b5707ec1d3946703b600dc37582d50136208440c881d213a132436f8ba51a1630bc0249239015e561403843a783f60e9c40786eb1c150e9ea33969286471b7c72641fb864607ec8f0968b2d2e4b8c7488625086e095c17d827d25ba0a9c33087d105aa00dc0488445218e223c4438891109a4274413809f023a16ac2b185fb056a072c0e38155181e1a5426a966110ce02d43b9800b00a658fc0f383510e5e0e9c11c89030f31303e60c8c1b2c8916ae01b843704ae0bec13e8891104e027c08e88871126427496e82a701221114607969929a62ba40aa81c70bf23b7c7cb91d70b564152607c257006e1114244808d1dbe1a5426a8567181a303cade5699a07e40e434a84d50acd5a5e8f0968b086e095c17d92dd03f600dc70290c716e62dc413e84371122209c04f811d056a0acc149909b1d66072c09885fb1c855a2e21b91e125ba07ec40782b92b215916159909aab231b7c74c52e3886e095c97145678122223c443889111b6219c41386b70ace027aa27c5f90bf633ec67b964519e945c626c864b22e252ecb45907ea693224c8f551e183f60c8c4078c768d8f4d2408d41fb84960c8c21b84532b221b1c13e828f29c60bcca3382b5056607ec9b58eb283f717ec0fb81450f4a1d7c0fd8809100a0f743a8933523c2437c2a8913502ea50be25185c0a6d71b7c66e46c78d8e48a621b922891bf20b444b91ea8d8f0c8c9b5959128ce17ec21b81f7049600dc927809b298a185c41284f7285e237c3af8291289e0bcc10282a7056a0acc1838321066a1d8c8f088070d221a2c3cd87b10c821f3cb4b8cfb0d2a135436356978136207484e90a309921b7c0598cf102aa135c23b85c0ab234dac1918437006e564413e94e3190656ac6405591a6d60c8c21b92292b21542e244950aab23519cac895f3880233d2ac8c03701221114264809b249e531436f9131103a340c2b29590ab0f04c454854cba1364bb2986c29d05f548a614894e286470c8c3308437006e4c34914880f299609f4147951f1d663efc5e68bd12be63f1426a84fb2b0e115aaf9c2b90d3e0bcc9ae82271e0657be093954aa997203c0248037231653144109243103222a4037967f09f63efa914d30d245251e61468dc4a7fb0a4c17b530da8ce092c19184372d2a532c13e828f2a3e3acc056c2f3054e00dc9fe930d247202b422b84d502aa224482c945f104e51e479953fd905622249fe54cbad2a01241258323086e00dc8c594c5103a2084921909d103222a4037967f261b532c27d9058880313eca624323abde0a3c146827d0bf610dc01b832300921004a8f8eb3261a03740a287a50572166c40482f3094619f4868551f809209f401b9121054e0bcc11380710d624bca986c5fb086e3acc7e281450f4a1d7caf984d509ee532422b930d03891006147827d0bf610dc0fb803704960bcc15391211d66519c2005121806e132491c86b1224110062fd843708a605143d2875f03e6201427b84010f0a1f3c86f84570aa244d444384a3213a547c2e04323abde0a3c146827d0bf610dc0fb969528ce37fc0a287a52be620243b18322ad2b373cb49c6df1bad45c626c864b22e21a3ca5d80690ec60d2cb45c2c10f821b42af7c0370136203ca6292292bde519c01b882110320124037924311525a2ab48c1552d1f0a9c05655ef9042206401b804900de203c92188a9086e57bcb45d67f1d213bd606583ef055a3bd2af7c037104220640248071044e01bc92188a9103a57bcb3fc535153d57be84e8edf2997135491c82a7299550b601b942ca9970a441795229901e00dc04d8821103210dc914936b25c6089c92c8e032967136432590d0a6d7519c914c80f2452381436f8e0ca45310dc9145263ac9a221a919c03724862224a59809ea453092c14882faa3af00dc4488827013e221c04884450d2a3e5c2b39660a303019423e51158f1e48ca87ac0370b2a166c27b811d2229228602792628a7709ec8eb9228875f0ebc29d94cb11420ebc87a827d2336457287ad0f511420ebc29d94c52d021b7c27d8ea71d563a94b378cd2a1eb14ec1d788a121ea09f401b918123271ac422c5181a336222c45595dd09ca17bc77950f588a643d403284db2d021b7c8c08e751d4e3aac03685ef01d2597c07989af0b7244728c0c8f90dbe3aac754946f18f143d673a967f1d413fee297947c91433a8c1d7c8a10de60ebc6408f119eba3a424f8c80f19750ebe37988a12d1e138429d8287075e114c4f88ffb00ca597c8a094c509f63b648c0801b059a45049308f109ff732048c5881d1d9a224cab88eda93e30ebc37988a12d1e14ec01b94b71042222c64093fd2cde1bc477048a1875e14ec3798287249e189401b94b7103a0a1c04894c51d2213ec9b6805908a6111401e8ffb21ea03b476d8b8f1726))))) (q (q (q (ReplayFast.packedGroup 6 0x19ec1c687150e0614243da4647983e1b7c61b41b18e021c2c3a993e082ef02b40d8917b00424a6c0b682c302ee10dc17b834f8586464446282930f0a0e320bbc1b128ce02b498681b12d8605dc161946308a61244167929b03260b5401b80fb1f9e116456a8891104e027c1a782f915ce09841b1837107ca0d3456e8afd08321ca41cf887c869f29d417ec6eb2d6d05de05681b122f600841619463059e4a6c22982fd259a092c12a96c902ed0bf605681b109c25b0c16195d128c60b4498696c70d3a1f343688755268a0bf46058c1d18522c54261805683634c34b6b81b10e2e02b4b6a94630c8e10dc1a7829105ed191e83b8d0f20ce4034829434f8e2e114c05696d528c612440d8930d0156064c16a80fb1f9a599456a843715ce0f943238aab04ca2bec10a82b110aa21ec20c8417069e0d6c1c78add2a862bf2323c3e504220d5c158864708311c5e05696d50e2e02b4b6a845328c64c340d89665159e10dc17c824304aa05dc05b8061008e008405e84af044e0bdcb6b829304f6241c1c38bab20fd241e01b8907006e330466e8c9f218e04945484177891e05da567c80f17b129d621b8431186630d48a441b1836202b4b6a94632d6a10dc53a8acf053a0bda567c0ad28c649fc53ac453092200dc36d80fb2dc22b5422c86df110e33e481e86c1112654020d8c0ad2daa06c438bc24b2d991a26af188a683635b54b6b80ad28c6574445a9041086e0be412a8243044e0bdc14981b10e2e29d436f8eb32b0e3a4434a8037088a189486388870ace1b044499501207105de0bb81732292424c380870d0ea218f43444a9986120c2c13d4a75895a128c34a80370bf648cc4f890f5102e1e2cb3086252db6452405b81c9008e039403996dc8e2f574434a8445017a05b436f96752d4506c6b6a80ad2dae518cae89041086e0bdc14982f904aa090c2298acf094612b42578ad10e2e123c36f8eb3036202dc54c802100c209ec291933515a62b642d68fc12076415431291d7218d06c60b681b114ea2b5e09881251e591c5e21b82f705260be412a82432ba227c438b80b70042018413d8309266a41fc1c491d295a3089cae88695006e17ec919871721ea205c05b81c90f16011c072966100e61894b6e4acfaba2518c05e87170362123c53a8ad1063a1b7c567839f1d651c5e0bb89f1266e4524343867d0e2e2b5c3e786bf15b1410698696df218e1b7c4438cfd20c2593482056e18dbe238ab5ac6df2d695b7e36f8fc6adbb1b7c65d56db8dbe2f3ab6cc24b05f55b5eb6a930d04fa0a3ca5a82f6adab0adc056530da61a1bbcb6a96d728ce53aab6bc6ef261a1b743749062adab1bbc1478eb3085609f405682b705ed573614e95ccada70adc17a56d18c4a5982b67d22924fd5b3693f96cb88564582b63c2c32ba20b44a6096c70da94c36056930d22f6008416191a3268a5b261849190ad8f4d1438b87ccad8b0adcae856c384fa45ec010925e9f9f189430d8fcead770a4cb5d4fcd8c4a186c7e656c18c962ecca5d86cf2216147c38a87ccad7f0ae414982f2ad7b0a4c92f56b58db61b74832568b8042006c043513b8e8644ea250c4a1219615daa7fc24b007a542a981c05f0901429e1539606961f19249b940ad961e23e40564eef849253fa056d0a7015a3b743778eee961f429c981968b051e2c3ab45c28f1d71534e15394d2a6075ad4b45946726055a2eb4596b5214e3b74215827d2a3e538c643406780ce146c241423d847a5aee15982f0ad73519c72a56b5a14e5ad40e256b78dd23b82884d1091dc95ace31296b2ad6b240c1468e90ad67186c74b530b80924c2ab58c7530da15abe2a28570ad5b1bac74b56aba13a2064a4256a9877604622a0d4670a81438e0e990e304e612a41dd859cad4b1b7c37796a4ad4f1bbc75e5675acea221ab52d4671a1d5a86147828d1d1559964078fd0a14f429cb3280ad101e3a6a853d0a72619561e01b8cbb19ea561c86350a7ad165994853946f2d415a8e8638e90ad431bbc7488ecd218e221c449949d23d61904b4c8edaad3f0a4417a530d8dde4c32873c03721cd59961259229214e00f40e982910406554c8bf9664ad37026c2648055103a44c4a628893278551e6a338dd6a3c3116430b9290a14f478414690a728f23a441468c77051e1bbca5a951ea8f3429ca3c91e0a14f4784147824b2d36429c9148eb2a14f092c853828f2452519c9b550a784fa429c890569ba3c2092c14792291b91478605691e12d365a5cb4ec80f1d215a6e8f080ad2b7a373ab4cc4dd21a15a5e01b809b09922084898880f298a1bbc40c8cc32d2314d493655bd8dde383c312924ea3c302b4b4595bd0dde4782b45c0ad214a373a873c4cf21cd59168c5924524d956f67709467261b1b7476f4ef59dea462a914c42b2619478601b809b104220642649131298a14d49368c8aa14b1bbc6ec4fc380be42924f8c7510ea6201a0fdd15b213502b60fd8437015a071413e828d05ee27c47e182b90db63f124f8c28d0dd60ae41d3c6df1f99071648194ea815b48a40fd83a723c202b44f8803711c61164448881b104e221c84e84370092462c407807104fa3f0c11381c505e617e415393551f81513e0b88137070247622a0c4d50a813bd626a8049103a208484e8819015e42cc77a806ea563519c6444c0f981e072a056c1fb074e) (ReplayFast.packedGroup 6 0x93c5c982c48637015c0c189fd2d3a0a3c759827d01022b3c2b286770d8a043e94a81d32c0e12a425a86a10d465674139818b021e0d2406f831b040a185c23c811f1ccd0c6e184844506360ee41dd871f2b9613d487688fe8d8b06142d0828f1d6609f401b929503a61a8c13986210f9611e404c86170d6a2074102889307720eec53b8a8b1d9a3b7c36295008cef09f40c1828f1d662b3c02b89fd2d3a0204af8806521c22b4426d81d32c0e5674139818b01be460483e867705e60ec41024ad18b42074c1398621061211e49d986172b992b3e15b80569557224c40e4a75a1f602624fec1830e511d6615b920e8e53020473e418380ae060c4fe875914ea203c39480370136490c4549467160232e253ac7290dbe0204af58ad122610d3e1a7925e8f6f1ac423c47298f6e1ca24fec1832966241e36f8c888f6f203c01b828f18ee0adc4838099023e31ecb038c728eb3060c394c08118e9060e3948057101e00dc36f82d50cc2026ca1687590f6e490c45486ef2ad2060ca33803701360b5433086df285a3b520c1c037013620844458fbb1f720adc7de87bf0da219340c188792ca9060e5e48bcb030a060c1a584230ec658dcb2a47b78eb200dc394809b05aa198436f942d101e02047a194671eed1d66394924f0c2e015c22984db2be201943db875904960adc870920f13fa192cb2f86d10d16037c20385bd21aa1d8c28f871d069527f62f795dd22611d6601b87290136490c45487b72ad2015c03295f109b6208c4228821113e1b7c9278617101e114c15b920f13fa192cb2f86d10a1e037c20385bd17aa03a42f7907f0a7e1d6434549fd82aa3f2c0c080e90bde5a2478347b780ae1ca436f880f01021edc43ed4671d091ede03284db08a63d34161864b211e597c36896810b7a3d22394c05704fa1ca43db887d0dbe59748cd8ed490fb09f436f808123363a123dbc72900ae1edca3386df051e3aec15b86df006e581c43e89079042222c8c9487da21a4ab23dbc0570e520a3c13e808108a60adc36f87b723363d9a3dbd20f00ca136c1258e850c960bccb2f86d1085a4352394c72902ee59744078e8e8e5352cc0d84565885a0bca0d8c6df101e3a620bbc80f00cf0204739405780ae320402b80670cc200dc6e781772c8a06c4074918b101e020416a8037177e2f0c7b98ef521cd06c602b808100ce373c0bb81b1006e01248c58821103201c4113924f0c2e203c33082d50aca1ca407496448e532efc5e18ef51efd159632582f505f21b44345829d14ea0fec1b6843c8363020443e417784fa05dcb4e405780ce02040d8880f0e5213243db9131120e092c17c89fd0bde132489894c50122111492780370d4a026c41388a50aca207484e86ef0dbe32c46598b23164a329c65593f100ae055443c8cac93fb493c30b8081101e1b7c2649131120e092c37785ef196229d465949078bde328a3dbc80f04fa05dc63b4729810206c4407806705aa00dc2298c5b18ba092c3db86df249e026c6378617248622a417c86ef2ad231c46358a750e511ede4078c5d049609f417a41b1806e06c426487b72c8a531429a91308f6f06c4033827d02ee0a3c13e84c9101e020401b87b72a3e0bd421682271e7e552c230871703322a7a3dbc6ef1d351c5e26488a9114e22ac921909d10324ab4952819524d906c640780670102198416a803708a606c436f809b248650b445487171c0637bc71f824b2ad21bbc71d8e410e531efc24789df13fa289410887b68e2f00dc0d8809b1046211492786170dbe020438b824b0e520bd417c829d081229d46fc89071c4d29d632586d10fe61a2a394c1b10e2e092c01b809b10462114040872905ea0be414e84090dde3af4483c12b238d1ca63778dfa8e2f00dc04d924311521b7c40780811bce3834ab4864b1c121b443df8716836309f44078dc502ef092c17a40678362019c153803714ea203c62b8177159e2aac36f809b103a4274851946719e105deb52872880cf019c6408067054e373c024817723162074410909d103248e426a8081006e0ae4483417782ee019cb4e827d051e5b642168eb280cf05dc0408a7500ce132456786df22620ae4568c5ef19612b3e4078aab04fa0a3cb6c842d05724daa555c2b915331b7c66040678102203c01b8c5b18ba2c6c58c824b15321b7c927809b18de185c92182c1057a192c454868b0ec61364ab4834b00ce31aa54cc27d051e5b642168c6094eb05dc54c82a714ea2aac15c94c50dbe29d40408df90bde5a0427d8e51064617d414889f2955709f414796d9085a372254cc2a714ea203c36f82b91c1929d601b84c92242445c04d417782ee06c60d88c80920f48ac7bf41b1854e0ae40d8487d806e5614b22880f01d23d120bbc1772d4a0a9c15c803710fa1b7ca62809b248622a43778e592cfe44e243ed121214905de38b8177051a1ca63778cc282ef0a9c0bb4717ad2e56f20d8c081006e373c76f84d521d603a473e4177901e44846e240ad824e3972040c0ad02ee0164b6a80b702e647b425782bf010210dc17c82f7086e2a6414991470ea227c42fd81b0810302b40bb808127224c34b5a8ef0810305dcb6a80810c8f10dc96e4081815a4c340bb82572daa4db40408059016e05cc291816d23da12bc9c884530c8e4b742158431036606dc04780851532006c8a4822504f6)) (q (ReplayFast.packedGroup 6 0x304a321c1732be2301c6018059215a05cc60b864302e601648568c1717a61c3438087550eae18dc30e85131621300e0b98e0f171105ce707805927223d0c0b986bb18053e9e92188a903fd1ede94b901c82e705cc7a1939104a7056c69f41739f4e016485681731e864e4474c8fa7007e3d0c02c9391006a3f347758edf1d0a137c3db93f7017239bc1298155023e021404c80e5104617bca4a4fcd806a3d0c9c88edf1d0a55a4454924328ad3f1e92188a92ad13e9e7a18e0f27223b2235dc44b007e456a15fc125044b00d452d41d78d7611ba0b9d48f007e112c02c82bf27220adc05b94f502e605b4042909b03ae00ac11280c90e32195a7d0c6e31a792b3e567809a9eef1b6c69e4f438db61b7c7a18edc9ecf035c2914f4380b242b470786df1d813bd6147828d1f41383e0ad8e0e9de3137c9fa4e0f80ce4e447078d3e9cb3137c9dc4e0f80ce1b7c69b4e0b807a240a6fcc5e90b9e35726f7c4fb1a71378ea87808c83f701fc0fd4cc3886e17ec0e54883910604940988e688f3f1e7ca904cb98bd241b22f5c5eb20a9329e73d811f1cc930de0968ed8986b0a4c13a470b8e1643ca619c249007a074c9478eee985319048684c1f886e0bda60ed13b0405302e1249228840b08149a896a897b3055c8ce94de97ab1a7ca2d4bd18986139210fc21b043e0d2a5e6c12d1d692f2e27d8ed897930e04a7c4bc38702046a3d3c15522ed07ce2ab8145070207cc08c879f0f4e009406391ef04f12efe0aa94d2964b049c58144278f7e109a591d58318d52c6e0ac8de29633130ca114b15896a167257ec4c71ca12bee01b969a95cf134c9854add911622acad94ad3891211f2567d24311522be2545d2432b69067e40d922a833306640cf930a91c74ce49fd9238874f012499c84c927f642ca0d8c81524b105de0af93f080cf06c40338057010200dc567817727222a2c75988e3074d2a2e02b817727222b3c0d888f9058905de56781b100ce015c01b817715163acc471c12b013e208444584590c2e3bbc4714a8b82ee2b3c0d8803711f2203c04d924311522a2cad98e0a82ef2b3c5458176959f019c1478eb3051a0a3c0d88067159e1bac7d34acf851e1b7ca3386eb202506c602b81b1007a095c0338081006e2b4c5688eb3051e2b3a56cc64125c92b562938ae895a706c4545828f0362019ca3386df1d752b3e04f882111164782548c3fb0da92a2e5458056838b1e6c40241b180ce020401b81c503622b3c54890c6959f3a440d8c057159e4e440d84a9195a22a42567cacf2d392b46afd8eb2959f071402b8acf101e1b7c74c946f0bde00dc04d9243115244c454f84c31c05102e15e840a959f071402b8081249e00dc3128de701361324a6286df103a44c47a6889328de56547a141c5ad42019e02b8acf00ce2b440e294ea874f3df436d8f7e838b2b4402b81c52722019c47c880f074d2b4602b81c50526095cb6941c5838a015c567c067151742847774a778e121da24fec7550ea21a3a0e2c067038a05dcb4e8067006e026c92188a9101e015c12b82930dde06c415c85652b66383a23cc42d05f5019e02b84790e52019a481c3070616080a3dbc4df030202e2394c2490e51107615a841d05e115062c3850488f3019c48189fd00ae09f401b94671dde185c22c8479110e047c096909d14ee150473387b71db129de01b8479025a047c08e95e50dde1b7c7788e6f1dd63b9c3d29481281927f6a3396949207019c04089031cf91edeb0387b722ed240e04088ff8dbe21f23dbc155054e02ca205c2c10695019e146806711fe102c3db48ff851a3a44146827d0f6e047408f8e5d0aae0e0408c802524be5642033c28d00cd0bd615c82f4906b559c89594968e530adcb4f46c5827e51d233bd0a30d82527227ac42305f1109e15386d4881704b474943bb860e46aa0cac2b92321043e916809880af043c6408057219e224440d8887213a043c01b880f26f623e41478eb30e52047c74881951cce0adcb0341959b9e399c9369607032a5a3a02bc10f00ae3b721d6c6eb190d0e363df831a8337026c92188a9103a42742649645254a066c54f431b857246b2087c057021e1baca3382c58dbe3bb20c1c6eb1d05043e48180578306320401b805713fa0b1492786170136208440c831b0306043c15b9295095e0a4415b95f9017d043e1c6824b006e026c4128877298a13dc927861701020a4415b929503a609cc10284a9096a1a8c1bb830f021e3acca30812b075a1e2c3cb859d1db1043e148824b0aca043a1c6c24b006e026c40e9099298a13dc9278617030216840aa8291056e4a540e98273040a12d43518377071a18841dc8e6721c64b3c76c431b93fa00dc162809b10422064407818300ae0adc1dd82270486095492c831b241e3ed21ddc057030627f416282b7101e00dc04d882110320eec907820d1f690eee0aa89fd101e060c5e88bcd006e0b1404d8823108a208440c866105aa0eec759812b01d243f490481a3009601341ab840b21510eee02b8183056e203c5e98bcf052615947e383bb09c2434434f88c52d7e193413b8427276621921ddc80f0dba3f12162c80f03060b141258e9086372f4c5e7809102aa494c9d98f031f82047c2a78834858b060c1478eb304fa015cb4e82c528ce0c6a162c2b7252a074c2578273017e0c2400b806300c2) (q (ReplayFast.packedGroup 6 0x230c0008827287547e6ad0848700be183c89651efacf613928f6c5d509ca505c8f551e185864b328ebc5ef286e48aa8eac03316f5466e01f929d08ca1d048cd51c789ba1b4a8dbc15323b146b62ae844d2b1d46ae26b919f80be11fcad48088a33b20ac44a8676a3371a8431b4147828e545a8c0c1810b890e3626e838ca2b717e495e491b9236219a0cfd2d3006601240cf8890a27347e47eb512dab424bfca0c5121824e4ab288dc13b2a21184e10e86130cb5445e0ab93f0a21b0274412882311b6432c87ed2c70d6d43ee269851326422ba23fec36d0e6a1ff43b446078e9a181cb1c40d581a6035405c50a18aa24c5488d88789faf112c25c945a9f8702ec20180b8976300f410383632c5649bcb194ba7824e02625cac4f301b603225c5c04128992776024956493b7277416f89da970f0fec1fa878896ff121c7e14b7d86160c241488272832b1b7c0ca8ba696cb019426d847e96b7132491c47cf8aba0c2418687ce965f13748ea4b2786160c34226951c964304e48504b1d82e60eba521c4bb11c704d493247cf82e2046a38dc2a71fad1c5e185830926b11c463e787fe80fb01f403c802a8c23125ca43454d814a12a4912406b8de601aa273c49b0aed098638d870906160c1c14f80412b46139c31a820a80d72e0c1308b7d00d62d92273c29f0082238a035c4c916b601ac0ab811f2b66086e4549483114d01ae5ad8b1d088e015403584e70336086c59044e780d62d6c5458b8b013a04745ca421b8992024c184830d172a047404e881d1046427486580af270e055487a811b09ce290a035cb1d08da2d6c13e861104fa0a34035854d16fd01ae19d8339065e0c2c388833d06120c340358067164e2cbc13980450896086a308c4c9005e1c5c30884e503324ab258ecb5b170e2c745908baf805e2dea58ecb8716b62e545d7881d213a2ec40cd8b1c89cf150c2f484e6833700bc0cd4bb184fa2c74264830b061248e41538272975f04749568b1c971751645d7854d053a09f45d8812b01392e1e5c58b8716b543d6184830d0c312e1e02f86bb00ce2e1a705c2a10299308625e93d697332e644539566976f00ec8734b9fa35e132404985e90246152c43486a70ae92d6e5ad830b260a1b7c5d34b5b96b60656185830903292d6e36f8b5a9733427484c8bd8972b0ce419e8309061a044ca0295de948b502440e4a4386120c345db91b71841240e2f781570349238e12589028ed700ccad5452f8a5e1392308c02f09922074410909d1032238a2a6c2491c1509865be8b8302e615345ca90f5163a112c185830d21f6019401580e902e60cf419780f1008a1c6c384833b0c221dac130863717322dfc1188a450cda290a5cccb9f0c232e640b9833d065e43ec07884850bde03a43088758a1f72e2c87e8b4b20fb130c83e50f5972a2e0c5c38067169543ce2f790f2972b056c5c1454d97060ce419e85a1172a062c87a410f805e153408f8009021d43d694d911d174e13345c54b95970605cc87a8b952b0622a492190fb02b62d2a87ec173163943eea1e8b1ca1eb05cc850811d027a17742628b1d169643ce89692aca1cf0c2c186844d25f5438e2ae923ca1c3016435d4a7f950a0e6453f50a98e5e351a502ca0d140a0e4450a50a18aae577a792c11f1e49071628d85170c92193c0e24b118c2e4c242ca4621825e2c42211d43d025a18820fbc809100a1d8c3e1834a838b108c2fa81f70e3e1eec0e25041890a3f3202bc6df00ad29662a8850f0b724a6429e461189b629648c0405780ae1b6c76e43758c22196202bc1731902015c26681731d9a34dc01790a901e603a41ba8c371db20264310c5e510462114850437580ca136c24291810a2e146c2d0847f0c92193c1ba8fcd1d220a3404d8823108a0adc90781550c4206921bacb8f1726172c2f88ee108460dd40fb9041233d42a62668ecd09b612148c0850f005e3b6c26890a9186e3b6404c85d30a8a1b7440e88231dc2227486585af29ba55fc3d88eb30f1610b42ff8804a15342a4568811f2126399a854c4cd1d9a3b6c2ec802f0132208c42290a581d2428685081a486eb108c0c285bd20fe0dd2850c1550eb10dd61a587630d2220041ba86310c5a45b41924fcd8c623f3202bc6df00ad424e15b872985261ca202bcd3700ae3b02132c26529f618e41034e598542299a266c15b099a396469b5077876243fa7d0c3652c8139662668fa11cb1414e24984649f4300bc0278fa1099a414c76e95d7033e226a829c6db1ef93e8602b8fa09f9b011425c84669f433f34266922f1d8113367d084cd02e641dc8298c3ea0ef1334b2e8d2b1f43015c266c4cd1f4213347e6922f1a6513367e6817320ee13347e78173245e31f2266c4cd20fb00bc7a150779f9a1b8c741922f1cf1414eb2e8c3a80af05cc02b500d8b9650927e6cfcd1d2205cc63b8d2d099a00bc7a18e729f9b40348298fcd20ee0a3469550779a5600c458c809a9f9b00c47e65053a0a639f2836c2b705260e041395053a01a190c69b50418f761c7a806c6df1cb13f3e3718c869f9b13347a1c5ef2cb539660b98c809c1f111c2a28c17a7da55c2321c0310c85300e1c0815297930d7c11a4b118f2e15e2394c557027e2f22386c0671cf1190e106828d268d05ce3948172881b103495a417382e6190c9c88baa8c871b7c0b986431cb2) (ReplayFast.packedGroup 6 0xcfc21c81bf2ac6289c0f883652c82045c19f843b0fa210e40d980f12ac615b45058aa115c20fac07f839b0eea44a4438890506421c845534a0b83e215b41b29641022e0cfc21d87d1087206cc07895630e462a3433987d10ada1c8caaf88ef1146282c553c39b1a8d2a365468aa707d603fc1cd877515b6351a0f8d5072c82045c1b2833f087206e40df956303e226fa4dec059016d1b0e361947083e307c44de4117822e5904ab18ef7087e06fc0dc89bd26a62dd20f8c533138107ae0f581f104e53bde1838ef70686457caef55fb804a09ea8ddc5d30b9e3d4a7d0c5570b29045e1b295fb022d15ae2ea9158822f047477b83f92caa03c42b58113022e00948dd456b823a3e84a8788830a9b01042a643a9823a0ea42b54a3f9d6604a47334a33993231340928cd893af14cc51f49cd8946129c2e245ad8b5a28cc4eb85a5139928ce2d385a914653bde1b28ef6acab0d941fb8ef79dee0eeab26c3f9031559161b295faac8701a426c9658ac830d9407b836506421d0c777950eac7b05cc691963980ce38c2afdc1bf01e957760e882069def1c041904883910657746984b1589522c5251ccef71d6528b6251847e8b5b28e451685ad139d57e6b538eb2abd74c0c23e84d90c71578e3a983fb0775577e1b280f48c33054c30c8148abbb220c69481291a71575e014827a81e303c4a87546b8ade15b44bc51a7825e0a2c3cb91a6875315bc2b68a2681e30d941fa83a90872074c14880f090eb0a3c3cb910c8cbb00bc89742bb80c60aec05b43a9837206fc1bb956308120c3c7d0910725d6197413e829128d657341d481311d4a1bcc76c43a9875221d404e546ba8d65732ae8c56b137e15a44de55cd9d3a572e3798eb2a8d734e43cb856b938628ac2b58a36a8cb51947f186df1fb5519637986e1204d2ec636993348cbb0fd41b283210e061c04a32874303a60c1c32e8027176203da32ec1b303720d9419083f50e020eec3819465022a197407b40f186ca0c8407887432aa54bf697e935b23bd46ae8d5946aa73f00bc9cf50fb82be174c2a290faa38f1a7c8e355bd806a44baadac0392b5556560009454aaff1a9cabf55918bc61e3cafb51c18f1e47025eac44b097a2f52465c4d311952b9e0af8ae6a6c700dc9b19386973f006c98240118992055c9ce80af00222e7c415553380760292986c15f261903562708059059e021c0448fc301aa54caac7c4c9110e222c84e889311564fc457485a709c9561ea339008a43f0ae490f436383e20d8aa0ac7250cda1d222a6c2990a99184627d861128f5160696185810e3e1d14105458b8bd2505440643cd8b160f343d547878f0e4c8aac2c6250c3a40aa992d1eb264a431aa8fd51f1ed943f68d788d721f9559627d92890af1469e863954d111a126c8d3554d80725b42707c4cb1c1d54860af81571e6d547e30d861d1e81547633e910eaa331ae48435517867e0cc412d53f980664fe25ccc4c9173154069f8941b17a153ee26b9518a9f300d4a7ac28d225d4c7e017931f293953ae34f8fd6a9bf490cb3b52078246481aa69c4c52af52fbe08f8b03103a2fba9d5c02f2755531e09a91b4a9770a6c0a654958f5628daa47c6051435520e89290e9896a4b122b0c27b004a046a2afc5610abe4a0256dd4c722510d8e1b195568837085c56d441787d643a2193c41b064e105aa40c38b0a7551d620a910327a551ae02f8487007e4c6404490dd2b524c0aa30c05528a9515e4539568a8ab55a4a0d9386a3f300fc8fc52658976499285cc0312171513601f848700be022aa23c22b04663a5a854c399215150de0c984cc883b0a4c20e423d852208f2534c6f314d150b63799616a3fb0b1c8fe50038de6400aa12c1af2c793e362f48f8ca7ef17dc9fb5423a1c2523a9efc17b2d054ebe00b93d4a5cb1a7c97252db86be553206dc0db275d2f060358bc08163133c058458389ba4b6a2bdc5830af54f4625a93d0a6eb20ac9219374a41b055c2f284fb0a964834a43964311714e7e9cf943c91974f7c465881d28a9505e92188a9293550263a085069e2f1a7c78b540582c6153c2ea90faa7f700bc58c92ac9e87130c7a153f78aa251aa56ac89315a94fd609a958ca7db169c75b534d80aa1efc26e86d50d9e0a9c320934ca7c30a9c95351ed899247b29ecc4cb009e47be2ea91eea567134c049909d10ce00349c34f97888e3e5a895c12709aa055c959881d28760004001939c9e1344acac94ddf9e1205cc6ef53b9a1460a9c32353b3890e017c128863122de4bdead094e109464bda57bc05f15ed46562459194a72312f49aec14323694556113888922a945c62429170a6b3019c1d75347805e2c629a0c03116f5044627081108e3345ec16794468c6f1c6431b41e58502079299bd2e72643595c41544e7a53a00fc30b84650d6e13dc27347058e321c142834111a6ce1a7c1668021004612dc05e811123214c3626a93d8a61352ec99752ff80664bee261947aa5cb0a4c9ae52c78f1e1e5c75e5223852e488a4ecc9eb05ca276295ec13104494ad68898ae8a533152c2e6928f82c643ea355c6ab08a944468888ec2a4b3006400f8088a47b008400d8088a4674d049ba4aef9bde34ca56fc40305a52b6e20195c8874b0cf438e851e87470e8c577839d15bd0e8e1d183a515b548b614682871f2948a6af3812d2792)))) (q (q (ReplayFast.packedGroup 6 0x137c8c0486ba19221aa1e2c3c521fd43b617690ec86df5574476407d86de299403e80f687a304341ff8aa286c70f441b143558372470a0f1c66d03c60d52a0ac3e50829440e1ad841922065052acbc213047148667728d3919063a9490c8ecea7434e8405f431586a60c52ac2c56f1cd146460129190aaab0db43b442218d9e088436a554f825e34c231cc31b0c710a2601a82890135484e9e29212aa93184c32d845100554e6e1f2821106ae4e6aa94d5851f59541e15c8c3492131a7c8c88c3521222422a3fc5fb2a9d435e06e946c86ff0dfc1ed460f8972506427f85012b42017c243803f095a155432490e70c1e1c7a3b2d0d70eca2dba9ffc4b9007e122ca5284650c4e18b427f92510f3e166a85fc41d2571003684e869510ce003485f53f989fe4944b0046498eae1d5423d461589fe1c7c9408b0e88c712e42a985552502118c28084ad096a49443248615004211fa9f4c6512c9d4de6928937789fe479ca365371866a0cc40c74ef7851a00d404d8821103218741188ef69eeb0a640e98f7522c54d461fa83f723214d3e2a2878f26f1383e11580311c1d466609d82a122891dee3bd9198815312f40544bc984220b745e4532d890a13fc510531187f2063a05bd26102da007c05b44d18a8a1344a1852f38aa25552963c8911036221c84e83a69e8700c47a14c1d897647e20f5c24903d648f460e808ca507095c874c29505e93f3626e888721d23f32911c25724ee09128ddc27d2b492c2e3d592c7161546ae02f84890115464e01f91aaa2530a0474e512381e245f2883c2cd28c543e63f987caa1db0da410b825a9f9b221c44591251156172c5e846a3827e50d21c1c6a30706488a7e1c73f06413dd6996820a83173f0c0c54efb80663bea792c04927f13bee97993389def212c005917880d301a432a847e8aff13842bf4e0f80924dda705c5e1225d35be53280f49a8f122c7e6457f8b0e15fc2c891f69a53092c8b14c37a8b25212615ca671c162ac25dcc28d231515ee280857a96fb01248624b75a41602e2356c54b024e1784048844709ca22a492191af10d2027435695f696d337ec8b88df683ab075438f478387f61e0a5a5c40326212b86201962695b71cdcacb4aa78e724d3a070c0e116d11d86275876095470f049ff4aa184ae542a44cc01902291af624d85cd28fd075e289849b093217540eb88c70d7a16ba0ebc513093222640eb4245848a017402d9670848b021c044824521352a3e21b915a951b1a547074a3b8d2a13544524a2b8092500a508d09d2781283e2a285cf2651277684f89dc93872e0c0cac195171d23ee24985308f9b4ba45a5469d856e2df21e3c6eb00662bec058888923250eee26f85f702f246820f8c5d32b6106ce58e90e117f1045e0a08ab0822716f420380df0f9a1c5429240f1910a005c2428bb309521a74232846709d64a0203fd3e92c8a01fc07883c507620f1c1b295df0366107c21790ef2a92080408b81f100f6044a0f8c599040255243a1808908ba142422784ef2749045e03f83652bbe43bc10095490e8603c418381171386282c02e8088822f03c41e295df2c8a10ac1e383bb022e07c475243bb860e0d9407883b1078a577c0d9841f00fe43bc0f782010776591447d9549155923ee3ab953f24de00ac8a091d91729045e07883c32c8a0eec47d4113860e022492c805d24de044caf1811691f70b8447d4a0b88ba14124fbcf5723763d524e9c45113a5116e01b912308b527be227844b094a166c28549d78f1247424e9c44b0c7926fe7ba8f251b391cb61fd87cc88830fec3f98440847f43b44df8d3880ff4fa407883c300fe53243a2872d06ca0c1c11f80f51387107c84d870f8e1e141a11fc03d047d270602080a0937f34ac0918d28920300ec050407fac8a0eec07883c300fe23ea0f5c24903d501fe1dd807f01e20f1c50d8a230d6a270c51d43bb8e7203c41b283ba80ff03c41b2807f0e720eee4df876880ff01fc4e0872d01e20f0c47d81bf0c0901fe9f483bb2c8a240439680f107860f14041807f0142274c6be828d22ca3e6a4e9c36501e210ac07a49c38a6628a2480c0f1078a0f1c0f843bb86ca03dc07895df083e06cc0df89c107860f141d883c7010601fc48093512bba044caf181170775240607883c32bbe54a40df872d078a0f1c47d81f1050e24024e0c0f106ca26fe21780f492030a046b748fb93e627dc29989ee8437055c10d47df8076207a396d64501e20f141e3859929920f141e383b10e5a166c25492228e5b12d4911423f847e577208bc5c3022d15b687c856d1aa204b477d456d8ada43e20f5c03d242e022208bc7510eae16b45dc8c2b03d6045a1a3c347250519c661b8e7c8adb048c0938d5e8753310c6c082311ac907c61d495d083d707ac0f880ff137e1f7c4e141f194221f7c50641eb939e1f7c4ea41179382283c07f89d281e303c408b81f1042e07aca8741f1a20e07c21cdc91f05ba24621bdc533126507c61b293710ada07c40788a0f06ca590408b833f087206fc0788533141907c62b683652c82045c19f8439037e07c421d87d10366275c2b7872d07361dd4553890111f623c443783210e860dec5058533151e19c45514a0bac820d9408b833f087206cc4e9437b87d60dea4ebc3652c82045c19f8439037e28dc4eb856daac628ac1b29641022e) (ReplayFast.packedGroup 6 0xe542e78e9d08823fe237bc0ff0fa2112c22687f112661c8c1ad841910fe23c4b2c87488a6f370c1958f571ea611348f68f5081c71d4c2258023004e1134246848f0a6e485404185bb0b6e038a29bc44b089a2024343848c892325e424885370a6a261a248c93d092224fa292c44f089a037c29246738e5e1c8c4b14355894a0074051940906a90686014801d0046009c0d046678052007401180270b890686492953d0342244a1bcc77507c60e541bc436f9266248c1ad874907c60e541b745c58a4254f22cec21715bd15be3128fda8a1b114422587350c690cae195850d04ae595a286c97b0656092428689348a731acc48e450d889603ec28e432b85aa246449a8539047324cc96d867311da449c195823900da595a195c0ff0fa21144226832b0422084c286891f126224dc84386b90ee114e64ca9657003a008c04486810a3b1abc497450d88a211341088213123e4224498435f88a2112c390872b0e4618f44c7423986be08e488092da8a131cd4ae744918a665912220c14528fd10f63398bc8883f17d497943fd80be57aa1fac4cb297d0fae01b8458828f12f40a343cd8c6249021d8c7fb079901a626c806886a70fecb3440ff8f1603fa058c02f016107de4f881f683f7133c9a6407b80f607ea18bc4d92d8107ce59081f2862b12a49e8430193fa3d8a177c12324190bae2fa90a080af064c02b423b852230ca105c451089a547207fc0ff0a724ef207fc20b06da1d4407f831705d62e1c21e833907f6474439a823a85d7082c1b680ff062e12cc01489272c9e1a043b4870304760fec220950721f108ee3578992841708ec4b7896b2c9e1a04357896c81ff03fc0dbc96f124903fe3b684b1094a0db41058509037a167417581b714ee03fa0dbc317126d03fe20f838f037a009c28481bf036e0db43a880230a3a038c1a5820f05de248c9a980fe85df12cc01483b307fa4f3a07fc02709620454177894b1286257c07f958485df0c0401384b1022a0c541a9856f12762534177897686a739a407f8916862b0c044a08939128a0bbe1f5835301960c543a7885e85d706f4013801d094a028c25881b7022a172c441850c84171db418b84b1089e12ac226820b06820ce41fd83f907ea199c20f898b12d2253c2e287390a4a259c4c1839927d9082e175876d06da10ec17784b300520ec49de876d041659ec24842ef85d61db41b6843b277a12c425283c90b3627bc17744918fc21abc4c242ef8fc2251ca358ed90dee3a92175d3bd062e1f64210876d06da0baca3990f885d712ccb3b82eb2bae4ef418b87d908561db4258844b0052007401184ab004e11348488865279e05c4868925f022a0bbc0dc808512e619ec24847d98fc2262a3b6c9330fba4ef2398c215123d143628681bd12291436014801d0046009ca9e4317a77a0c5c2864667896612c41a183f513ad14363ea87d313310c5e9de89710fb2142433393530a1a2594398876d0ffa0c5c4ba450d8fa64ef218bc50d0cf60c5a333c7d312fd0c5e9de87d3132225944a9899706a2078435f866711a2218418b47d98fa61f644c4497192de4ef43e9897092df10249de896f2d0659fc4ba86812c9d59feb4193bd132225d4b27850d0cc219ec4a99353132e0d5c172821312ca078411a967f109d1426225844f0a115a3e7578e63024a34ca3b3c73d0a07112c2278502841700a400e876704151476227844d0a395a0e3f193bc87830f5401483c0acff233c36e8666acf7114422587350c79573e228844b0c6a18f434195ce8a131cdc28449ef89621cdc4f743b7896600a41db4a91896612ac1fb8a90acef00a492f56758dd21bbc81255f5a22234ca4cac44b003a008c22695e92be90ec61d88278847725bc9de423784760ca411b498d88760ede1db83cb04f122ce2598029116610ec1fa827a8a3b16dc28e466d932a19b44c656718ea61de48e847678ece080a5c3c4b309620db45c3843c92e725cc3f0897492df59c44b887dd12dd59c63f387e3133114e649987dd12691486227844d126614e429689130a4224aab32d09d112619dab30c05526c543ae01790eaacbf019c81a49518cd219ac4a856558432197a3a2c9310d7e24da1e0c3c104f10c963a2832492ab0e4c1c88954a813129400e80a50792028a84bc9210722248a22bd2c5114d0b6601b8457298a221c16c9096a77b5024b2a8ead094a00749de96551d5a596e0338d40acb319842468926acaf112c226848f124d59563798ee0ac9f1134225848c92f7112cafa497992f225ecb22c44f089a14e4296893b0a4225da1bdc37b2a7950262258eca95a7017c5694a83807e129c2ac929d2812119253fca7f07220e8454156419d2e0a341458d8aa33712a48cd56398aa2112c28084ff2425242615c8908ac670ccc19094d09cef15142e894ac979b39dc5e6812b025e34e2b13c4dd0d9d2f2e5e58ec0ac0358e470e55fbabf6046205bc2b7016d09d6165869f04f609d41be82a4abc712145d955dd80ce3102ae8c7790e661fac3d455b187f206bc21c55a585ca08d41958418aabb102417289daaa9f0a8c8a2552b83a60a5ca954e779cee34aa561c77f0f59291e52385350a722b0aa46cf550bc23d4a6c4c33106660cbc19b833529193556126803d011a48f41b28202979b35545e6954f1b11355673b8d54a303016cb1950c98aba)) (q (ReplayFast.packedGroup 6 0x24ba0d0c24b049225ea0cec44f01c6199c39983b7277a1d4422882d5138645b43f5893705da249438f876f07d21dfc491835912420d9c18f81db0052009c00e80232a7a06dc3a5891110222434428891905f20d5c337819d083208d448b81a1041e2b821acc39111923acc43d86df2aa10d4e176892506a6038c1d983d52b9a0d4c1d983b70736064c1ac836f01c60f54491877f07a22b0c92a89170e6624bc1f3910312650dbe491826905be247a1acc39106de038c1a983b307aa1eb43bc83b701c60d4c1d983d5054a076c1c8839b032600a400e8023004e54f449b81b712420fb41e9836301fe24344888913123224bc428881106b219bcad243b385da0edc9de89f101c6114422782e3138645b41e1873f15860eca1e1c2e3089e0bb41db93bd13e2038c22889c322da3a741cd819306a625541e187330a122b0c216895687870b8c22782ed277a27c40718451138645b474e8955100e59c439d83c3085a25641e583e7220510b61ce86b112c10f2e4ab83d112910f0e4b1839d12b90f061f483e312d10ede1af892c85c70b8c48e43b39d3a24741c9892287370d4c071815309660f021b7c0e30e7e24821a9c0e306a60dbc39e873309210dbe1cd82ed06a606840e58bc101c612c42559671125a245449b836f036e46145e3436f88a2113c8b6836f0e3d0e6e496835f27790dee176892486c31c94332874886bf0bb43f4892486ab00a4013801d004654f407184b108a2113c25596710e3e24dc8c281b71d6d0d4e0718029003a008c013953d2a7e1d9c495852712510bb61aa80e305da24a439e8353003a00a401180270a061614a9e836106be0cc445943618052009c00e802306c2038a1afc35501c60bb4494873d06a64ef421d832f06da59c449987d7126d0d561db80e286a7129400e835501460bb407184b309621144014844f004612ac01382d506be1fbc3fd8437085a270c494953d126e245439e81b706de1c7c3aa94c1230a0d4a1b7c4b1004e1dfc3cd81191a850d7e16a80e313860dbc39e967106bd0dbe176892886ab038c176844b089e24a439e85910a150cae228844d0656195a176c2ed01c61144014801d089e008c0138355277a0dbc3a9877907f60e6ca9e837b0fca1c7c39989328737038c1b7843312560fec1aa87790ea60bb4228844f06f61c7c39983998a5224ca1bdc0e3065e270c16a82e108760f2c48e436f86aa0d7e9de80e3126e1f5485a893286ab038c014801d0046009c3fd87f906f50d4e3a28c26836f06dc1aa42ed81c600a400e8023004e24641768353126e0d7c1b0c7fb0ff217121afc0e3277a1f5449990f70d0e249a176c919096612ac176832b06be1b3a176ca9105da0da407184b300521fbc4c642ed89661144255844d05da1b4c887835f8cfe249a11cd42d14d23fc2105d5131d3906de2d085a50a4a24aa071c1b701c608e207fc1fd0415038e0718919126a03fc071821706c20b8448e83c327c6147207fc36f126a03fc3e881b70ce6038c10b835f0cc212c4013891912662484aaf82e111de24744518399281210bc1e483b3122a0464491823f0ac642a21ccc36f2b960dbc071891905c224741cd8921126a0e64134892286df06dc11cc0e3123208e449a435f81c626520f0c9191242078449743558b52245a195c4b3003a008c2558027089a0884aa486ce842f24641728924836f038c225801d00461134b2b8089091a1a0432d40e3926a038c0db8539126906de0fa851c81c724d407f80e3042e0cac2528451003a11340db90ed04b60dc41af880121120d542dd80a486ab24d4195850d06a906de2868935065606dc1aac2a50a7106de49a80e306561294225801d00460294134865b036e03ec342835f0cc2021c1b783f706a9143649a845108961434384863d0a3914362b480e321da502449a80ff085e085c195836904ba0fdc25984b1094a1144225801d004612ac013865b0c7a19e434287410e0252645ba95b70d9e1fd42ca8bc30296143232dc51d126915a649a8569036e14722b4c65b089a24d407f80e310021144844835f0ad1196e071893504d214e22ddc2690ad324cc498866906df03fc3e8836f124915063a88753100114de33686630cd2263a286c23f122911c61d7946486731ddc10cc47127a5038e25584b301c61b540cb8935126e247c49887d3227a243446988f129ce24bc0db89330cd24f4c49081f904171d0c4e941b78d061432071c0e307f606dc3e1820b0fe224d410c892484171d4c071833908a2113c1fd81b70f7a1c7c3e089350ad2247a071c93501fe038c3fa87f30ccd065e228844d2ca9038e49a80ff065612cc014801d004612ac0138925123e0b7c07181970432082c3f886d3126254f43608ff30bba3ffa10cc91f05be0f9425984510956113449985370da6086432d86790a3914de1ad872301fe1f4499a8923072a1abc20a892f10fe56a447889310cd21d220cbc44b124a0b7c4e180ff0ea6114422787bf0f761c7c2b487f10b7616dc49989171256065c48a85410a5224a2071c91f124a0b7c4e1893501fe14dc07189268ad3249416f80ff065612c42528029003a008c01388092a7a082c39b89310b2a24a436085691ff114de48f892505be0f9407f84ab004602ec19584b309621294014801d004e14dc37b88092a7a082c3698931266a1b044918ff31ffe) (q (ReplayFast.packedGroup 6 0x424436886412b3e225444490c71cf10ed6027855110f217d41f6931487570dec1f1839b006239ec02784c3076e0f041d582a12332451472d8dc3243e0ed4b5f82270dde01c4230881502c60ecc74387bf1d011066018804f088e10b21d5c3c109761ae43758031009e130c22383ab01260a5490f8419066e109c216c8a7060605a2213c4e52b0645620b4c8a702d2224c3a6959e866f007419b90bd2121106634f86ef1f1207ec8f68f8287db055428780af222651f21d5c3c1008612ec018804f098637cc6f587970516526c45488ab10e6206403882950572487c9df822706ee04741d582f287831ae437582b90d3e0fb420c8f69177a2eec0b486ef2b060f0220cd0c71f9a563c74043ed9be637b4863888b0dde22ac6fd9583165e37d21f4c7552d610f8e36f8e8487a70a8440f43d19852567a1e5c5a728f90f0ea4d8169812600c402784c3088e22a445388ab213a224c40c90a327e2567ca3e8071042a0fbc067822f106621b441e88d50c8a182443494a10a9605a21e0cf6b03f63dc219cc3391d090ede0ad837a8767013c84e889323662b64acf43a9a3da3d221cfc6eb1abd0e6e1bd88ff1ce50e6674186e310f90e4e58c945886f71bcc73a436f8aa2510a1b1ca41110e222c44988ab0a5e51f21b0c7bf2c4d0d7e74286e31d050d6e22c9665110d0d66060958286ab04c492d4353803a12ec13191a50aaa154c92892810a022b1a19cc4cd1cf50cde26e831a860b0b3477c869f20f200849d1430386060c14405432ba6024a7218fc05500210c4e368863909b2184a184c16309a6049c9c043078e82486a176c4f729c10ba67ef83af1c350b8e75284fb1d3d088e02a84cf273a000c9c1421d803a0874111802a843f0074202821e846b1fac872421989be58e2056c09d015a3a4a0f1c1e3190d085e22385452509083e2a88a8283fb047c99d911682bb133c02893f12146057493541f98aae57ea09bc381026e574c13d41e385260a5ca2381f91fe2585414d806d05260a5ca2383a903f23fc413e918b248622a440e8893213a07f47f4804f0986567ca3e84e50c82083c26e84e103c638742d380ae841f1a7c96286d3059a38720fec29b05260a5c0fc827d09b21a7c036944707523fc48c59243115220844458e97218e3f840fe81e32b0655a47fb8f5921ae400a0fec4d90d3e3fc48c5881d213a441c70e84c9009242cc213900283f30a4c14b944704623a220f1d4471ffa08cc1188f9c83c3567c555918a836f05cc0d0c6f31aed06761459128832f04ac147809c81ff173ca8040e3866a47ea051ce5f1d3a04a4752402993861bcc5c7402780aa0a1c9b1402385be505200ec01d277a0bb4071892500461f9c49987332ce20cbca9d4023803a4ef417689250fb624da00ec01d05da038c2598451089e12ac3e887f70fda0dec01186410d9e009c1ad8029060e1cfc051819d126e1d141f48197082a0e3c0d0871f0ede1dfc3d98923121a0e4c478891d06c203fa0d0c33717da30c4aab824b2db207f4345419d8c821144225866112a214dc0fc863a832f21ec893887f11e20dec1f4802706b6008c3e887490df61afc3d940a380520dec07182ed014500a600e80e30fda24dc01380230c820dec00e80e30fda1f441f4802905c60dbc3bb89210e8a19a410c4029804e008c3e880291242065c48688f10cd24f4a0cbc37b07d2009c1ad80230c82007407187ed0fa21d1449186690f664f4ca3a86fd11da0e74467891d0c8a09a4398402986f60fa401380230c82007407187f70fa224841ad845108960e44464947510fe198429b88630e7618ec0ed8312804f007407187f71265008e00e80e30fee24cc013802312621d54014819706f6007407187ed0fa211442278937124224641f493d32ab623d41ce909710a62474184877f04d21c7c48f873b03c210f20cbc029033a1d541bd801d01c61fb43e884b308a2113c25581970cf21b544e1916d03422484497891d073a078a0d0c37b04d20ba484b8e9c833b0dec00e80e30fda1f44176821705c6065c1b7893712421ae41f183388147085c1b182e28053007407187ed06f61d5439f8451089e0c1c38f877f07821dbc3e8844d005223b489389370d861ecca8c891e8053038c3aa873f08a2113c183871f0f360dec1ad87d108961d24393890f1251008e00e80e30fda008a013c01d01c61fb43308023865624c200ec2ed124a00a400e8023004e54f41af80a301c606dc2c8892908a2113c9de87a10f36067449081a10722248c184871f0eae1d441cc892a8343038c051879b0f421e940d041b78146038c25884a5122a165c39e83b7277a1e943cd819d12420e7c0d0c3552b96270a0cec0e301461e6c3d087a508a2113c183871f066e3f0a051c19d034200a4013801d004654f41768925094a029405180e30fd24ef44f881b712420f4c1b180852cad06de176892501c6007425280a501460f5410785210e6606da107c0e3003a129405280a307aa0dbc1c895ca836f0bb449280e308a2113c4e18e9d0e3e0e443bf892283430bb449280e3003a12940ce80a501460f5416a88590cce550c3d595d10e6624843e8893715861eb41f489230ede0d620cec2ed01c61144227835305aa249433387510e660edc9de87eb126e270c1f4871f22da1dbc3bf892306b224841b3831f03420bec0ce80ff81fe) (ReplayFast.packedGroup 6 0x1bcc9eb8ff685eb0bd425d93d709231bcc75243e38d3e137425b83e285eb1bcc17a86df2c523f74941902c85eb3e6c12b829505ea1b7c7e443b38de63f72060c26307663a5c24880c100aa3d0c0f1801119ca327425d877300aa14bc31c40c19d2e030464341e3ad6616a2060c263088e013caac80c1006222a445388ab1112224c40c959f00e2431c28686df097646bc2f481e30c260a2c3cb812f0cce43f424e85490a8e188c181860683c7078c53346139c4a0444809450d9fc2056c718449187663a5c1318f431a010ece13184910c7a196c1d986130cd219cc36f86790976098c2f4868b05161e5c3798c890a5e17fc3578295243e2b241c58ac3156e1432357d3e5199d1a2e25d8cdd0a5e518475b46878f2e010c25d91e308ce13dc30b88c10c4119e609d8ab08ce701540088c728cd31b7c13186f3198e01540088c9319ce1a7c15c91bd19aa19a45978ce30cdf05dc9e394dc8cd31bbc6744613996e2a6402a8011191a12ec29793e5197d0ece36f8f4300aa5564453931302aa5154a0f86691d323a542ae84dd0c260eca334c4c3112651f42878f071e0a13741d991432589196e131863d0922196c37986688cdb0b0c1f4466998ae056c63c46678f2e465a332c74d0e9e11ba32dcf430cb5198e0ad8dca8cb7198c332865b099a371232dd5591156206445388932b3e190445788470bd2199c074957100ea089c32d96991c11196e161929b0cb62ac2333c15b1c1919960ad8e008cc71bcc744465b823a541417c465789ba530c8c2463d9d26098c7a18c828923098c248955911522224b2e90c718ed12461319629092118ee00c94068c73515468345a9aab200e4adc420d841a599440a44abacba31da248d65d1979114684e817687c71374a6090c109650306aac80c121710e6601d80d486f704bc0918c9086bf02547e9433789ba12da131ce7b04c60dec1cc8336869f0a742b2433786f60cdc0b98263069e0d7c1cf83e30dd63a5c01a828d23da16ec7c543e38dd637da1d4c4c31c15098e1bd83e328ce0dec1f184ab066e122c12b89fd02e600fc248834f00d61a7c13184510972434c7eb84650b5218b427f925125020ea4a2c828d103a427431c805527e2055431d8e5b26863a0231dc2b90d3e4b94a40838b004a1864afd4639898637d422bc5d5225d0ea61d48de688a31a7c31e8457006a516431c924308a218ea22bcde71e8e0ea4ac984dd08ad18f6261827d051a0a3c90f8f471e7e0e043568e5a8c7747b42dd8f828c73130c7058df28b771374261809b225e20742e59482866f0dec1f19467066e1244651803507c612ac261869f051a16ec8978fd70baa32b2248c34f06f60cdc61f81731a2612ac1f191ed1aba137434f8fd7258a12446ad46138f7e181489242098916095c01f8631040e5384104829d2ac518262f094f88bcf137429b45c5854e19048e3458382aa0a9c2c145bb8986328c65585e12b7916a601a8e728b4b12e41758464803b00748c04591803a484a03ec01d00f9161600e877a8aff0074987457b803a2d2a070c01d01c115a600e8d6e8a9b0074532407b803a01ea29cc01d274914de00e91a48a5f007485e4529803a516a25bc01d278912ce00e84b68057007401544ab89661c342598e7909560a1c73a44ab875e2bec255452784760bc2290cf8d1f11142644483ea89670d3c695444fa9de378a1e9c03925f50ee61508901049215341dc91b8876f522c22a434f889e0d3c19b84bd27ae31d21a7c521069e113c1e9869f1fae0edc02193d51cb614246e1434f9cf6113c25e834f007602941e98527053239e437984b31e79149e1db84ab8de637a2227c4ab25d2113a228c8a92b25113e2558a67053612ac558811d08a20d3c379844e895739ec1f1834f0956149c14a86eb1eda095c17a4527869e114425583e328ce1a7c9eb84a31ce6431c96288868a4b1b7c7b744ab895614863798f5089570f4c22886f31e9e12aca468bd08a3b1404286c62d158d142e30b8d288a13501474045038a9e4a3a259d0c70962563c7ab44b19f9a431a255c8a9114e222484e90c72146546c79e44a5ab26229c84e91e88923229cac94451876e370a227d6211eaa3a743cb84bb232a5294a468f3d0c2e2a7c0ce90fd1151113658188a6889710cc21ecead08771a7c0fd44338f26179c9018a9e81ff058c07f42798f0e09e2216c839259d109e00e8059010e452c9058a6504ce26f21e9c6df07a510662a285cf0ae90f4e3798f5a869f0cdc63a427b8586138405e917b0042295c34f827b00c241fc18d834f05f21e140c087190e590e6e00e928d0972138423384650c5615fc2bd93f8872745ec01096bd02210d8e14d8110866f0e6c0188e7b066e0f8c1b183930dd6130c68986ef1ac60f4c6ad83b523da35721e9c0930d720f4626183c18832526a1b1ce7b06f60e6c1f184e106c60a341e043639cf60cdc02784c307a6007419b8e7b06f60e6c1f1836307a2356c25c84e123990f4627084c307a10f4e8f78d5c87a3526c1d5c3ab114d0d8e0188393009e130c6ab90c70c4a0d8a1e0cc2903c10eae44983d0866f0e6c1bd8e7b07c60eac1e0804307a60dec1f183ab1cf60e6c1e08043097a130c14a82b9243e548c19b90910da21904acf8897115613942ea8e8087830f041f6c2a1173e207a1e0c295260a0ae490f801b2a46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x184a105c6df1b61004616284c304c6149c25d86310afa13dc19180550cde17a4008880d115246bc31086730dce48bc10546739cde19e475d43238c6212ec2be84f70986098c19185e9101a22a48d786210976544c6e445278dbe5a4c3378055002219cc1289559114e427485182a71cde1bcc755829f0a1a149a339cec92cba3222337c6df1dcd11c62f4813b0de6188427d8e12827737046e4813b0546270222ac4fb08a911be01995e4836f02fc30981b70976056c238436382e6340a1adc3af1d3d0b3636f8ec8836f098c0db8859285906de26181b70c6246542be84f70bde139445491af059a320cb05862118e6446c63d42cd898617bcb1d84e4836f21645318859075d02fe2618263017e0d4c1ad83630bde1394453909d113a06dc74b8d951e8612e462882cd1a464f9488b8db50a5e3542166c4b909c2016434f85371df23f5c2a181552b3236d20dbc263017e0d4c1ad8363036e0b3468893e51a750b3613185ef09861394453855109ba4804166430586920d0c0c39188859b137468c83b109524b120dbc2630bde130c05f835306b61394453889d11260d8c03584e1036e0b3425c830508de00fc24594a508ca189c31691a326f111be7a184e10bde130c27288a7113a313c1fa866f18790c1625c8b4f1ae255c41fa8c411a8a00fc24594a50aae11943169376859b13842f784c309ca229c44e88931ad2364c7a1851307ea311c2378d4902e6190434f82cd060a1b642dac1550f6216d20dbc4e10aa248041318d691e8606dc623466989c214da255c4e1073312e431e4363ac362c021adc61306a702fc131806b06b612ac311835306c619a49f28f43190a4f9477484bd0a3a122ca5291e30c4e13fcad988a7213a4fc40aa911727ca2e6c735871f071658121b1d3e51d290d4e31184ab04c60e64339835306c6375424591e329b61a2c6e946af8de6371a1a9c26307323d0c25586230ce6321c62b84e11e8601ac58f83528ce719cc6e58363897a0d8a339c5ef09861394453889d1e8612f46718c6307ea1384649866f8aae14da1ccc6230956098c0358e970cde19cc24591e329b60e64345c51314310e667048bd7073119ce2f784c309ca229c449868b00d6317459486728d1755c474a467389c20d4a337c4c31f5e17bc27288a711262274ab883f5196e53c477f4669a7ca3b121b1c3632a6512ae13184ab0c4658a402a94551d2912ae13196291b8a2c7425582628cb74ebc8bd463d8aa214da311c4bd07631a7c294435b817e1b7c131862300d618f474c8f4319123b241ad84bd1cde04f42ab95b3114e42749f881552c0604540638eed17560ec21adc35b2b650ec61d894a48c7b098c74c86231e863224764803b097a375ca99842709163bb2311c6df2c523a622d4d3d718ed0836018820c86b7506c88b42f580720d6a060c55109be12ca05fc263018202fc02a82f50bd20044311863d0b523d0c32d866f0d1617fc972866927ca313c3398db48d170154008865b0cde13742ae869f05722cbc302952f2b2519be9f295931a9e229c26e909d11264b14851949d096a0a9c320912527321b4232dc63d1e8616a40d0866f0bfe196c34593e51b691a2e2f486738916286a337c63d0b5217a47a181a10cb619bc3798d808cdf1a7c24581fb291d19a66c2866f1b25196e3798c428c7b01540088d4527ca564c6b888a709ba157484e8893224a428ca4e8605054e190484a46238182184e36f8d3e8b170a2c3cb812f21f915263798d82893b1b7c6cb447385260e04a7b43b187164a021d5d191023502fe0608d11017e030437981731a5d02fe13180c1017e30e47a18d14817f098c17a85e90182130c24e86f307620b0c1d5880d1152229c449889d0a9230f405f8c4f0a8a477c02395da817f0b0c2708181017e011c61484728a9346bc22381230a960d7c1fa91150d26313c5978c54875713841d59558893b12742668c531e8635ca24ec6f30763310c7a18d64863f1b7c62942f5818234e20f1c0e522dd030613180c105ea078c25d831f0762127437993d7237a3a743378ffd0a5e50b224ec263173212ec37993d71e250ec613180c105ea078c18f84bb0986122c8f184f7093a1bcc1d8449d973230ac1f1c6f31cbd0c7e0f182f501820c7c25d86f327ae387402c86df26ce400218fc2630bd2122c24e831f0de6478c27b84bb09860ec69eb91bd1d3a1e5c097858a863f122c8f184f70976529431686270bd201ac3798c2b1bba1b7cb058e1f117222741fa83e31c35078e17a80c104c60ec474b81e3063e3c7c2a48e310de63f8428690070cde40bc303c6ef0dbe40d41c690328a9305cc9b4942c863f1b7c8199369063e38c21d8c26305ea030430386f30a9256d430991bd0762188a31cc7630ad10ec6337828b0f2e17a431c8257076118e637794651d5a10ec7ef46239d3a095c87486df2011184e131860700aa0044785825704c6015400890e90dbe3c822a4c5491f2a095c87486df1f61152602a80110bd2556445491af1cba3a2428685491d15181e37986130c0d0ec6ac6829513f227cc1d882fa8c2716a430985a91c26095c36f90e91c65184e0b980590dbe4d9c7f145a98c4a16a2303c547163a37122a4c4fb0c41151e70081731f291436150813b12011276245803b00b2286c2ff8ef122950bd6060826305ea3a5cb14902b0976) (ReplayFast.packedGroup 6 0x1186051846d017e1bcc6be91ed1afe564c453909d11264fc4a4e81550c824c5c669444b80aa427444990b30b064fc2176c61705d910ce2538559250252921e9c4c3225e16ec57485a719fd0f0645488ab248620648c582e122f103fe784945880232a5c261846d01fe064c008944103361bcc1468f9a81ff1ae404986f307823a92051c0a301fd0d4e25e82d3973e4efa051c0a3027a19ca07fc0ff24f6028a103c1d3053200ec1288207237218bc190963306620b4c9f59231239103fe339846d01fe098c1e9835281ff03fc37986f501450f8e270839b08d6124a1e9d60d0145070e97890b881ff03fc0b0c6f322b903fe0518673097a14bc37991ed1d4d028e04b846d02c203fc0e182f50022028ca3383d085eb04d498e41c3814612420b4c13525d5028e05181c302c2025c23683e3263a04d421940a3812e11b41f1816101462cac3578055026a130c0b482a7087905a6859909d0dbe1bbc37988a71d5a3aacac18168838711b404b83e302c212eca6380a282d3233475341618dd60584339809708da00445958dd102c219cc261846d05ea112c0b483d30cc2070c13185e9101a22a44558889103213a49bf815b18c61434440858b1c41070e0b4844b05ea05840e1867287a705a422582f502c219cc04b846d0022070e09a958d0ce604d459583d3218e1b7c448888b0dde206c4558bd12b06172c0e180e516ae11c463741c38386072c0b884371ca50f4e3398b2b1b9505a622582f502c219cc04b84c308da0f4c1318011101a37140b9816888971bac225416982d231da225c673012e11b40088b2b02c21aba1e9cb2b1b890bd6375809708da004433981351561058604b846d02c20f8a0b4d0b71d1905860b48673026a2ac40b082f502d2112c23083d30dbe19cc09a8ab12b1a339a230c1690ce604d4558846d08c21414ac686c088c304d45588e8c889719cc09a8ab108960f4c0188673098604d45588295014e02842538019022a055423082270dbe1bbca1090368897130cabd8e8c85eb19cc09a930702d105860b08ec282d31bac37982f508963a9474486df032602ac0b4444b8de60bd475286b90326112a17ac6730de60bd45218c7885eb1b0c7448e9f1d56189417a46c38d723a2474f86c32b1e431a235d28d253e18c49bc846a8ce719cc0db80fe8ce71bac33980ff097a025c2369273017d19ce3798e5f0ce603fc0db8353832611b404b86eb06a51c668c291388e070374220467388da098c33980ff02861bcc25e92710deb371c559835a8ce703fc2368263028612f493886f322ba1bcc5c289c308da098c07f86731d3e5014753913927ed19ce35c80ff24ce1bcc63c8143097a130c33986c31d4e54949fb84dd076a161489a46638a1e32249348c8487a31b8c77340ff81fe4ba4051849084f3137429b869f04f103fe05180ff1d85028e1e892e9014518d60ad8c6087a3028c07f846d07a2098c7318b990cc50f4607f8e63014603fc1e8843390b212a455e829f0082074c99187030e263dd431a824b237245fc19043d18a96025474686df1d920f4463e803b02e653cc6e58eaf025210cc3758ecb25c63b1a1e8cec91712064c16a89c30dd63b1c9a283d11b951b9e0a0954e8ae717a4131419d822e3a72051c6eb033a03fc26186f31d3e397c75484bb0a9618c42be85e1293613dc45491af0ae60474a8880a2833b03fc04b846d033a098c00886e70dea3a7c25d9265297654ca37ac09708da1bd400846e78986203445588190dea3a249bf8c78833b067407f86f31d3e371c25d81170dbe0444755419d812e11b40ce826300222e6437a8e5e833b1bac0ce44e7889a560a0cec0ff0dce564c45491af11ae1bcc74f8e891d5212ec55881170916067408e8e9d0f2e139a373ca970dbe064c379844b81260f0626183c11d1103fe04b846d01fe0f8e375801081ff0f8c22580ff0dbe519c773444b81fe12421f1c0ff02c212421e2ce4b02e63402130cb3f1a064d14634416185aa270c7498b970dbe431c3758ee71dca4d146e8958f09623b8a07fc16101fe0f8c14f86eb1cda092c37794211ce103fe97f86df02c2010407f829f04c24c74958824908a611b422595e90042485c1018743078a0bea225c2490dde538ca10917f084206e45d692ec81ff0ebc35786df0a96058407f86f31d563a9c55e80a308963a720b0c4c32af6130c37381612c5a39720b0c16107a61c3663b86fd82e637120b0c6df0a960b5407f816118ee3a5401d86fd29e63a2a37ec6df1d32152c09484330df70e3474d4161812a130c22390c70dd6221c84e889310ce4fc4851949d0d2e058410a908510b61912373c6f70dce0f8a37bc3af0d5d1b9e36f80ff0de61b0e7448eab09623a9a360c453091e13ec50b46bf875e315a345c4c323dd19ce019804f088e563c66294028ccf46d465a45c59f9a563c6674527a8ce40b222ac61b08a9129662f83af198d11c663888cd18d510f6b2991b482d32e943798e1f02d2564a0dbc041097a2a6a09dd09d1126428c2e2949c802302fc0089467017e0044b0981b7094a519c913813a86471a7c960413b836e098c261880d115246bc2f48323247e04ecb0584fb1b950c8e45491af0bd2199c2a5923f08e106de13181b728ce0154a2a86f30dde10f47fa41b7a44e519c0db923f1c5906de1d786f31c31004605f81b70022)) (q (ReplayFast.packedGroup 6 0x33e2828aef142d033623680ad017e004404780ef04ae277c16a89c30146033425c803f215a14ec869846500ba189c87795bf0cbe280c50c8a1f05fe0d443a785150426565c427881307c24ae436f8b5e819b028c68c91ed1b2617dc50d85ed1b320e3424e40ad815a019c00840ad815a41f405685ef09861394453909d1152490c00880cf1d1a1c348f690a327e2445c0aa8c77054e065c0c9806b1d2e122c0668e95150639742398e8a819b122c01f84b921a611945c08e951cba3a2c27f813f25020e148ec40ad819e024400882d50986111c2368263138603fc0d08055015a00bcabc80cd1d26526c45388ab213a224c181881929721d34a4240cd897200bc58c8099023a47b474a85510bee165c27f85011702164436f84dd1d3102b60088e9708da098c8f680cd1d2a130c63b8257091602b492c808f051e2a0c11b81b50376045472e86ad1d2502b68f68e9504ae122c92c8a83039e02b404e8171023a463a0e7c4c32486403418840cda3da004416a89c308da098c74b80cd051e073c2fb8c77046f0b5412b848b13be286c11b85ed10a252d443f83271425073e5eb8cbf039e3ada066d1ed1d2a15442fb8311013602740168c771702047424590ad257203340bd81c68623130c40e9243213a4494454919d21461374a6b82a71982191c7e841e191260c0ca5c874d0161075e01780550122111c8c581e1103a490c3a683030161073e12b803f091642fa0d0c0ff002211b413180cf1d2e06840eb83a92af209f414783112d8a073a1d4cdc502e65b1465f4311851e00bc04884c3088e38247038dff289e376c5d3854b294e20720ebc46d04c60b544e181a10d164f6402390ad165232f462e934509d233020d0c1a10dfa31dc017957916324ab408e827d097211b41478dc5039e15442fb91511de244642cb41a183421a2c9ec804718ba45ec66081d7016e32320d0d0ad008e1a2a07fce8d019f0a3407f80cf0341073ea488eb68343004401a81a10752026c9218461233a41a42dd906e83430ea4abc83c4819f03fc0d080cf006a0c42067c609051a11b4131803500220b5406781cf0136207484e93f11126490c8ce83d31a05198e545943a84c3089caf741a181fe00440d086730cc618240b982d5138600d4236828d0dbe1b0c13082628cc7198c304c4c30c11198e01a846d18d2122c14686df0d86393429d82628c8b128c18d43b1a3464d120d0c0ff006a00440d08311851a1b0a0d0c46d04c619cc01a84c303420a340b99153225d068616a89c318c62cc436f873081ff0a3407f846d0dea098a07fc1a1002203fc14680112af20a3401a84c3013644bc40e909d11260c449f88ae92cca169c1d88d0b0b76341a1d8c035098644bc04d881d213a4fc44498ae90b4e5274320815521460a9cb3285cb05aa270c77685bb0da230943779075259a4aec9704311806a130c89784b9062231b436f83931a150c4625c81730dbe175472a83b11c9d03fe01a80a3051a516436f881d206659d484e8893206a0c44718963d22f64784672804701fd0c46261912f27e216ec57485a7205d06860d0828d00220b5401a84c3013644bc06781cf103a599484e889327e22ba40aa85a70cc5073e02a80350122111c04d86cb26962074b32822f04524274449830321464fc4a4e83ef01961d3493540cf8022015401a809105aa111c04d8825103a5994426909d11260c0c85193f1293a2ba415383ef0e9a0854067864725ba10acafc82af10ae234c419875d0c8a0c440e781e68a770b544e18257007e27f49114389871214ea0d0c011034219cc0b982d513861ccca07917b268a011c3458b4083af130c22385d503ae1a24272473382e6241a398d34519cd06860088673006a068414686df0dde11846378c71071a31aa0d0c2d51386095c0d0803f091642b44fe8245019a1cae15a92dc8343095c16a89c3006a068414686ef24ee118471a8e2f086e191c1b7963710f20af615e87632b91068636f8e3280231bcc0d086f300223a22393c03725f51c96a3d8e188e4713ec70c4011901e0042390d47b1a3d0046379801122b91bd601a86c389862b3a360c64508e9162e0518d3c89d3075c26185e109ca229c22396510d150046261846d04fe1bcc00884e91f2a00d42c58fdd245a1bd4230912f1fbe17bc9b6826289d33a2436086f509d200d4261846d051a118489790031ffa17bc36144e9807e2e0c2458b8509d11bd601a84c308da0a34abc8461225e1bbc66785ef1d5a1b0eb3782628d833a249b48035098619cc2c18ccc8ce70a34abc45a5807e122c27440118de609fc00884c308da384c6fe8e1d006a0a34abc8461225e317c70d85ed0bc200fc2458ead0b4a3862274c4b909c2119423385010c4e4de2230c4c308ad09fe37981a1814634ba07fc2272695004600880ff034248b48f686f31f2a3f7c01a85ba834312e48f686f307623a9a07fc011014606848f684b90762028c69d401188c203fc0088ff71d2e00d413f91ed0b7641a2008c0ff08c200442748fdd1f5a00d413f91ed0b7640a2274c05509861bcc5c18beb1f36516440e909d112642cc9f882a702aa47b43778ff509d23ab207fc6f301fe11822c5c6091f29160e2f094f481ff03fc74444e989ba1efc47486d10866190496b85c889231efc34f844a88e34be4597446b891653842af933f2501) (q (ReplayFast.packedGroup 6 0x47ca338e332012424c79042119c263a74b1194648417082c008827f01fa07840279179044e298cb678dca841709fc07e846d20fa098a058c27f005e013c048801103b6130c223881d1042490c84e8893060620648518665297245e416e866b0161032e13f918b005e013c048801103b6130c22388a71156427444983031032428c9f8866522f201bc16b821101960fbca42835d065a1b8c9cb41e184fe03f4017804f012200440ed84c3088e1bac379820b15f61ac41f5888711120782105c27f00ce4d6435742098856074c15b959d2d9e08f461a8247095e4cc207ec0fd019a09fc0338b2d04fe082403380cd15f61bcc35885c507d5082613f80cd00ce08ea0d8c0110426082410581b107661b7c29341b1836209fc033801103b62fa45f383c68363015413f82d907822bec5e882e115aa06c2105c20b04124bfc166420b8022519c10492ff14c5082610580cd041231f2109c27f0022084c1c18461092238b424e84a5096240b43718237205512c694d816d222112965fe82d513864d8481586df268a40b224ec383092238b41098011099a149a248c3831b9609fc109846102ba11b4261944104c60e0c2488127023a1394ac185cb076a10aca1581c702da3c72248c21308da1184261827f2882098c0278011115620648bc82272d9d118607e83838426019c13f423b8de61292109ca6304fe130c01b83af0de61c92105c0cd19050826393827e82bb4fec13f40fd98fa033607e801104260824109846d0706098c066815d04fe019c00880a323da3b14105811d2d1e0ed40b8823b1d85082e13f821300ce0334236838304c647b4762815d1d5e0a3c04e881d0dde1b7c765820b1d910e0e066815d04fe084c03384611d5d0c862fd832682bb004410980fd245e004410980fd04fe019c777862f0c520a74124803d238a54ac1c181d32b3a0b544e18b8924de1c7c29c80c506960acc2b286ef1d950336008821301fa48bc06640fd842611b413f815d01fa1bac1908263221212c408e80111d7247b40928ee91cda05c411dc5f70476071a190c12b1d7103f60088213053a092423680fd2b76098a07ec6eb02ba09fc08f80fd1cd9099612496ca843750fc0cb415d8022084c0ae8215852208eca71415d893a1244008821304920b5401e827f08da098c258821b0dd6519c1488eef238a09943198aa706420d3475c828f032e1b7c566881d174a42740ae90a3042a0844552421b88da098c37580fd096209fc261821b1cd903f60088213053a092401e91c52a560e0c0e9959d1dde124416a89c301fa2e8c73692c324de031c29c44b1842605cc6ea821302e600443719478893b084c6058010892309fc1098067191d11865458196819b09fc109806701990f4e7189035205e124481942138896004412883d30c62351c3798213007a09fc752813122ca3a721e1c63104a2122c01e9165078647c2109c21308960f4c0088631294a12a46a386f31d4a564c13f80111152229c921909d013a46ec851421387a6112c00886f30426371a225c6f308231bac75443e3896a112a1e9ca6307a6004437586f31d52094413f86f315f60a3c74e8011007a459430b86df07d63aacac78fcd1d4d0f863c8841087a71bcc37b8e9e87971b8c763421b843656ca1e2d0ff29c50f0e5538690876b04c475743a98dde35021c2c6ef1b790d8e25c804507c50d4636d8d3e864f4f7c21b89f106de21e4b1b81750ec6102cae4864d21290af6a33801084ff09fc008946705790c463758d8085ff173cb5742d18a9659aa15ec0a30c250826856848b00420824047423784965b3a109c48b2d09082e2fc81b4839f314c0b98d24834321e41b781550a1e4ad49f840118dd6004207fd40f1b89033e66081731c1903360b98dca817f0d8c72640ada53645ec16882cf09c205b401089088023028c06786df002203fc066846d015a02fc0c981a1039e1bbc05184c316c22d8c1e18db2839f02b423680bf0326033400886df01fe068405184c30bf2073c0da88a7293634e20e7c0a309862d645ae83c31b6106d626e9482834317dc2a880a3098606846a094d7114e449426e8d3e8343028c26183b51a7d004607f846d015a02fc00880a32d8a344209dd09d11260f2c9f840ff815a028c69d93d9019b028c06680cf815a34b2066c0ad0b16033423680ad017e0044067813b01462c5c16a89c30dbe314c25880fe8277028c62780a3162e0b544e190c70dbe563c62980ffa68a30e2067c46d015a02fc00881730072028c26190c70dbe1bbc443888b213a22ac5e885cb0baa033c09d80ff0e4104ee05186ef218e221c84e888b11562f442ea80cf0dbe428c25882a70c8e36fa07fc55104ae05cc16a89c31a4a349c93b84370c8e239cb1b82bd2629033e0b98d21277236e2066c01105aa11b405680bf1386028c0668173162e31449a2831e819b02b405180cd1b2a348c0678daf2b26229c05191ed1b6a1b7c09d8dba819f12e405680a323da36d42a885e701461b7c6dd40cd815a004405180cd188e30e48f68c4f019e313425c85510bce028c18f40cf814647b46279593114e224ca4e86410dbe5a6462940cd815a004405180cd0916346405191ed1b26033c1c686ef1b31033e051849c819b004423680ad017e033405180cf0a76023c688820b0bc2564c50d88a7037e427485182a725b9) (ReplayFast.packedGroup 6 0x21c046968b008e017402d8259230614c425c90d308ca09fc313862d09fe52dc40e909d04ea491c385815d0e3e2f149c38b7282bb43d45b8815d180914c6245803f010e016c291808d04b25a2c2ff874509ee1cec29887510b591d1601f848b08d21a0c298473f891600fc02c80868b5b09d4937434386861d4c0c785ac8e772dc45e09229181919d6245873b289a1cf486e8ad32606128c33a94a48e7b00fca0c846909464afc8b5473b80be122c86d867d145a529239ac48b074a1cd239cd03923d6390a39ac03f0eae3d9ca6d8523228211a419a834100b6185ca29802b044e07344258e908e670a041438d6c8e631bac7744633a3ce4fa2305d02f0c3a3eba064c48700be00fc83d90e722824a84981847d0eaa128c257846708ca182c31990d9266613bc38f9173068a0e2c0644727807e017c243931928164a82392d0dd29c11c86a5686a710d51c362448af68dfb0a9c8be46f7890a192c26c93092bc51bd60218485164e29ac8f18bdd0c4e110c18346c38d863a9a371d4a528de187ca0c46c38de63b6a357c2870801109e21395328d5b0b449e185768d171364344c0dd0a6d19ce41886108cd757c4604466593ba462a2adc0372ba90c6652383188ab300bc01b8ce08a33276caae85188a7757c4a5443e1850a0f8209dc123027510ce2ad843284f314bc13c427ba34609ea056d29701590d1e245853a860f1d5c183433b86760d1a16cc559274d076e26182d8818b1564062401183b600422c0c0450b010036049800c8cbf12e4b1c41e9807207a216dc2db273507ae01e81ea88c71214231462980823dd230fc45d232518460498a3a868f0d141a346099e96547a2f9c5e10c21146616e89fa818b031428c45eb84c63dca2edc1251cc91746a8485ae86332b0452441ed83da176c2e885eb1ef50af611b8b1b1be1080626c805f0a7201a484d808a83df0c640f78201057916ee3f085ba8bbf00cc01b8c3a8ba3177c2e88f788bb717cc7c685db1f0513e64fb85dd2c6107b627c8ee081c3136402f8539007a022c95081ed01c258aa21cc03d0872470caec424d807a09341b28084872f48747594395941a28541ca8a3687230e5c1c845c5972a00aa2ddc7e50fd22bc22d1c5a316261f9c57645a38fc61f843ee8aea8b1729fc53c8a7d072a29ea29cc75714bd149e2f685e120e10e5e29383971401149e4ff839d140d0646ae481910b7a0882123c2471d65101e20384030da9091e56b82471b4d14863df85f9100d1456b2f8dbc89f332e429044e98092134c99c882921650b16162958282cb0124a2a401582ca0052258c5ff0ad6286a252c5e92c951276203945c89234b4c94992f48723279c4f4839113d5118632886ce889b208440c933882133bf454e8dfc816b042400480b4885b16f424143598f62524c2d94231846200c4264957526710b9e0948b0283bb102417341679e1244820b2c1630b9e507200ac4450062012404985cf2b06507445488ab02ca059c444881929b2116499c84f9045e08a40ee801483170d6486240b9831602e21f5cda91e622fbc82e42f7a8de0bda0f8c8232196211440e889d025a057c26981f12bcd0f4e420883f106e4274a51410182020024a0843d1aad2048422643c780124e021e0c50126f10e0e01c83828767537ca3b4383ab82187a1aed5952bc90cb62f795bc86073f9c5cc8f0c83e34ed40f842ff9e760bfc0928ebc85ff3cec581907484bb513412e83350a3d0bde2439319256e01a485542d9898a132471d42d79162242ca3842c18582108417b42c5915246bc17f42bd8afe0d2a0aed3f1046e028c0ae8f7a8277133c02a813a811f426c047427f806a3a42123c1291a95070e02781c284771b34347423782be441210cc1251ccd082e02a820a84272e4c5c7871e842305ec3e4420b91be4d0a0ebc0a31e8a088c781415d80aa028c9c391171e5d04ee0ab842c81fb049c73340cdabe63382058c0b119f202c4665822d197502c6a238ff104623e62051c0fd04fe04ec379801103b6028c05886610c6203340eb86ef0d621acc9178ead03321e9451e40cd81fa0044058922f002203f402280a3016218c45b784b902761bcc4e18dc7170a4f6410c8ea6816306c400894670895028e00880fd014648bc37980b11d49028e05880cd0022028c236921928ce02c4065c3d11dc902c609d84c30162130c13f813b0de60574098812708da510413180fd0022032c91781e19d3a371c8df8e5e8197032c0d8c6eb0589032e09d84c3016209fc09d86f302ba04c400894671d3a588c6e340b18162032ca4d413b836204ec07e8011245e03347e78c8883630af409d4199851e0a1c74e413b819a2a5a07ec0cd04fe004423681b101fa0784379821123160a3c36f86ef0d66084cac3846d019a06c407e81e104fe1bcc108918b051e082c05580cb0dd6130c37786b3005e4ab4272819904c6084c2e586df002210ac11b8815213a04ec85183d3054e092c8b0423788da03340d880fd04fe1bcc108918b051e082c06584c30dde1acc01784e5042609f4027917900de089c17982a7214620b444b8ffa84273a7475687a5091e288a108c27f268e03f2105c27f01fa1bcc0f081b101220044261844708da4ab48c5828f0416205c40a8819112622aca3e86df09ca143c35488690b460844109826328ce38cc8a890308427)))) (q (q (ReplayFast.packedGroup 6 0xb9c2778eb300761bb476e82512356074ca95856889df13c46e742e79b9e05a4173854509de51bc27982810dc23dfc2ff85cd02be46f414d8189152513ce2228f451f8a19cc98644ef82d20b9c37684ee85cf373c759823f0dc23dfca3786ed1ef905a6279870d0dda391455e8eb309f608ec45c82e702d23cc2279c03b2cda022437684ed1d2d117e76c845f1d9913b627d93f3117e08ea22fc6c3075e00342768dcf09961514222805508be13c47598e7d0ba6057c9c3882f118e16cc36b813b2c2113c611f8e7c87f720241fd87fe89df03ecb598e971efa0a6c8de828102be062454a44ed8d8615141d7800d09da2af4759879709f6173411d94ad2ada22e2276c4cb09de024c02a84ec89df1514702803909f61734a4394ad023a1e5c5a3890089db085c353847580aa024c26591eb042e4d6c35e4427ad662872203c0a31d7d0036379800d0d860ff41d784071b36347402a84d30126369c2138887117213ec10b86ab0d79117e33991dc884f34749a48d9a880f0a1c1fe83af001a1b0c7c9881d11261ce435783fd800e3b021fac4f109e60462006c6f300190fcea378348801b00341e1c08902ed0e96b5989e486931bb481240cd89a6560491c86fd1efd00361a480070d860e940068445019a312c6d396871b4e151468e804909a6024c84e86e110ce42cc6d586930df9033600682870ab252dc40e882111160f0c96980cc8787427467a8e430dc2134c91c93e120b100366c8902119c238ac2ac94b70a8a134c40e909d001a48e49f09026874b001c1d78ec08693001c76e8ec12afa34da1a1cfa723150cbe25c941909fe121c94e87410c1e136432493da800f1bcc00343178e021c3a116c0a31d9d0796116861d03c90c368cf8724861703c418b42f7814634d216fc05f09de13ac1fe802a839717ec0a2842f05521d7ca9c81ca84bb128ca0c4007800e05da10ec13105bd0326064848700be00fc8fc84a308fa45ac8a0821d04ba13ac13a94e084bb420412e42dfa19a0d52154c5fb0f4a533a13ac7070c6d09661ed96671761070e25d94192b42299c95b81c30c3d08fe0af95fc84273ed49f28e0483eb03a436541c383ea0bda0bbc6ed1db9001e0bb8007090a478c37b918281a31b8467d40878dc2391a02cd5f109b62c9c23180d0800f05dc25d80590d86070c043935d1d9a12ec318857d09ee021c00386e71d6655c444a91af04763b62003c6e71d6612ec675800726ba33d2003c5450b9a1e5c2b888b9112647ac8ef8c67000e084a043c631010e1474a928628810f12ec2be94db0bfe3b3425d857d09ee144c043423b8a8a17343cb8570810f132c2238ed90a8a173404341c380b21b0c6408e9103863b320bbcd3702ee1b0c11d8059190108ee951881d213a12143708edf176653a43ab83a501e2373cac4917c842717342a28513099622747cb85af2c1e33ea07bc5fb028a10bc3d28c0f039620241b980f683af2274449909d0a26132c2a285cd2aee3e5c2d785b10d321a5c67d87b107e61ecc462890d18ce234c02a90a305521b020bbc0590d86320469b81771d9907360748c808367062415e89ce82ef55bc951405980b20226a37918280b3122c02c91e314d61b0c0448ab124ce050475994db0886495476c8ecd0f2e144c5184089891601648f184f70d8605740bb8dcf1cfa057cafe8eb3011246f4004805525de3c8a0bbc05902ba1b846e78ed91d9a016424591e309fe29ac31686270d8639f40af93f1105e231c76f869f171e2e4c770821307ea49443cd87b92796399a0aec48b097600fc21340d384fa0a143ef8eb281a347cc2594089a79204740978b472289021e5868981291101661e186e100b201e6a378ede80b334dc043805900f203b4361918326d23b346e7805501a601748fe40878d8601648c19369011201e4076827f296e2074449909d01a2021c766407989161b0c02c918326d202240688079007e022c02d805d008e034e399936901a21cd4044848b04fe3b34a5b84cb103a427444985131b9e11d4859864105be0b74347868d155218b48af955481a30fa45e98b73180e0a9c919408996e22f3c602871b246501e6361918326d209fca5b881d213a224c766808700b601e2043c4cb242a373c2898055214611d415386410da21f047704079891600fc04340598d8605748c1848b00f227f401f80590972434c23286270c5a48f42b4832f06d60dcc9bc823b0a310166361815d2306122c03c8f67007e17fc02c8089247a016c0e689e113c6169c92389c480b31b0c0ae9183091601e47b381b300b203440bb80d3039b0b942ff80f506d60dcc5714177891627f4a52868d29c21a44254864d0e6e0dcc475876881a70574361807901a50356369840721e1034e316848b2306016406884e10bfe3d9c07a836b06e61a3c556845f0a0e3b8427688070d9212ca068c0d31df101e68c1807904b2089c399803f09160344869827f2296185ca5b833d0692207406a909d0ad207344258fb51e8a05dc70240d180f23d9c01f85ff26ce075c06883490685075e186830b17821764a9e40d19ece01e42ff936704b2075ca5284a701ea0344069823f2c12300c08a423f857a052c11f89b483af1ccc01f807926ce096411386170c4e18b4341945101ea153406880d3039a09b46e7884b0d8e3efc0eb8fb482bb00fc24586c30e7e) (ReplayFast.packedGroup 6 0x1de00386c3075e01dc75180a30136354c68b8d790bba057ca0e961d188501de00386c300ee026c69740778d860ebc0038e1709a635ec0cc80371d5a02242fd8e9d1f2601dc9218f0f0272034c93c8cca81a73a741d78e171af601dc787813903323e4c410888b104a236c40e85fb01a623e47f8946f09123fcc34a80d915ee3e6206cc4530ade58d49f940d3912647ac7f24089800e0222066c1990161030e7fb946f1ff102c62a285cf0439026e0cc968081133a74044828f1a5d022622982e3298a34ba03cd5f117ed001e3798006803b00748bb4077a27e2074a5e4007800e0ff200ed2490d89003662d815918b1001e37981e91dc201e400e800d000e1b0c03b81b70d8601e400e83af088a022415e809b050e1aa46258a2b1a95026e22280d301362fbc625803300925604a01882b0d4a4f9a044c6c3000e003403c801d00ee0ebc044827d050a3acc36283812c0e1e9409f917701860f741fb818e81131b0c03c801d1cfa057c64086651a6d01de1d780b1011203340c482bd01b2051c759840f139601dc0e6899c819b12f49ea813d0032029ca1a87af26e203341a2825b028e353422d40d9a80232a2044c3af088a1ccc0448189057a271c15287a513aa1a9c04d80d317de500c0248c4a81a7352c3328c96813732a43328d5881131ccc1d7808902be026c8bb80cd01b21b12066c18f2622545c1d2409b9d660a9420789eb1a9a271a044c73319523564019828101362074370909d1dbe1a7c066401d8d86003403c8ee1075e373c1d7801d0112583415e83c301a5042e269854f0242084a069d5251d66134c105810b01a5082e72d820b0bd508e612891aa8217153c085421387a64792085c12107a64932069d3e51e4502260bb8089003a0ebc069810b02be134c10990c7110e42749c380b300160b74b1f410b887a3d1200ec4d3075e0a6c01e801d03120af41f582512a16271416e82e1016620ac4169243112e3e4c248401d875e093401e813f1d660a1408582511cfa057c207845f03a608e400e93712b62063c1d2c4030a3108e612889c513960b74071908b13924c6c134801f0c31042e7598285023a0e9402f845102be103c83d810b03a6272c376823926a210e2228cd5926f63df2126c24d03120af41f5845104a227141708297138d12468f58d9a849b05dc12693712ac24c6c00f805b27990936128803d0f5e580c00f802501864c6c07a824d06d6080c22dc2690a310e96376845a85371ccc14d8491074a0faa248c733075e04fc75982a51cfa117e0af840f138e27ac9b895b0887b4c942f5429b8e6605dc14d83a58dc20e94a378dab1efe2fbc79943a5874a4c946cd8f2317de17aa14dc1770e660a6c02f946f091210f422f86c50032482a14dc1770e660ebc1d28625053613dc2ab845f26e2558424887a507021b1458a95fb0032007c924859d0109124615289ed1a9a27d434289d888bf45dc15289b7138e2b440af8d5888b73df46d4966120790fae37683eb1ef911460c482bd147226d221ec733054a26dc3708ad11b550e967a28d6d2cc23ed214dc62527e6116c4438d5908a2366a03ccee100f207a206ec3450a3e590a068c4cb182d01e600680790d86037425e8143236a12f47888cbb264a33ac34580d081bb1b0c006829b00f234dc26985fb050e00dc04d881d2486427406e8a9d24f204e473340dd806e0a1c04d881d1126427426985fb167a2ce437091eb19f633ac06e92a7054e0b1c9b780b3192e055409c816b1fa90a6e03c83af001a001c14d8cfd1c923c94832429b875e0a6c05883a5272234721d2d39118963c946d4429b8bf60ebc14380370136208440c888b05361254abe94c514365a4467c429b98ce433c7224079853600343618359075e1b8403c8dcf006e0a1c04d881d112647ac7664359a4ce34da187d2670e665acc376924f1b510a6e00692671a6e55f476e425989f64c9c8f541d78a8a173c262869f22fa192c26c82a70d9e46cc3d880470ba10036379800c82d3458c8dc91bd2275021e26c9648801b001c760808702d20ebc3618cf5001a096472181d7054e0aac8e7905884b333d47ae8fbe810f0ebc6e78169010e1b0c006825900820a6405284a923960a9c0eb8c8084b30ebc222825900920a6c2488f448537134c04985452b0208fc0af882b1d6621a414d91bd03121aa44e342819e8a42ec2f540b18162097c07d83a484b332ec6548281047e057c759829b237a06244e34087810e07a61d78dce810f021c3618169001a3204019854503ae13ec2e682a7290e047421e41d7809200cc26990b309d2455441540878d860ebc0b4800d03ae319c7248e0504560a04043845f06b2192c26c83af1c0a189463380330a8a1a7c36784ef1d66050421784fb0b9a07a4a56830f0f160962277c3af09da381222fc6ed1c890d661d78e0518ce38dc93190c683af05a4006845f09de3acc36181d7237a0d6465d8f0326422a721acc6c30dc20d64024849086b3134c2a28cfb192e1a7c32584d909f617340b186cf06b24fca0ebd1bd03ae3ed494c8f0283af198404990c7110e3d740eb8cea89df1b0c0b4845f09a61b8427784ed19763f14024869f22fa0a9c99090b289df1e5c27684751f69117e05896b30dda3bec67c4169800e3b040b48ed885cf1bb4370905728de41620b4c45f075e003400386c302d2)) (q (ReplayFast.packedGroup 6 0x405404984cf00aa1b8409290270d2613743df8b2f0d9e0884165909b01f906762fc80d91d9a28fc759936d1cce373c3cb80950a96133c09f86a5076d05d62468a1681b304d4471855d02e203648c7416589f63b0204ec09d1d45057625c8b1116dd04fe22284fb094104963cb84470a960d7c433889511721ab204ec09d1a6d043627d861b076d03f6122867b0cfe44dc290409d9dc202748c140d981b650ba04ec0fd00b2043404e842f22b61e94173409d9d66016414388cd01b2209410c809c81b303f402c810d1d66049414388cd0f7e17e432b84dd10ba0fcc02f86bb01b10496a37828700b2233409f812511f23cc209fd46f00b21efc2fc865709ba4dec60a905710f20dbc9ef830f02ea00f4b15820108ee1a7c367410d821a10bc8ad87a51db104369b6815d1b9e043409f415d9d66233410c410d850e23343df85f90cae13740868c05207221e41b793df02ea1a7c1109221032104fe7598287119a17e40ae813f04320a1c26e810d073240e209fc287119a405409f8f1a82bb3e4c40e88f9036a40f209fc125021903f602c87bf0bf203f4a37813f085e14848ad94690f4618fca26828708020d2206cd46f0d3e036411082a70596426ca26822703ba51a209fceb30506158c02c88cd048e027441190cb0f2e03f4a37805f0f7e17e426e80d9059604fc2a5857709ee13ec1a4803f090e506435d92a10402273420d836928d104fe3768f3081fb04fc07e8ecc827f4db46e740fd850e233407e810d8f7e17e42678077013a055440e83e311cd042643c8529035e164c8ad40d98d3e2bfc8d8409b89922bf2044c3fb0e2101de522809c80b301dc04480430976001c04d80d91d46030c02c8007027d016628e848523c613fc02c40d9813601dc04480a9000e1b0c06c8109021a1bd4208410d814613147f3810d1992526c45488af235e211ca6e92071d3a46f4786410d82ba03da084c2630dea588204dc077011202a400386c30136371c75180430212057c08693d5031203cc4ce80e918f104360e180c282131754262804309ca2ac49ea88a7023a2c0c72d409b8152001c3618109014604347aa8e1901360594666410d800e02a4084808900ee1b0c0ce810d09621bac0d3c4851c39043605485ff0d86001c03b8089021206740d384f902be2ac453389cf03124dc4a128679021a3a745028fc30729069e27c85ff14361bac2428f58833b028c70a826317be2f840298e9d237a0c0a084c0a900ee001c3618be517c63d4c7f68e170ba6014c75985ff237a06ca044c0071d3e1b0c00380a91d4639d42ea8109075e371c0af8089283a31e2059c0332719014e26985d30a8a537402988b90d2a4aca029c15f0a8a537409788b91186427444e92b3108e4e1c02880b30b661a640d3805328e20fc420640a980ee001c7568ea3015206740e6915c83c31b7c70f41cd818612ec3458ea4833b1b0c00380771d4602a4084813f090a478c27b82c50f2e067209fc4111d4504260618ea281531b0c0038ead00ee04fc74f8ea3039a078475183af098a167c01988a9114e22ac444909d1032431ca6c845909ee185c08480410532458c11393391c32050c05441099f3604242fd917483c333342ea8143097a131427288a91112431c33341cd9d3e0ebca69844518be024c27d9583058a22a435394a0827f1b0c00380771d4600eca7692671d4a3a74933879705c60b1207bc0a30dd63fa203bc0070d860364262807701ee354c2ee81971886028c6bc81cd027e35da0e6c3af02ca345a0cbc0a32c3a35e207bc0770d86036400380f70186065c73a81cd03af1b7c3758eab22ae3aa20e6cc79175e371a0cbc5d5098a065c861835b114e427463c95811b8d065e7a784e5226222a4358850881ef036400380c881a751bc77940c981860226069841080ef001c697808900ee001c75680f7011203643618077000e3a94262838f0b9e03240558c79005e07fc89788a9051a490c744912103c103262e784c518f200bc0ff912f114e371c146909d164a012474491b3214e397a044c6c301b201dc0038ead1a5e270c0648197085e1e9404482a90ebe030c27b814522d22b4caa283df04fa53320cbc42f0f4a15040a285fb27fe072a0acd31900be121c01f946f0dc6128c186847c819303240ac418f8d6657da0acce9f0ab63a9206cc0071d45022625184ad088101de0038ead0d8601dc0448ea301b2063c0e681591aa6310c2ee80a31af2131409fc4e5114e4274ac0813f1a2d05660cc819702b2410424289ec832f066405184c51992065c13141cd898a35dc6638f4f0332065e01785dd225d063e74e89c30146063c0e681971af1073625c9419065e187cad0419781463d447e38196831f028c7ec8147a8ca1baca378fe0827f1bac2a491571b01036606c80891d4604fc69785fb0332051c0c79041090a0a942ea8abe831f06640acc4c50baa1bac32e8cd0828f06640518343199104fe6bb8cc703320d0a06ccea31d3e032606180c901a751bc8ae40cd8eaa1202061c0a31d41026e7f386df0dd6030a044c089013603346be8d77014635e406991570a91034e0518d79098a345ca4d88a7213a22740eb8548819b022406981991d3a03341a18ccc81a7026c04486611d3a028c0668fe70dbe030a04dc0891a5e3a7406686eb1fed02266bd81991d3a3fb42a285cd0439) (q (ReplayFast.packedGroup 6 0x44bc91d88a71156039c075909d103248e4057917907de08a45ed9484845308a41578857175220ca087d467021e00bc051804913861bac170834506860e341974345862e0d0e784918a862f028c14686ef1f790b8617382e11d2d0b9e18b82e6865f0a3c1468fa31f724b941848f0086271bbc828410fa5d2043c05189c30dd634d41738d3c861f1bbc6d242e789b2121432482e6821f028c02484c9021e4ba44e186eb06260c5cac986ef114e369484e830e862f137424295e30c96192428d851701e21b3c88587c520fe4a04346431380921324ac988a70dde42746de830fa3660c2e0578303854e055423840ff80f2043c9748dd71386344437580ff28ce028c2f0802f0606380c0ed8582860700bc144912f098a393c5bb86ef22e2394a144c28d05110b9e2429171061503fe01794670bc203fc2a581270dde4ca43c58a8f1bb103fe2f0802f014603fca2c828d104644bc865849706aa1bbc6e48dd51b9a137424288850c92007c8b8959b1bc90876147821c8553519c701410fa5d2043c1548e85175e34fa154c10f25d20aa41318baf0146519c9a08d6a85c7519c6b542a9a5d2043c26482a90dd6519ca59802f0b063a5a154c9c305522d343758d5f22e21bbc6b142a9809213244e186eb28ce1bbc8eb80311d2e2d3c8b88d74821f375c4e192e90552152c05182e31a36098c2b9802f024e043c9948e3b0f1e0e3472042e393864ba415482e30dde1bac1738b6716d10b9e89086ef10422064017810f058a5a3444242e38dd61bbc18142a99bae028c1718d1b04c63784a1e812d1046432c17382a928810b9e05182e685c71bac26c85630bc23754242864905c6286a186c21d092e44ba181cb491a4645c469342e7a5ca388a171d1710c090b2ea338e72858b393c1c68e5685371214535862723c612ecaf186f7066e0c1a144ce972966383203cc6df00f231f2141c545256501e6764807905120a0c051829b0316092ca5990050f2e0a2c14a921f260e0b0455189f8853701e4144829b04960af614a9305243e0ae48488312853701e40c5828980f2056c141803105120af47b742898dd60a2413194b31ed90a2603c815b05064d040518e2902ef52cc0bb42839d92519c746424b82824c1a0c5c135260d01e603c8d32826f11cc25a813682cb1baca598d94820f192c21686d080f3041c0c58079196e33540988225248622a40b2959318c50596051929719bd01e636f818b020e01e40b294591046490c86588a92936132471083b50551059677a82ca80f3062c08389c3050601e40b2943d1046211409682c504960b0ca1e8823219604b42f480a305120a6c802428989c250f492188a91046432c09685e900ca483c32586d109065104ab485bd24ba3ada125d43d248622a441190cb025a092c2f4925d293505967af81310512208c92190cb11520aa4a4d4079814601e43db9237268a0592141c0a31f6248dc7d4418b98fa1b7c0c580a3020e0a0c7d482e11c510a0e0c58107050652cc7198fb105c33c245dc428385065ab4a2c881d213a1bbc97286eb1c6240d478f838d153a40ba165d18b248622a4ac98e008317041c36f89c3031650f44118845025a0b144e1818b01460b2c377901f071a4b9480c810f1e310b2e4e1818b296650f492188a90dd61bbc81a838d2ad240ba162c5e90146429480e418b83163d047b79459248622a43778f71058a1bac7b642c58586098c32590952b063daa0c5c0a300f20b148bd9237281e4d140238fa92032062c80d42c581461eda15ecb7b1c650aa6271925c85374974a20424b8dd6401a102c1310409041e6998107053631f426383b5040b505c95641079a66270c083820518fa2ebc6e542059386041ca3380571d91041e6998c7d020e0a6c73c81d32b3a0a7421583cb04962e246e582a922424ab4731811d2582517c1c0960707ba0f5c25a82b303de0812154c81d213a2d6c37282a70aca3b2a083c29b098e028c0e9829d0ac641b415b95f5252a472434983770552041c40e912118f90aa694b8f188537519c76442838dd640ca140d6b301f6274212dc7970c4a4fccb3c888f0936571a126c7d100b105360a692ea848f12e420f422182c603f2109c0a31d61082e0518d9c8403121c02f916b26061d8412e41f789ae12da0f4c56727e507762638e1e816b153c0b180b48137131404d41cd8baa40c20e1c0a31b9906fe0518d6a836b028c74741b389921314690419d8992346a08bc145007e12e423284ff21a6189c9ff92810f3e06fc1bf824480ff045c377807e82ef1bac718417581460596375901a822f3a8c378807e821b10bc74e40c981463b5203fc10d019201fa086c6f300fd03f6093911f00060f1a06cc4c9270101fe03f8ea2813b11f4a8185c480ff3b8404e805900fe05dc08b84bb0bf2499c01d848b294a478c3a083170886141c55b871d048a0d0419f842503ed01fe04e803b29da016404e92671db2499c28285f9007603645db805f09ae14e403f80fd0912542c12294fd0f86109433e880681fb28fc75983491cce3b743cb854b021901fe02f84d70a722edc2fc803b026a238c2ae8171119a4d94a1991d902d602840e384a9139a09a403f915f0f761fbc3f991cb01fa03ec244919e81fb1d1c38f865326e503660b292670a0a3acc2fc803b26da036451f8175033a38ac5fd8bf91e36) (ReplayFast.packedGroup 6 0x1bac7c2856d1e6a17bc15741758dd63e142b690f282cb059406380a3005e05d40bb83431c5105d6025804d018e05940d880a3138605dc71481750992028c5fa8bf3005e1984154901903fe175445388ab03ae44ba154c5f7064e1bbc80f4177809a05940bb804d018e0594a5982a906060a341704303899200bc22b8ec48553519c1c684c905520a343778fb2855300bc375912f0bda14520d8c0a3202e52cc375902a82cb031c051804d009605940d88263060612e45d7830b051a0aa2185c5ef005e44bc260863d03b50c0e051802f16f638e20d8c04b009a031c0b281b105ff028c3758ed28363012c02680c702ca06c405189c305fe0c0c454924328b20aa2181c0a30dde07fc72083211c750bfe026804b018e05940d884b905fe519c05183450e060c5a17fc4c9014600bc8c5912f0dde20742ea909d1da2028c1818ed68363028c71c81b1051a519c7db41b181461324017918b225e1bbc40e85d520924274181904282cb270c173816503620bfc17384b90dd61ae46fb830b2d720a22185c0e90bde00bc8c5912f1042208c262889f108a393c3778e5710f20dbc0aa8a59023a069217fc9c305ce05940d889c305ce1bac11884c9005e5164146881d033644bc84e86ef0baa4a947c894271f1506c637581b11c9505964e182e702ca0dfc37589c305ce08c44e182e728b2490c45482ff03fe393a17fd459103a208440c84b913860b9c01793390dde089c26c831b0a6e1a2c3c185572d7e0bfa181c4c916b60c0c952416582ca519c01786eb1c9641a474b84c906150596a3386eb005e392c74b84c9051a44bc1c68526818f013406380a302ca363a1d3c6eb1b410e9625c83998aae19a2063c2f713860e62012c01f004a031c29c858087330b9c708437f897253ea1b4c6eb1b5d0b3694895af2389013602682cc83e710ac0f9404d938601341b482f706fe098c051839580ae3b521bfc0a3005e5b1445a86df209a19ac2ea912f051a0a3c7dd820920210da694b804c86af1e7c0a443058dbe03c63758dba809b0d24078804b009906c60178b7b1f09013602681b11ba108d68c2865e8363270c36f8b790dd60d5c72a404d86d2270c33781b1208208d436f837f04fa0a3c9469041008a154425c84d723ea0e540268539060a2fc400f86c4809b154425c84d70cbe164428b804d05b10e560e990830efa080c178907704e508d6946855109ae17dc8c28234836300bc0d886df06b60dfc1468b7b1e990dfe375819b1f1d06c60d8855109ae17dc8c28356846b17dc2a884b909ae197c25b85912b4e165428b81450f5217042df9537035a08d43da43699a72270c36f8b5f0dd60d5c6dd435b89ae12143248357890a12e426b865f096e1194510801905b24a021a4c0a30dbe3b521a2c28d051e3e8a1a1cb7b04c503c6b49861301e21b7c77540f1813600bc0ff85d501e107ce14981f28623118c25c859b0b2e1e6c30a430b8baa53d2102c28d051e3e92066c757019903c6897827d11562064453909d005e0e9a025c04b18f2012c07880c283af0a34b5540f181e2012c74f40f18096075c07841a7825e04a472d416781d239d2078c04b02ce371c07889c3034e081414d86eb1eb2507c789420581e212ec29781dc834f03c44e1829b03ba012426490032b26229c84e830b2165059e025915c81e3270c0b3820509b234bc0d38b6b0dde3ab43758e1d0c9603c436787bf00b108160b38d2f03c2069e0178b7b1ce9059e102834506860c440b38e1b0dde3ab42f085f90dd6069c50d4167805e01240ee86eb02ce192c72f812701b21bbc0aa93171d59059e0b38f1286230d0c26c89c31afe2d4468b84c900921784ac988a7213a42cc1538311090a578c32580f1143616dc36c4345840a078469786df02ce3c52102c20503ba233466943438b420772102cd2f00f20774a2782051d390776377805880f313240ee404b809601e407f432f8dde014a129c0a319e103fe0518c7e80f301e402580ff04a6455c1d6430da48620dcb17943a85c31bac11842538096241a11bc057187d03fe97480fe831f1acc994410faafe0a0a07fc9c30dbe03fc11b8c8905ce094c17386eb0dde3434087838d1a0d043e37584c90b9e4b9464e8163164a03f445c818e81ff043c11b86eb0dde322417380ff071a3432129c6eb18d908de62982e7015d043e66e86eb05ce336a07fc28f0dd602c468340af8dd63142006c2370019013600f848280971b7c03c80af021e0b8412980ff005e3a142f4943d025a208441186ef10322114375832f185e30b407492092456495c18681a506ae013402583e7155d0cbe07f8e85090a2f74287943d0dd6208c4228821113e2064017812d0dde209c2f480e92412495c186914f0a7e06941ab83e709fa5112186c28f06190b86064810f815e48dc0874231a8ce3a5a087c079021e08c2157c0e9034a210442188371032598c0814231a5d20bda087c0af01fe098ca1e82c30ae6208440c802f025a043a114c8211032043e411884501d248ac5b681a481ff03fc1298229252e028c08780a3005e024426285cf0a8a0874808829d11e63cac0939121141e207435986a7123508a694b80a31f76516492188a903fe043eb62904c81ff270c075c3b1015902be03c92e901fe043c5d28d3f015e48bc9d840af815e08c474c40af805e012426485e12b26))))) (q (q (q (ReplayFast.packedGroup 6 0x13ac8b4869b2a2a200c18a83f9246903de02580c509ee5364448881b002a0ebc063803302ce49b40f040c5821a17d42a8804b018e036425e8453138616543d080c509ba0dbc294918523ce145c1578262818b04342a880d9097a17d42ca87a1002a012c1d780c7138606c426b80c5230a164206cc0150fa2016400a804b075e031c3e8810d08a6270c2a885f505c61ae426e887906de1efc8c2815501be036427b819b01ee1254084818d00d22894a6280ad071e1e9413e86d71446282435a83ff143a0d2c0c381ef0851066e1b7887901be154426e87bf2232459c29b418d875e04240cc94c481b30434171801500960ebc06380a308a6036424a8167270904261818d1681b30dbc43c80df0f7e17d406c95ff0f4a061c1fc880481b315442fa84dd230a1efc1b78879138603643d082e91af238541318199033503662cc87ff100a1d8cad840c589ae154428b9365018a16fc0c685c0818f1f4400a804b021a031c02c8143097a17ec1d78453138615449fb841f226a13dc02687a129b201e40d8888709ae427486f85c102aa4a940f040c78fa2005402c804b002a0ebc08689c3018e13dc06c836f0aa217ec26e918510f24f7c084858d0d11042627588cd0f7e13748ad87ff086a1cdc8f3819081b353641d78d8311ee047418881e0818f0054086875f1d3a012c2fd83af0066270c08487a10f360b8c26e887906de1efc466865702aa031c0518d791c2a176c02480d885d3137428b864b24950b8e00a915c8363028c0d841098aa217ec2cc8595095204248ae410d821a00540258033075e0b8c7aa8b7b1c310b8e1d780332b56371a086c2e3021a0054025803308a60ba4a3d410d802a012c01983052af60ebc24b84c90e461784a5686ef0f161e5c756810d22b50c161d7803300f251ea174c4c9098a0ba2171c0151d490b8609885f2815b114c07d8495084d005600a815b01590abe24789a8815b005402589c3055e02b417080a300ce015c6cf8da305c611ba170c9c30096005415780ad00ce384403380651a761314ab485dd114e227417082c3010e192c907850f0b6a1b42170c05700ce34fa056d29704c60b8403380ad06090b861d882e0855f012c157801500ce015c69f838d07510c2e0338d2a855f0054025830b281e0aba185c26300ce0abc083839e855f019c15793890dbe358200ac04b002a0c84193834306ea0c2c6e9846f0a162c1a185c3751ba60c2c6e24375852a26ec6e143438096475400a8321052a1b7c4dd8e850dd626ec13194b31d050c9e00a8321064e1b7c2a884bd01460d0c26e84d71c7d0d0e29b8dd6864f005419086df24ea00542a884bd0096179c0198b7b1d090bae8638e98809b12f40a1913527ee17dc2a884dd230a161402682ea8643012c03382f79c221b7c17b94b31a7d0c0e264941d18220c0c95240c78a2e1c7c8f38460802b00540ad80c68617189423741c388164b32063c0c706162c1ca5981c2818f012c3b580c6855351547dc40c7861600540258dd10552031a188c4c90066222c44488ab15ca49e2185c66f00960c441858dd68623012c3b5866e855300cc8638295258d0056025806700960aa400a8311064248dc05180331b3e570c171c62505c50c8605192371b390c4619080a3074e0c44190940f0586483c0c080330be61bac2b64321820e028c18bc38d061d041e27082c300ca041c9074311814613841618d9d00ca483c0838368802b0aa402583170622005401986eb1b6a570ca3396b2802b028ca598d1b16aa2d4c6cf801505c50c5e154804b062e114c1c686ef0dd6145218bc31101460aa40258033296656ac68d43118552082c37594b31b5d0c2e263957a860714d4a86882a85c3019c157c0a30dbe368a154c04b00ce184a11bd28d09b212e434f81d30a6e15542a9925125864b22026c4bd0a521a6c26c814327ee17dc89a83150b0a145c1b7404b8096013474f404b809a012c11b869f1fae077211bc0c303ba270c1ad9616846312e444295e3090a005c3ab846522721bda114c1452b4d06c636f8fea809701340258ea4809b06c40268c7c8413437c23e4205899a31fa0d8c04d036203fa0ebc20924fd009626b84bb235a0f3402184b70d42074c012858125a21c1c28b936506ea18a4505847a836301340d889c305ce0eb20d8c04d120d05de09c81770c5a17ec1884177890a12e49968a21161e119c280801926ad05d661c823718a5031ea338e92809b01340ad80c682cb028c71440c7809a012c97480c681d7055c9c793c0818f3b0c6e592751cf2031c020829f2a461324ad988a71422398a063d2751cf22dec0188e8c809b031c203804d246e0592063c04d02ca031c02589c301d605d416180a302ee075c0d884c5074a410a0d8c3a5005e15ac0d8912e83af098c051802f0bde075c24b84c51e4e047c15792ad02aa208484788192d19075e13180a315f222a49218ca7255905de131802f02ee06042ae908f003e011c08a922b023a4ea20bbc4ab04c6028c01789bf0bde08a49564175809a0594161920f02aa455c4e1804b018e03ac0ba817703ae125c26286eb005e3e2c2f783a51e6e047c15741d7a2ae1bac0eb41ffa8ce39720ebc231005e51641469243225e22a42ea8af91f1505de37581768363519c972820482ef455c772417589560b0c907818102aa455c0178175092e) (ReplayFast.packedGroup 6 0x4adc1a0833f04024ccc841870529c1001606281dd001a017c24380050dbe002c0098fc88017001406286df20d63e1c0848e4d02be1774611800d029e36c45d2809b00be121c0369459051a2074411909d108a1bac0658051270e535412b800b22de039408881a90c2e0b6c4254013a7160a440ac40058212031436f8e85174a0014006848700be4e2c03593b302ce004a035c00d029e01b46db81cf1ac22d7419781751b19001603580f11d0a0014009828d2d59004e096952d103a208c37590cb20e6043c72a40058bd204b4006805f090e198412b916f01ca001414682891f964b2c2a28001031d0016006848700be095c8b780e50222185c04d821b0bd204b404880cd00da54b48868825103a208c413878b0d4e213484e9099108a432c0d281ab02aa10241f381210a8a057c99588a51c4e033c27b8013000a0a4c39e884b03ce556c4ad41219ca23adc5ec82931e720bcc2af8381056a0accb0492ab07b103c6006814f024203c20bac29d02b1059e13e8159849200fc0e991c50a9a577a0a7c48714d6187c8f1412182b20032088c05f090e4bda015c3e7172a052c07a802b069a0dcc3488617221a1e543cb841510fe21ec478886f0e92105c538826d15010436243805f22de033421984d708fa145c28d80f50ec61a44316928123e60e2c3dd8789100e1e742dc91b68213508c00640c5801a00fc24384d700be4f7423e40af8bc217bc6ad404b964e164200bc28515910056020829903a60054015400d801a1bcc0254015aa462e52006c6f3002a0034062810907da02ba00ac017001a042400a86df196202bca9286df021a2b741754109802a320c3798111001a0314090810d002a4b9408494672ace2e64454918d19190486379801682231b7c00a8c88821b005408682d50d7d043600a80a318fe1b7c00a80c5191248dc62b40ff827a155c44c93d481ef007c8a092a1010e125206cc4bd0a6d00563798014802f005400b80fe815b178427d8445007218943904017801a031400a804b138602bca7982a102822af421591bd002e029c25184a90dbe322491b80ad010e0bec8bf82c1149606440e0409594ae2422006c01501fe003405784bd018a036409e82d30129037e56e90c6812b270c0258015018a025400680d9015e4dac25e813d17164efc0168c7501be16a436f86252bca342206fc557097a04f45c593bf003250d414a801708a6135c8d691f50a721a4c13880f70bea50348ba83150f42145c0868483092a19fc06f40f78b520a2c36f954d0f22343a06fc5f5281a0c5417985170fde16fa057c0a3018a005402581110242031400a80af009503660518095018a005406f80d901ee053c66b86eb2966336a0a7c15b0146053c1318c9518ca0f44676414f89b20ae434f829502ce09da07bc0d9001a188c06fc0a3012a031400a804b01be048407b80af04c632546248c6517de33b2090c04b002a0314033831e81bf028c06280150096270c06f80af0dd609ec67740afa966019c057411180ce312206fc0c5002a02ac04a817500ce012a006c0151906003404a80c5002a012c06c811102b631ec06f80a3024231945998b35065e33b2090c0df18ae52cc37586ef1a0e2d145a1805281bf32b4a3380df0706328a088c04b002a031406c838d0f5631eca3380a30f2e0444a5986ef19e5044622996b301f628f2084c6eb01bd036600a8906801b031400a804b001a019c626400d801a02540628015009603640848ca5188a20d46304109821204bc47e8c3a821330fc01b82e081b3114c06c84bf0221036606c80ab02ea525c084875929be060402b8d088213015c12940d9987e329413181310eb206040c3400d802a0254062804b021200340ad80d881bf32bca59826281b3048406c84a52bda037c3cb8575219622b454f8b2281bf32946488b990c6903666558c9919fe037ca2b400d8242053c06c8189136a00346568c9b02ae31aa06cc0ab00ce313462781751bf2131406c4187987e0ecc6564109802a025406280f702b60a540c3810909ba487c0b3d091063504260b386ef0211061e1c681868243063466c8cab024232620c6c1a706f632920c3c15b030e1b7c68141878dbe31bc64f8b991961059e68186e51a0904266598c711732328207bc0c5002a012c03380f6812b025406292750211043626b82088213012c0628015010230ea07bc6df0211025600a8c7b012a031400a810d01ee04d4983890681ef320c07b815b18ae31cc2738c84821b005406286df0dde32241c68c8a81ef04a46394095818a0054025810d01ee02540b3818700ce313c0d985cf0319066e2a285cf0f2e111427d823b28621a94944418d8dbe314c06cc4e51152222486380d8830f0054062816d2536061c18f4167ad8a019c61c85df2b5503de0408c44812b012c00a80c5021a03dc04a816681b3519caee409580960054062810d01ee114c25f84450156061c61e8c4f012a0364a558393039d061e02580810189059e0338c3d1872313c06c84e6821b020462640f7ad8a03da084cc53071a1bbc62a40f780ce30f461c8095018f132406340df99fe2c0c63440d99466049c0948c44818f13ec2f0854b088a1e5c09494310d4a5592062cc79002b00546698015049a043400a804b075e031c06c84bd08a6270c2a885f5018a03dc26e887906de1efc294918501be)) (q (ReplayFast.packedGroup 6 0x14e400080fb2d660a5405080a5026a129c04280830bf206f43d583a315722aec1d08aca8107090426b805f0a720b544e180ed0106426c108809c81db135c02f853905aa270c99e81c90b82108428d9146810b129c6c482d51386021407681bb037206b417889cd0b822e5410f413181c2000407d96b3091a2872090c00d053e0924000838f03d6123402f92af02d20e3c0a680b1801a2164251829f263a092401d82d513860004a7981eb091a017c29c92af1b1206ec0dc81ad0162532c17884051399038603480e1021f003401d8aa10213000420340e18002323a06fc0010dd6181a06cc8ab113e13ec29e40c5a2662032034c0470146003400a8e1100d253fc69a4069801a028c0b980011bde1414b0c8a171116122445580692936367203dc249085608f420e807a80d3130c0ce40158aa2005426e80d900d2028c06286f31af10316034961f001901a60068c21002a519c006801500d2000402380c528de0e7c37596ad01be58f2062c047037e098c0068173218e222c45580a32b66346a00ac069018a038437981090dbe03f41d7800d014600547f541098dbe03f43798101875e3d6c7cf80792ae503f60008ec8802b0a6401d952309ae017ca9284bd0aa2074c0fb8207002a47d4241877d0cb209cc19f923081e3000474f40e18a9203160068c210c2501a6034800d021251bc03f9267071a0482034c00d00fe042402f84d70a720b544e185f700d2122412b94fd0c9e023c210817b2342101417c40b183a2554c89d94d080d3003493380691a7902be0068249007a00047778291059a1c4c306932280fb092401e8eef052244ec8e24069801a499c1a84047800234ca002c41d2d76023a000c00d008e0014000807f0e4d016e26c916b0ca2017c24392a128de00fc25d8a6b23c60c1c16f833721ba54d40704051886614da023c6f301460004750401183a60a6413c400b82ae5a22000c0010022025c006819502e6001401f946705264b94b5e8069243e00841bb86eb0016121ca3792a100d6033474b850f257200d42b68099248622a40238df72ad202c2023c00d28de025c2b694671d2e00d404c881d2132427426c84c9008e1bbc0288bd911963cec1c68f3680a3396c7c88b03015d011e79a8f8502ae0402005c6eb000200340b9800b00b6028c0288e3c80171bac00280012d7a0764972946700221324051804704c6014474b8f2900160a340ab80fc80a3098c05180052d7a0084972946700220034245825722de5afc2f780e50812329c0628a750355002e006803f1d2e411414684b900160caa023c005000210ac9fe40018dd6011c0068005000251bc008817328ce01f4712805102621e5c41190cb083202c637782c480fb0044375800d000a0004a3794671d2e00d4023807d0162198c7b240b180fa011c00886eb001a0014000946f28ce025cb2086ef0992086c0588f91015f0e347c5407d808e00440068005000251bca3380970dde13648b58651225a129c15c869f015e121c02f80cd2542065401f92b926324adc210844f02b2054418d807d0f823af2057c00509b2003425c860f0a6d011e375800500020034a37946700d63b92000c0a3000200440068173000a519c37580471c46380c71e8131044a0d1c41182630ae6432c92e821a808f1bac00880a3000a519c1a28001012e0034057900f008e0d1c40e882304c61bbc865812d1d7a043c1c68eb6815f00442648005001a086c0588263068e412c1c6831280170034245832d1d2d0006051800d02e63734375801100b6098c051800528ce003400090451f6e402c245825728b217bc377812b103a208c824909d108a0e34821815f00164e1a000c01101460014a3383450d3e3f5c2f784c9014644bc00080350551016e0068005068e0bfa008c00500b6004472c819505ce028c006825705260ae42b2830e80b700340088e59015e05cc00292e500b61bac6af8d2317323542057c01108564ff4002405b8022396402d836880d30a4c1be921e80230044a338004802301a402d800d032a05cc00292e9015e0b9c131820b0022028c5a98b551a360cbc18b8d9e815f03c4002805b00d200340a7848706d21e5c0578bcd02a62a2454387ab071a17fa0a7c0a3074d00466b380111b0d01a60068195029e4adc5bf8005068e121c8cd805f019a4c64034909b007e3624076840b09b245ac328912d094e054402d815908423074a8792a11a7234c403ec79700f9054694383870ac101f60a88883172a162c5428a7d00fa09b41ce8a7282b342343d5838d0221053e9748005014600341a383a682431bac1c2405b800a519c002800d00b651bc0354117897213742a882290bee1c6202dc00d032a001408b848b04ae27f425c94a50c5a00fc2328627068e42b4857808d00b615a49bc833106e60dac34786cd2551045e25c800d01464f5c1d34109814600349338d3481e31bac6c5400582c200340028b7f06910016002800d0dbe12e437580a301e21b8c76a40f180d6413a04dc62d09164a0404d808e819312e401f848b04ae42b48578465011a27f402e94c90602045c31c8ada818b00d4747409b856a0e22035c4b923f1014671292bd1d2d011e6c394591f45001636f80050191002e0d2804703c5001600580048027044431690810a0e0974569400b801a121c02f80cd007e01fc85681952572) (q (ReplayFast.packedGroup 6 0x40920dfc0011d8106f60008bfa837700045c841b980023b6a0dac0011dbd06ce0008ee0836300045c941ad80022e320d4c00120bd069e0008cfa833b000482c419b8002419a0cbc0011fdd06560008f30832300047c0418f80023de20c6c0011e35061e0008e6683070004799417b80023c0a0bac0011e5d05a60008f2c82cf000464b416580023c8a0b0c00119f10566000905c82a300047be414f800240fa0a6c0012075051e0008ecc82630004675410f80023ed2084c001207904060008d9a81fb000481c40fb8002301a078c00119e903b60008cfc81c3000466540df80022cea06cc0011f55034e0008fc0819f00047cc40cb800232ea063c0011f7d03160008e90818700047e240bf800236a2058c0011b9d02be0008358813713fc04d40ad8002499c64040a38002320204ec0011db1014e0008ea2808f000473e4039800234da005c0e50015005601d94f2801b135c23f81c508f900063798015008e003458e80390002014c38680a300ce3852000c015008e003458e803900021bacb004053802a011c01c8067101e014a034c08100fd011e3798047000200340b98e9e808f01a401cc6f3001a00e4023809d0e1a104204ec01500ce011c36f946701f9011e01c800d008e01fc04e86eb015a51bc36f8100815b16ac00a409d801a011c01c8001028d011e00a8067008d020e39486c522ee0acc31d937115c1011e01c8015010602740568047006a1324897800d28de000436f81cc808f028c36f8046815b0054041809d09920004b5680350dd6115c817408f8f82451a041c08f013a005426485ef2b7a020a047c0391386037c006946f00021494006805f09ae122423f864f0a72023c210872a813b0054146808380023a3201cc0c3002a019c0844015802a00e40ee40698002372a029c001001a151c58e8dfc808f00040068fa928de3ec201cc0530072031c0238053007201a4006825702e61bbc04e8dd880d3005401c8053008e020c006803b154202b4058826304ae01b403486df017e1774006825702e601b405790e91c4d02be8d380ae817f43a4067406980d2014a058c00d00762a840b9926729e6028c7118e0309da38e2057d0e9017d02b6006803b154205cc0008164813b0a8423c4083801a05cc12b86df21d23942023c0530072031c0068053007200ec550801502e6076c08786df0106027413180470146003401d8aa11d1d0276049800d00762a8493394f301460274056800d00762a8412b80ec813b3edc0cd8e8a81071b7c006803b1542095c05190e92099014e00a82f703b9011e312835c800b10ac12b8004807300540238e1103ba003458e80af0dd600e404e800d1baa020c7418eb900a6177442c84bd02be4fba04ec08310b212f4058408390b212f404e906880731bac057800d163a000407d96b3007203140068e831baa3ae40af8082818b003458e80af0dd600e403480b19d063b945ce8dd517420cba01cc6eb1d2e00e40068b1d1c9e02c4ad59068816302bc3758f8b001a2c74727800129e20624a908280815f003401d94f30e621bac057800d007653cc75c8e9709da1bbc00692670196031483840af85ea074c05740ad8a8a02b2041c9d100a714340c440478de60054084804703ba020c006805f000205cc05880d30ad617fc029931d053e4abc08e89f301ca139445488af235e211c06c80e10d661062070c00d255e09240b980011ed638bc5cc81691e3903667169029272a3da2029c5ff001a15ac0b9800101f628d4a9486091102182c0af89cf0312143437586ef17fe3004029900681a7000437586df0dde40cc81a80c5886e0a54ad640b1800213142648e2e810701a40784079853e07aa034cc210019005637980d300d200540588083075e17bc75280e10186371c26b800d15a6143c01d80790472039406c956680f300341d7946f00f2031474440e180d2065c00640d380d202c4379800d00fe034c13140b180d2112a041c6f301e101a600a806901c2020c05880c7801a1c3406383b90425031e098800c8163031c058809d801a000404e848d00be4abc0c1814d077200340b98eb91b922b7422a414d801a0e3c03e40c7818e0034386822c82630e3c10a412190b2128c14f931d049200eca7982f502424abc04281bb230d04861248021242e080c31783c4818f003498e811d000202c404e848d00be4abc0728121001a39fc063850d1d69031e00681731ba256cc4578847120639a204ec29f049200ec6aa808d247a15a2041c00d00d200ec0418aa101c200540638263013a15cc0da91a7218e222c4559567111a432c0068173293e04c42868dc88263003412b817305aa377c15086ef08f2379204ec00d00762a840b98131218e222c455809c8263028c7db40c7801a01a401d80831542038416a8015032653cc09880c7007205347b0947a829b031c14587972a9a126424d849f0159031e00693f5001a00eca798e8b0f2e095c0b980010a0a13ec14a94210f5625f46e280c71cb904c600680690076020c5508257002a028c36f80eda1d2411a041c0e1002a020c076800101f65acc28284fb145103b674990c7111622ac73f800d02e60276ad98dd08107000407d80e12d660034034803b002a53cc04185050bc213ec58285f91615020e0068069007653cc070801502623ad4006803b00be3624a79831d09ae) (ReplayFast.packedGroup 6 0x13dc06d846a8107009408a869528b2207484e8187222e44ac07e4079804a019c0df80e7019100d601a82d5138602ac01f806b090e017c12b835b019a022c04180e5045201e441181b9108a17649ca40e7814600fc550806a8193009408a80c50192047c0958213030e051c131909f28b1032636d80c50146009408a80eb01ce0b544e186b90191039e084828d00ee1e9c07340eb800a009401a8079103a224c84e8677028d039e08481fd0329033e0ab816880f3084c1148a5a805b420cad4802c80df128c8fc402d8e0a11a2012c06f022a0094016819f037d00b60378115004a00e403680ab013a09e4016402580de0454074803909761f3403680050d7203cc067856301ce0a7c5c5811d272601e433c82130f2e48bc07581b1004a06e2075c49323c6551c52e40e78bca158c002806d01e603a434a80790cf2084c097879701ce09dc24291e314d61a1c27b844326be22ec55b839d14a1039e062820d028d01e626a80e90bca01e40c340cf81ce033a03cc12301d501be037803900f2028a090d1bd042501be03780a30072033c08a84fb2b1a0474090850d0382084a090c2ef030d04560028046819f02ac016809c81430d7c415941080f30ee410a406f837e4ba401c400580f20484092806f0156064c04b80cf000a02842e6854509f6111404986950c224edc2688831110e1e5c969821301c20aac9b7964680df01e403780410156064c04b80cf0242001417a931d29e6090408e8115042502860cb9337039d01be0928079024202ac0c98097019e13ec222800501261a540508213026e15149db806f110e4b4c065413781a601bc8de8240824b0484055819300f2025c067800500fe00541098125263a0bd408e8241022b135404986950f2e04fa050c4fb088a1a543cb80a101a6173426840a18c4a4fcc14588d8800f1bc4003400582420284055819300f2025c067933700090286055819300f2025c0678121088a13540498695000a4b4c44388670a9602840c3959b003253cc02940a18156064c03c8097019e084c3cb812109aa024c2228695000a4b4c44388670a8604dc0b88135022a006402982f50142031413e954c826f02ac0c98079012e033c09084d50126111434a800525a6221c433854b030d04863708120800b0014051412180a601e4042d2e9037d01e603c803900ce0a0203cc193015604dc0df40058156064c0028125157a00ec03f885905ea01e409095a3053e4c7412484a3091a017c29c8084824b04940c980ab000a00ec03f94f30426025c06793f5045a13ec0e0c1f3018904960558193000a025c067803b09aa024c03f94f3042608bc34a81c115424fd40e4818d00aa04a409241c18db60702117c1930156001410bd2e900fd03561f480d481a3111c06841f38516096a0ebc3e9224502d626980b4837b43842d2405b976e016a054c69d03ad001e16a8006811b1c5c13d407d86660cea03dc4cb042d01a6222886a80bb01141cd403d80ce014a002c00505aa01fa002c039026e01744e1807d00d201fc0de8251007a074c10a952b000a567403d92ec80fb00e409b805d00d2270c03f81bd00fa017c054407d80fe09240de848d00fa0232054d2af00fb00f4054807c83d306648c541df8aa208d209bc137050105de03f80a28153099414e80a8826f0174073d22f04ed02a612482b3056a532c21894e280df111426a80930d2a01ba040c4fb088a00d434a828d0c4a07a2037d54127e50176023803900ba01fc062805301464dd4973405d807209dc02e84d505aa270c04e80c50102028c34a8bb9103a427436e9239254a06cc15382ad02aa01bc14981370aca09840c3406f818a2ee44108819104a21dc46d828d009202740dd81ad05aa094c12e82130f2e1adcaa5822f03be2ad4073806e810306c404086dd037e06cc245803f0c8e0ad4122405d8152017406280a31c1e014a054c0a904da02a402e82770146031402381b11772207484e8177042607cc0c38a9d0372091c36e81b282ef224c84e81b1008e0b544e186dd036619dc0a3835b02ee06e40c382191605026e14686ca80bb017403f804680bb09dc05482d51386011c0d88081037e42b401f848b0972008402e846701361192136c067037d03fe04081c080630a3c04f402d819e00e41448031051209b426a82a927aa03fc01681552616028a154c0e9014500c6018828085133084140c6e100a509fe0af817484f312f45c5813d04db13540df80a3030e03a4019826c84ef1b6c101427381464e4c0dc403189aa010c14a9523018a028c0c380e9006209b60ab930a84c745dc5df8728819f0274054c0a9008d02be8da80d8815302bc01c80b10146050c25e91b504c6033c93a86dd0151033e4dd827d097a050c8da8ab3226a1e2c93a80ce84c7383c06240cf819e079c34a954c800300045e5425d80020e5a10cc0010431094e000827e84830004af0423d8002484211cc0010ce108b60008a3e84530004568422580022cda10fc00120c5086e0008bb4842700047594211800236aa105c001183108260008d58840f00046d6420380023b72100c001183507de0008c1283df00045e241eb80021be20f3c0011fb5078e0008fec83c3000482b41dd8002416a0edc00120a90766000906083a300047bd41cf800233da0e6c00119c107260009014838b000481141c18002)))) (q (q (ReplayFast.packedGroup 6 0x4c2e6807b0b9a15140a391eb112a46bc1aa80ce8027004c01e84d3007e08840b3403f8b9a151410e80ce8007027401c800b05aa270c01280030cc208c41a38035814606ec0d681b9028e134cab888951136490c40d883100dd000e001820300f200d2001c0250006028c00981b9007e06cc2eb807b828e140c0c3403f807e1d9400585570272080c0dc81b3028e05ac3ad85130a4628ba001c0250146002c00981cb028e06e410991eb00f622540c38219248620dc46e8003006100f6146803c80f717ec21b89f105aa270c09c81c71986303c94380ef0385003e25c944b001e1a6c1e0406f986e462a035c78f23b5016e27d800b0326024c2a2825908ea4bf403d929923d6144c00187970f2a1e340998697112a112441d86fe804b06fc012803900b61a7c017804900a60a1ca5b806b298a1b2c40e88210a56224c40c8ae922f2051c325806f06c201de37881b280df00bc02994b7103a42740dc82dd26a9016e01280390016019c34f946701b201e45dc80ff103a52cc44981c923d64b1426e81c4804b0094028c177001500de1268864804b09b401c401d805e4a8c119844c8027136402f848716fe4c6423e811104ea4202008d4590595003e2ab84b28017011c00281b50022002c0df8029003a004c5ea809d0bca003c07982a9135e18143768203053610ec0a3400f8976016c0a38447099e015401282030a5e061c09d80a1222e4e741bb86931056003c001922510920794062402589ba12ec01481b100a1004e00e8011037e002c0dc8037013a009411f81470426016c33c80f30552004a01bc1b9002206fc00e8043006e03cc15493d5002500de02d93e5028d007600881bf001600e4143801d29d6027411c86f12a5a06cc40e87bf213a224c01b81470e4e4e7c051403789ba0a1c267805503fa01dc851818702aa0a9c2ae869f0b924b6436c401d801600e414381b9003a02740f8952c803b002c01c8287005206c400881bf003a051c3938237010500760dc815f015607f403b8187003a08a2013c5d90bca076a009c0ab002606244ce4011806e009c00580a3033e02cc7ae809d0372031425e9525002100de22980370a0a002c04e80010bca0bbc0c386ed00de009429784a903f61814513406f828e51bc1014037804e002c01d84bd0d3e549c2948213037217640af80370216061a01bd3e51e2e051a013c00b004e00e414384010139009e00580270146021401c4027804e13742a8800b05aa01bca378147007200dca5b880f0342032440e80c5036614bc19191250826162411489b8804f002c01380811a763214042c28703e9020605980a2804f002c013946f0101009e01c81b9004e051a040c00b00df00e4035d57d0405002e02980cd00d6002c311806b0016308404083ed00de084a040c13d06a501be11e827280d7014c04e806f00d6002c06685e509f60bbc941820308aa22348658621042614340c3406b813a00140cf8c8900d613ec2f2845301e6141415485ff14c101ae27d85e508a603cc28282a900d501be037805280b712ec02d946f23f101be042800b801600e2035ca61071a181201ed467019500d6a3380c4805b270c173400b807a02240df80530116094c4e180350102002c03580c88017270c04580350102094c06482532876208c865881d2132025c2b1814b025a1794243806f2336026c8b5956b0426002c15c8293243e0ddc082817b02ea0a34597860514dd002e2b1803f005a002a040c253000a0204064c1472706061a005c0050016060a01ac08b1386032406692e5006a01ac0668253042608a4018881d213a051c02a93870d3e0392035c06b013903264e1808b006a094ca1d80cd0192033e9728212806b033c01a80cd04a61a7c9728213045200c440e909d028e01549c380e583723f5c04e4035800a0b9c06180350339033e24582532876208c865809b04264b94066c0050369002e0ab80050bca088c186814f1082002ca2640c99046432c09685e510ea1884064861709ee12a457940c99046432c40e812d0bca026c43a8621090e185c27b8af309464b14087861d0211026e09585e510ea0bb4310408b81060226029800528ce06d2041c0a30552026c062408185ce06d203ccbb9248a2df2012c1b921f60272002c6e10009004e0ab827e800b014c009811501d2009401784d52616055c0c38025022a03a426a800500f243ac153802f26fa205c9218729042608a40184079822a009426a807909aa009408a80810aba03a401790eb26161b2c1538155051e11cc109408181d200bc9cf8ae703b501e6074802f273e033c985402b8be217940ee4013802609dc0128067245e06fa009c0a300f2004c062802509aa027404081be802709dc36d8079004a04540629459104a236c40e828d0d2a095c00286b9005617fc041944d0cea044400986170e2a1adc36e878b0112077414181d88107001401281150472516440e828d0d2a020c14181b8810703f40ed815f00ed00ae0028025018a00fc245825705aa270c04b808300be513426b8ad30a3603d41b5802b0dba04340d9402b813a03940028025022a08e4a2c8823108a0a3404b82d50bca1b740d2802b0355020e0028025022a08e4041848b041e516441190cb103a427414682d51386025c04e81b1028e179403b90a302aa0a9c239821302a646dc310918f0716) (ReplayFast.packedGroup 6 0x4e82037c02900761334336820080d700ec26682008083060405e82c3008101a64d382e5133d017e29989b080bb511c4cf405b8052011c02b81b480b300a4033801680ab00a4028c18109be4b52026c12d0025012e0ad8028803f007c014403f9eee084200fd3892ce600740259151003e59cc26f8ef125be00fa025d6730776007200fc01f2ce6270c370820a803f012c0bc85f90b8659cc26f8055003a15448d495372d8a013415294b1003e550c02883250631014606b83651cc1007e028804b09be05e4b39801d23525b1402682a5075e084c2a885f923420e448489261003e562c138946d037d014626f81792ce600742a895370bf2170c21a8ef11cc101360bc9673003a015402581450f4a10bc3af94e5299256fc1ef83db04d2483a025c0510096015402690de80a305e42fc85c309be012c02a93892b7e1c24a24404d80aa012c0bc85f90b86137c022805123424a343dd804d164e077a026c4eb01b6446419e806103a9012e02a81790bf259cc9b68059008a170c26f801d0aa24a3425c804d0a2e012a02cc1790bf2170c0df80a9075d01562fc817928260146b39801c809b50a48294049835e5932020d0e3279e432201fc7cb030a101405e403d80ba138494684ff078211743198362807757c407d40378f7e23140144035814600a458e81bf006a1bb43708203036206f40da402189c20adc03e92972162023405e80210129000600082b0806b00a40b980528067011c01c811f030d00c60c184cd02c9004ea1e8823108a004a016c1d100ae06a2014c0010161007600080b10007000c04e400f8a9e0342001c00302b6003a00bc20900ae0842007c003001e005c01c8173014605cc00e82a9084500760078046802f0ce400b801b04221334080401782e6005a00dc02f287a2084a1c8146802f08140d3401583a206a4a1b814c80271794902400fad8a00e40b980a301224a5c0da81b9151a051a005c2a9008d001611580c480070a040da4001819a000c002800100161a7c57a800f00520a6c0a3400f8de207ec0d9400b8006000497480528003000400780050006002c00b8015037e084c00d87970026061c0c580528037270c026809c802f000400780030016005c00ac2d5002a06fa00bc141260e014a009c54b025259f2000c1bf001e005c024800b000600140148013013a006c1098797050a1414020803300024b4c448881b00e2089c34f8299244a47148b18ac50efe1d0c3d6401b8016000c002800f002e00a400d81412a22129ca92809d05460104a2791cf03a6061c163824f0a9606fc04e800125a622340d890cb0af601ac47381b2803706fc7928202802f519c029400f8016003c16a817680275494026400f8006002c01a92e90016000c01a800528ce00d41258213138601340c5809d045a03140df800103e50016002801300a5001600192e9037e006c0018005001e09340198001013a06e400b81b28037006c0018005001e01240058143097a00740e281e7031a2a74416881925ea02ba00ec003000a003c25e800b028646d400a401b8006003c126801b0426007401287ab229a17f42828001161100963c8879703b900760df8003000a003c00a8003097a531c005401ba37a000a00bc78f1ced00560298f5d0189003e0078015260a0a5490f801b014a424432240158496002a007c18b0015001600280a30006085c005400580060014051800b250601fa002c017001e00140498015039a073c06f822501e2059c0b084fb09a615142e6816308aa186c0348887111a1a5c34c909d2132227486585b10b661af49a782d10a221b5c3ca82d701690056005807f0006005415e4017801e000c04b800b002e00740e681cf01be0894078813100aa016a00ec135260e01fa00bc00b000604d400784d9004a073c07880f7003a1734325802d094e12a408c818b006a093401b80ed0bfa1b643c791bd04d2084c3d58016805b073c0e684fb005a0934076934f117a222c8da93f3019500b60538b8b0542032c2768212804b136409a807f11c62edc01d805f094e12a429c8d8902d6102c01285fd02de0d2c32a964301ba1b6443283f4804b4b3404786d4803b07340e780f102c213ec22a888d219608ec090400f800602b4005400380060094007803929d6014400e802d013a014c0a392a31046061c865869f03f60162016c00b119a01dc029401d80720094001801d001e002ca7580510c9600b4018809d00a64a8c41190cb00b2061a018c69f06c100b6442801f02e21f3c2ae88cd2b36046c109819903d21eac12e8377104a21dc016879713f209a40eb402d83c60f840ee400f803a000c01282d5005a00f401c800f006200fc01282d5005a000c26e8147030e43440938641263d00fe007809c806300bc00588cd007e084c12e8031103a208441188931032432c04e87970366051c2f184cf114215e201fd44f0015003e01782d5005a002c4e184dd0aa217dc8c2800f022e084c10c8031103a44940a3403d80160d1c051401d807e00f401c8203003a014a02cd591036500fe005803d00fe00d43768160807b000c1c682fd040500d603f80e08007000c029800300271bc402c400f9642003a001c039004a000c005834705aa270c17386610069000e0dc8039000615142e68013009200bc184821d04264b940ca807903fd004e0018039004a)) (q (ReplayFast.packedGroup 6 0x148c88c85f523c6014402289ae8007007c01881bf097200d40278003005200c40df80432a4e084c01a800b0022000400c40118022011a001c01f036e00d4027801b001600bc001801500b9000e01881bf008609bc135803b004212bc00980350016549c109801b0a3a00ac27f858700820044001836d007901065e081ef23e500ae09e91e3158e1a0434280690f6a01242fa802a805f00c40df80430972029200fc01f000d008e011804104d600a2008c01b081e269a007c011003e003c109800b009e004c0178269009a2682028c06d0925013e03680f2802b01b400a404d850a006a003c0070035012e119801a808b26b488c91e3158e26ac340805e801701b40054029818200a2000c0010499010605c8028807f0004071403d800256c201dd625005100c60148001075d00be8718028805b518c014402b800254c2013d11d0051009645b8028804702ec014402180c200a200dc00100a50066000843e802f000415240158002097a009c0bd005100460c08028801f137c014400d89b600a2004c0650051000e4d889af0a5a26b2000c029001a003c004801f002e06a400e81f7000205d416a89c3010605cc05182b7252e02a40a680d3009e00441498213057e208440c86dd03b210dc2fd800305f10046014800f0012007c15b801703521b7460f81d8801b003c004801f002e06a436d8158801300a40418011001217ac03381bf00fe455c01f40098052004401d800f0106025c00a8013005a01ec03381bf056e00a400e806502e6028c0748083005e047c04c8823108a025c02b82d51386483c0aa81a50be2066c00480c3006201dc242800c801300a40418173014600bc08f80991042206440e9099245600240e982910591004e014808300ce06fc008800f0026053400c84ab01f90066014808302e6006c0514013805205cc05180e90106019c0df82c3005e005408f80991046211404b9157241e055400981a50346172c2048019004e00ac02680230f7e00c4a3491d3069e031a00cc029010605cc051802f002a047c04c8823108a03a4161920f02aa06942f885cb00ce06fc8ab84e1104a236c008803b05aa270c04b80010972008401280410aa214a489c803d23ee165c34d801905b20d5a020c00f02b200c4069403d8972154429491390d260572012c00f01060a3437d80d2804300a425c8083023e05cc051802f0132208c42280e9034610240d285cb0586208440c881d2132209446d82d51386011401e928d0afa48ac904862b0012089c92881030936057413e82f2802b00a4041809700ae0044007800102ea060c0b28107032a00c40ff401180520b544e18083000205cc051846d00ce06fc008821b1cb60054a57864302d20d8c0bd4011805211b401083390106008400880290106019c0df8021001e07441c681911046432cac884ab031d003e0078041028d003e0148017004a020c04881730146003c34a81b480834a5c014403f82a20b2c018c029010605cc77b80a2804b00040c34017802e00a2010c02902e6028c041802f023e4eb2001c02902e6028c041802f0005005e0008020802b00a400080308007089c12a824300e645248ff40018096000c00080bf00c61ba4103400384da005c001802902da4a6c0258001007d000e0148173014600bc00b816d0576007c02580030002018c012825d056e23ccae2827d013e208c8658014804b00a405b80178052005c25c8557009619a402d4017802e00a403185cb03da137c02040178052018c00b80510c01005e031800304260094a4a4003a5ca000a00ac1b30372470404e40038052424c00e400180520b544e180010762007401480b7000300a40008003067205cc0518055002a012c03d93ab002d000e014800100062f742428059037d000e01482b7005201548a080630c06136c000806b00060b544e18079241e147c997817f20fe01c4327853b00de3e8402c84b9037d01be38a870700c61ea4037928a80e300a45b2848500e206fa02cc04b00b101c6025800100b101be38a87070f520efc35140018052018c161800100ca192c907808721aa1b42000c0290586018c001855700aa00044628865093a0eaa000c02900aa0b544e182c307d2138403c80030cb61ae42ab866100c605cc03e807100de020425484b90daa49f40df88650cf60eac06a836706da0c2c154860314a61fa4000408180520e64001407d8052000c32d807d074a06fa038c0290006155c334802900aa020416183e909c2000c2ab806309521b54432872d075601c4089836b010a07e42c787b4810b00a425482c30aae1624afd408180c6180c2dd85a280fb018cb2d4003805201f4001406b80d600a203ec08d005101c6014878105aa270c270927d0f8e1934038407b8052021419c406f805205cc1b9806f05aa270c270807901f100065268a55149e29b41f283a10fc60002011c02909c223a2000c1eb11c2239442a881100020ca4011404d83c202fc026815080c700a416a89c30102007416183e909c201e403d80550bfe05cc8bd923725360b3c03193bb02fe01f40384085872a00a2040c081037e019c041c04b0071020601483a500f601fe025805a80fb41fc2e3837111f501ee014816d086e4a6c00181390bf6071a03bc0770051018e014806309e901e60148335068205f49d0407780ae087a038c02924a6) (q (ReplayFast.packedGroup 3 0xc0004005800a06ca001c0050366000c01b801c800b1bc400d4003803e00d400d804f0016000c00289a1050e00e2002c01f003600d4027800b0006001400482970292003c00340098ac6005c1c783d507920ef41e789b3134e26944d1872f0eea0de443889050de21e62002c01f006a000c005800500ea205c921803900364a8c01a4005803e011c01a801f0006013c005899b000a012c0198025006206fc01c81b904064eac8208146800b001400d4003806206fc558802f003e00c40df80430972000c0068009027a008c013802d04ce15fa001c01f006206fc0219527042600d402780030a1e002c008803f0032) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34235 : (runProg 6 (evenMask 217) (s34235,get4 s34235 0) p34235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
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
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [41, 61] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [63] [24, 58] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h54 h56 h72 h74 h85 h104 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s34235 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3312 u120 120),Z7683,(R u1 Z3 1)⟩,⟨Z929,(R (R Z4827 u8 8) u72 72),Z929,Z929⟩,⟨(R u91 Z1592 91),Z6555,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2485 u104 104),Z7085,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨Z183,Z3617,Z183,Z183⟩,⟨(R u54 Z1108 54),Z5135,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1815,(R (R (R Z6756 u10 10) u74 74) u104 104),Z1815,Z1815⟩,⟨Z2687,(R (R Z7197 u10 10) u74 74),Z2687,Z2687⟩⟩,⟨⟨Z639,Z3876,Z639,Z639⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5789,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2160,Z6870,Z2160,Z2160⟩,⟨(R u121 Z2930 121),Z7311,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z765,Z4621,Z765,Z765⟩,⟨(R u85 Z1481 85),(R (R Z6180 u10 10) u74 74),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2365,Z6978,Z2365,Z2365⟩,⟨(R u121 Z3142 121),(R Z7467 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3375,(R Z7742 u104 104),(R u65 Z26 65)⟩,⟨(R u91 Z980 91),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1640,Z6654,Z1640,Z1640⟩,⟨(R u54 Z2558 54),Z7118,(R u54 Z2558 54),(R u54 Z2558 54)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3665,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1135,Z5282,Z1135,Z1135⟩,⟨(R (R u37 Z1888 37) u38 38),Z6778,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7229 u10 10) u74 74),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z674,(R (R Z4000 u8 8) u72 72),Z674,Z674⟩,⟨(R Z1356 u74 74),Z5966,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2220 u108 108),Z6896,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2946,Z7360,Z2946,Z2946⟩⟩,⟨⟨Z796,(R (R Z4736 u8 8) u72 72),Z796,Z796⟩,⟨Z1513,(R (R Z6219 u10 10) u74 74),Z1513,Z1513⟩,⟨Z2382,Z7005,Z2382,Z2382⟩,⟨Z3196,Z7512,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3470,(R Z7775 u104 104),(R u65 Z67 65)⟩,⟨Z1021,Z4922,Z1021,Z1021⟩,⟨Z1657,Z6717,Z1657,Z1657⟩,⟨Z2594,Z7144,Z2594,Z2594⟩⟩,⟨⟨(R Z429 u10 10),Z3747,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1183,Z5474,Z1183,Z1183⟩,⟨Z1958,Z6804,Z1958,Z1958⟩,⟨(R u56 Z2813 56),(R (R (R Z7249 u10 10) u74 74) u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z711,Z4124,Z711,Z711⟩,⟨(R u91 Z1388 91),Z6012,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6916 u10 10) u74 74),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2980 121),Z7401,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4765 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1536,(R Z6318 u104 104),Z1536,Z1536⟩,⟨Z2430,(R (R Z7037 u10 10) u74 74),Z2430,Z2430⟩,⟨Z3246,(R Z7541 u104 104),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3564,(R Z7811 u104 104),(R u65 Z125 65)⟩,⟨Z1039,Z5022,Z1039,Z1039⟩,⟨Z1758,Z6737,Z1758,Z1758⟩,⟨Z2647,(R (R Z7177 u10 10) u74 74),Z2647,Z2647⟩⟩,⟨⟨(R u91 Z558 91),Z3826,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u56 Z1214 56),Z5677,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u101 Z2000 101),(R Z6840 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 (R u54 Z2863 54) 56),(R (R (R Z7271 u10 10) u74 74) u104 104),(R u56 (R u54 Z2863 54) 56),(R u56 (R u54 Z2863 54) 56)⟩⟩,⟨⟨Z738,Z4448,Z738,Z738⟩,⟨(R u91 Z1421 91),Z6097,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2322 101),Z6944,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3091,Z7435,Z3091,Z3091⟩⟩,⟨⟨Z898,(R (R Z4791 u8 8) u72 72),Z898,Z898⟩,⟨Z1553,Z6459,Z1553,Z1553⟩,⟨(R u44 Z2446 44),Z7059,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u56 Z3278 56),Z7648,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3316 u120 120),Z7695,(R u1 Z9 1)⟩,⟨Z933,(R (R (R Z4839 u8 8) u36 36) u72 72),Z933,Z933⟩,⟨Z1606,Z6596,Z1606,Z1606⟩,⟨(R u57 Z2499 57),Z7090,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R Z190 u72 72),Z3633,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1112,(R Z5155 u36 36),Z1112,Z1112⟩,⟨Z1854,(R (R Z6762 u10 10) u74 74),Z1854,Z1854⟩,⟨(R Z2694 u120 120),(R (R Z7203 u10 10) u74 74),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z644,Z3881,Z644,Z644⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5800,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2167 u74 74) u108 108),Z6876,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R u121 Z2934 121),Z7332,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z772,Z4668,Z772,Z772⟩,⟨(R u85 Z1488 85),(R (R Z6196 u10 10) u74 74),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2370,Z6986,Z2370,Z2370⟩,⟨Z3155,Z7478,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3382,Z7754,(R u65 Z33 65)⟩,⟨Z992,(R (R Z4870 u8 8) u72 72),Z992,Z992⟩,⟨Z1645,Z6686,Z1645,Z1645⟩,⟨Z2571,Z7128,Z2571,Z2571⟩⟩,⟨⟨(R Z298 u69 69),Z3690,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1154,Z5365,Z1154,Z1154⟩,⟨(R u101 Z1892 101),(R Z6785 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 (R u54 Z2757 54) 56),(R (R Z7234 u10 10) u74 74),(R u56 (R u54 Z2757 54) 56),(R u56 (R u54 Z2757 54) 56)⟩⟩,⟨⟨Z681,(R (R Z4016 u8 8) u72 72),Z681,Z681⟩,⟨(R u27 Z1364 27),Z5976,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2226 44),(R (R Z6901 u10 10) u74 74),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2950 57),Z7366,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z802 u8 8),(R (R (R Z4741 u8 8) u36 36) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1521,(R (R Z6227 u10 10) u74 74),Z1521,Z1521⟩,⟨Z2392,(R Z7012 u104 104),Z2392,Z2392⟩,⟨(R Z3206 u118 118),Z7522,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,Z7786,(R u1 Z89 1)⟩,⟨Z1027,Z4959,Z1027,Z1027⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6722,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2623,(R Z7151 u104 104),Z2623,Z2623⟩⟩,⟨⟨(R Z455 u74 74),Z3756,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u85 Z1188 85),Z5492,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1962 37),Z6820,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2843,(R (R Z7255 u10 10) u74 74),Z2843,Z2843⟩⟩,⟨⟨(R Z718 u74 74),Z4196,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1392 91),Z6032,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2284 37),Z6922,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7406,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4770 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1540,Z6366,Z1540,Z1540⟩,⟨Z2434,(R (R Z7042 u10 10) u74 74),Z2434,Z2434⟩,⟨Z3257,Z7555,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,Z7833,(R u65 Z130 65)⟩,⟨(R u85 Z1070 85),Z5036,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1762,Z6742,Z1762,Z1762⟩,⟨(R u56 Z2652 56),(R (R Z7182 u10 10) u74 74),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R u44 Z583 44),Z3840,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1228,(R Z5714 u36 36),Z1228,Z1228⟩,⟨Z2086,Z6847,Z2086,Z2086⟩,⟨(R u56 (R u54 Z2870 54) 56),(R (R Z7283 u10 10) u74 74),(R u56 (R u54 Z2870 54) 56),(R u56 (R u54 Z2870 54) 56)⟩⟩,⟨⟨Z747,Z4512,Z747,Z747⟩,⟨(R u91 Z1425 91),Z6122,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2341,Z6949,Z2341,Z2341⟩,⟨(R Z3101 u108 108),Z7447,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z909,(R (R Z4801 u8 8) u72 72),Z909,Z909⟩,⟨(R u27 Z1560 27),Z6471,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2450,Z7070,Z2450,Z2450⟩,⟨(R u56 Z3284 56),Z7656,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3339,Z7703,(R u1 Z16 1)⟩,⟨(R u27 Z941 27),(R (R Z4847 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1621,(R Z6610 u104 104),Z1621,Z1621⟩,⟨(R u121 Z2525 121),Z7107,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3641,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1122 85),Z5213,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1867 u104 104),Z6768,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2699 u120 120),(R (R (R Z7207 u10 10) u74 74) u104 104),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z660,Z3886,Z660,Z660⟩,⟨Z1318,Z5823,Z1318,Z1318⟩,⟨(R u44 Z2171 44),(R (R Z6884 u10 10) u74 74),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z2938 121),Z7338,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z776,Z4688,Z776,Z776⟩,⟨Z1501,(R (R (R Z6203 u10 10) u74 74) u104 104),Z1501,Z1501⟩,⟨Z2374,(R Z6993 u104 104),Z2374,Z2374⟩,⟨(R u54 Z3173 54),Z7485,(R u54 Z3173 54),(R u54 Z3173 54)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3390,Z7761,(R u1 Z38 1)⟩,⟨Z1005,(R (R Z4881 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1649,Z6696,Z1649,Z1649⟩,⟨Z2583,Z7133,Z2583,Z2583⟩⟩,⟨⟨(R Z323 u8 8),Z3699,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1173,Z5387,Z1173,Z1173⟩,⟨(R u101 Z1898 101),Z6791,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 (R u54 Z2766 54) 56),(R (R Z7239 u10 10) u74 74),(R u56 (R u54 Z2766 54) 56),(R u56 (R u54 Z2766 54) 56)⟩⟩,⟨⟨Z691,(R (R Z4032 u8 8) u72 72),Z691,Z691⟩,⟨(R u91 Z1379 91),Z5992,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2233 44),(R (R Z6906 u10 10) u74 74),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2956 57),(R Z7373 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z807,(R (R Z4748 u8 8) u72 72),Z807,Z807⟩,⟨Z1527,Z6250,Z1527,Z1527⟩,⟨Z2404,Z7025,Z2404,Z2404⟩,⟨Z3211,Z7529,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3510,Z7793,(R u1 Z99 1)⟩,⟨Z1031,Z4989,Z1031,Z1031⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6727,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2632,Z7165,Z2632,Z2632⟩⟩,⟨⟨(R u91 Z541 91),Z3786,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1194,(R Z5532 u36 36),Z1194,Z1194⟩,⟨(R u37 Z1972 37),Z6825,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2854 u120 120),(R (R Z7260 u10 10) u74 74),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R Z722 u74 74),Z4304,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1396 27),Z6056,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2304 101),Z6928,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7425,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4778 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1544,(R Z6371 u104 104),Z1544,Z1544⟩,⟨Z2438,(R (R Z7047 u10 10) u74 74),Z2438,Z2438⟩,⟨Z3264,Z7566,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3596,Z7839,(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1083 85),Z5099,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R Z1787 u36 36),Z6747,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2662,(R (R Z7187 u10 10) u74 74),Z2662,Z2662⟩⟩,⟨⟨(R Z612 u74 74),Z3860,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1248 u72 72),Z5750,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u121 Z2102 121),Z6854,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 (R u54 Z2874 54) 56),(R (R Z7292 u10 10) u74 74),(R u56 (R u54 Z2874 54) 56),(R u56 (R u54 Z2874 54) 56)⟩⟩,⟨⟨Z754,Z4548,Z754,Z754⟩,⟨(R u91 Z1429 91),(R Z6138 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2350 u38 38),Z6954,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3106 57),Z7452,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z920,(R (R Z4805 u8 8) u72 72),Z920,Z920⟩,⟨(R u27 Z1571 27),Z6528,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u44 Z2454 44),(R Z7074 u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3296,(R Z7663 u104 104),Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,Z7736,(R u65 Z21 65)⟩,⟨(R u91 Z971 91),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1631,(R Z6622 u104 104),Z1631,Z1631⟩,⟨(R u54 Z2547 54),Z7112,(R u54 Z2547 54),(R u54 Z2547 54)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3647,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1127 85),(R Z5225 u36 36),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1880 37),Z6773,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u54 (R u37 Z2708 37) 54),(R (R Z7213 u10 10) u74 74),(R u54 (R u37 Z2708 37) 54),(R u54 (R u37 Z2708 37) 54)⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z3988 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1344,Z5958,Z1344,Z1344⟩,⟨Z2209,Z6891,Z2209,Z2209⟩,⟨(R u121 Z2942 121),Z7353,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z781,Z4724,Z781,Z781⟩,⟨Z1507,(R (R Z6214 u10 10) u74 74),Z1507,Z1507⟩,⟨Z2378,Z7000,Z2378,Z2378⟩,⟨Z3181,(R Z7504 u104 104),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3446,(R Z7770 u104 104),(R u1 Z45 1)⟩,⟨Z1014,(R (R Z4888 u8 8) u72 72),Z1014,Z1014⟩,⟨Z1653,Z6713,Z1653,Z1653⟩,⟨(R Z2590 u118 118),Z7139,(R Z2590 u118 118),(R Z2590 u118 118)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3742,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1178 85),Z5437,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1936 101),Z6797,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2806,(R (R Z7244 u10 10) u74 74),Z2806,Z2806⟩⟩,⟨⟨Z701,Z4052,Z701,Z701⟩,⟨(R u91 Z1383 91),(R Z5998 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2242 44),(R (R Z6911 u10 10) u74 74),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2976 121),Z7390,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z815,(R (R Z4757 u8 8) u72 72),Z815,Z815⟩,⟨Z1532,Z6276,Z1532,Z1532⟩,⟨Z2415,Z7030,Z2415,Z2415⟩,⟨Z3239,Z7534,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3540,(R Z7806 u104 104),(R u65 Z115 65)⟩,⟨Z1035,(R Z5014 u36 36),Z1035,Z1035⟩,⟨(R (R Z1735 u36 36) u38 38),Z6732,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2642,Z7172,Z2642,Z2642⟩⟩,⟨⟨(R u91 Z550 91),Z3813,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u56 Z1205 56),(R Z5550 u36 36),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z1996 101),Z6833,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2858,(R (R (R Z7266 u10 10) u74 74) u104 104),Z2858,Z2858⟩⟩,⟨⟨Z728,Z4348,Z728,Z728⟩,⟨(R u27 Z1400 27),Z6093,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2313 101),(R Z6938 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3052,Z7430,Z3052,Z3052⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4784 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1548,Z6394,Z1548,Z1548⟩,⟨(R u44 Z2442 44),(R (R Z7052 u10 10) u74 74),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u56 Z3272 56),Z7643,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨Z175,Z3613,Z175,Z175⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5115,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1800,(R (R Z6752 u10 10) u74 74),Z1800,Z1800⟩,⟨Z2677,(R (R Z7192 u10 10) u74 74),Z2677,Z2677⟩⟩,⟨⟨(R Z616 u108 108),Z3868,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5771 u36 36),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2122,(R Z6859 u104 104),Z2122,Z2122⟩,⟨(R u56 Z2884 56),Z7301,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z759,Z4596,Z759,Z759⟩,⟨(R Z1469 u21 21),Z6164,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2355 u38 38),Z6973,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3132 121),(R Z7462 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z924,(R (R Z4811 u8 8) u72 72),Z924,Z924⟩,⟨(R u91 Z1585 91),(R Z6538 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2471,Z7080,Z2471,Z2471⟩,⟨Z3303,Z7676,Z3303,Z3303⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3313,Z7684,(R u1 Z5 1)⟩,⟨Z930,(R (R (R Z4828 u8 8) u36 36) u72 72),Z930,Z930⟩,⟨(R u91 Z1596 91),Z6562,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7086,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨Z187,Z3619,Z187,Z187⟩,⟨Z1109,Z5136,Z1109,Z1109⟩,⟨Z1817,(R (R Z6758 u10 10) u74 74),Z1817,Z1817⟩,⟨Z2688,(R (R Z7198 u10 10) u74 74),Z2688,Z2688⟩⟩,⟨⟨Z640,Z3877,Z640,Z640⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5793,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2164 u108 108),Z6872,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2931 121),(R Z7312 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z768,Z4648,Z768,Z768⟩,⟨(R u85 Z1482 85),(R (R Z6186 u10 10) u74 74),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2366,Z6980,Z2366,Z2366⟩,⟨(R u121 Z3143 121),Z7474,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3376,(R Z7743 u104 104),(R u65 Z27 65)⟩,⟨(R u91 Z982 91),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1641,Z6667,Z1641,Z1641⟩,⟨(R u54 Z2559 54),Z7119,(R u54 Z2559 54),(R u54 Z2559 54)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3666,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1138,Z5292,Z1138,Z1138⟩,⟨(R u101 Z1889 101),Z6779,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R (R Z7230 u10 10) u74 74) u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z675,(R (R Z4004 u8 8) u72 72),Z675,Z675⟩,⟨(R Z1357 u74 74),Z5969,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2221 u108 108),Z6897,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2947 57),(R Z7362 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4738 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1515,(R (R Z6220 u10 10) u74 74),Z1515,Z1515⟩,⟨Z2383,Z7007,Z2383,Z2383⟩,⟨Z3197,Z7513,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3471,Z7782,(R u65 Z68 65)⟩,⟨Z1022,Z4946,Z1022,Z1022⟩,⟨Z1658,Z6719,Z1658,Z1658⟩,⟨Z2600,(R Z7146 u104 104),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z443 65),Z3749,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1184,Z5478,Z1184,Z1184⟩,⟨(R u37 Z1959 37),Z6805,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2815 56),(R (R Z7251 u10 10) u74 74),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z712,Z4140,Z712,Z712⟩,⟨(R u91 Z1389 91),Z6013,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2276,Z6917,Z2276,Z2276⟩,⟨(R u121 Z2981 121),Z7402,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4766 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1537,(R Z6319 u104 104),Z1537,Z1537⟩,⟨Z2431,(R (R Z7038 u10 10) u74 74),Z2431,Z2431⟩,⟨Z3247,(R Z7542 u104 104),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,(R Z7813 u104 104),(R u65 Z126 65)⟩,⟨Z1040,Z5026,Z1040,Z1040⟩,⟨Z1759,Z6738,Z1759,Z1759⟩,⟨(R u56 Z2648 56),(R (R Z7178 u10 10) u74 74),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨Z560,Z3830,Z560,Z560⟩,⟨(R u56 Z1216 56),(R Z5709 u36 36),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2019 56),Z6843,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u56 Z2865 56),(R (R Z7278 u10 10) u74 74),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z739,Z4460,Z739,Z739⟩,⟨(R u91 Z1422 91),Z6099,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2329,Z6945,Z2329,Z2329⟩,⟨Z3096,Z7438,Z3096,Z3096⟩⟩,⟨⟨Z901,(R (R Z4792 u8 8) u72 72),Z901,Z901⟩,⟨(R u27 Z1554 27),(R Z6461 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u44 Z2447 44),(R Z7060 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R u56 Z3279 56),Z7650,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3317,Z7699,(R u1 Z10 1)⟩,⟨Z934,(R (R Z4840 u8 8) u72 72),Z934,Z934⟩,⟨Z1609,Z6598,Z1609,Z1609⟩,⟨(R u121 Z2516 121),Z7091,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z191,Z3635,Z191,Z191⟩,⟨(R u54 Z1113 54),Z5192,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1860,(R (R Z6763 u10 10) u74 74),Z1860,Z1860⟩,⟨(R Z2695 u120 120),(R (R Z7204 u10 10) u74 74),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z645,Z3882,Z645,Z645⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5805,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2168 u74 74),Z6879,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2935 121),Z7333,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z773,Z4672,Z773,Z773⟩,⟨(R u85 Z1493 85),(R (R Z6198 u10 10) u74 74),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2371,Z6988,Z2371,Z2371⟩,⟨Z3158,Z7479,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3384,Z7755,(R (R u65 Z34 65) u69 69)⟩,⟨Z1001,(R (R Z4874 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1646,Z6688,Z1646,Z1646⟩,⟨Z2577,(R Z7129 u104 104),Z2577,Z2577⟩⟩,⟨⟨Z300,Z3691,Z300,Z300⟩,⟨Z1158,(R Z5376 u36 36),Z1158,Z1158⟩,⟨(R u101 Z1894 101),Z6787,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u54 Z2758 54),(R (R Z7236 u10 10) u74 74),(R u54 Z2758 54),(R u54 Z2758 54)⟩⟩,⟨⟨Z685,(R (R Z4020 u8 8) u72 72),Z685,Z685⟩,⟨(R u27 Z1371 27),Z5982,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 Z2227 44),(R (R Z6902 u10 10) u74 74),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2951 57),Z7368,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4742 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1524,(R (R Z6228 u10 10) u74 74),Z1524,Z1524⟩,⟨Z2395,(R Z7014 u104 104),Z2395,Z2395⟩,⟨(R Z3208 u118 118),(R Z7523 u104 104),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3491,Z7787,(R u1 Z90 1)⟩,⟨Z1028,Z4963,Z1028,Z1028⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6723 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2626,Z7159,Z2626,Z2626⟩⟩,⟨⟨(R u27 Z518 27),Z3757,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1189 85),Z5497,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1969 37),(R Z6821 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2850,(R (R Z7256 u10 10) u74 74),Z2850,Z2850⟩⟩,⟨⟨(R Z719 u74 74),Z4204,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1393 91),(R (R Z6034 u10 10) u74 74),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2285 37),(R Z6924 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7407,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4773 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1541,Z6368,Z1541,Z1541⟩,⟨Z2435,(R (R Z7043 u10 10) u74 74),Z2435,Z2435⟩,⟨Z3259,Z7559,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z139,Z3577,Z7835,Z139⟩,⟨(R u85 Z1072 85),Z5039,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1763,Z6743,Z1763,Z1763⟩,⟨(R u56 Z2654 56),(R (R Z7183 u10 10) u74 74),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R u44 Z585 44),Z3854,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1229,Z5735,Z1229,Z1229⟩,⟨(R u121 Z2093 121),(R Z6848 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 (R u54 Z2871 54) 56),(R (R Z7285 u10 10) u74 74),(R u56 (R u54 Z2871 54) 56),(R u56 (R u54 Z2871 54) 56)⟩⟩,⟨⟨Z751,(R Z4516 u36 36),Z751,Z751⟩,⟨(R u91 Z1426 91),Z6124,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2342,Z6950,Z2342,Z2342⟩,⟨(R Z3102 u108 108),Z7448,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z911,(R (R Z4802 u8 8) u72 72),Z911,Z911⟩,⟨(R u27 Z1565 27),Z6472,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2451,Z7071,Z2451,Z2451⟩,⟨Z3291,Z7658,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3341,Z7728,(R u1 Z17 1)⟩,⟨(R u27 Z945 27),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1626,(R Z6612 u104 104),Z1626,Z1626⟩,⟨(R u121 Z2529 121),Z7108,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3642,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1123 85),Z5215,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6769,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2700,(R (R Z7209 u10 10) u74 74),Z2700,Z2700⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z3976 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1329,Z5850,Z1329,Z1329⟩,⟨(R u44 Z2175 44),Z6886,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2939 121),Z7339,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z777,Z4692,Z777,Z777⟩,⟨Z1502,(R (R (R Z6204 u10 10) u74 74) u104 104),Z1502,Z1502⟩,⟨Z2375,Z6996,Z2375,Z2375⟩,⟨Z3174,Z7501,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3403,Z7764,(R u1 Z39 1)⟩,⟨Z1008,(R (R Z4882 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1650,Z6698,Z1650,Z1650⟩,⟨Z2587,Z7135,Z2587,Z2587⟩⟩,⟨⟨(R Z324 u8 8),Z3726,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1175 85),Z5390,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1899 101),Z6792,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 (R u54 Z2768 54) 56),(R (R (R Z7240 u10 10) u74 74) u104 104),(R u56 (R u54 Z2768 54) 56),(R u56 (R u54 Z2768 54) 56)⟩⟩,⟨⟨(R Z692 u10 10),(R (R Z4040 u8 8) u72 72),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u91 Z1380 91),Z5993,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2235 44),(R (R Z6907 u10 10) u74 74),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2973 121),(R Z7375 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z809,(R (R Z4749 u8 8) u72 72),Z809,Z809⟩,⟨Z1528,(R Z6262 u104 104),Z1528,Z1528⟩,⟨Z2406,Z7026,Z2406,Z2406⟩,⟨Z3233,Z7530,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3512,Z7796,(R u1 Z100 1)⟩,⟨Z1032,(R Z5002 u36 36),Z1032,Z1032⟩,⟨Z1712,Z6729,Z1712,Z1712⟩,⟨Z2636,Z7166,Z2636,Z2636⟩⟩,⟨⟨(R u91 Z544 91),Z3787,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1199,(R Z5543 u36 36),Z1199,Z1199⟩,⟨(R u37 Z1973 37),Z6827,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2855 u120 120),(R (R Z7261 u10 10) u74 74),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z723 u74 74),Z4308,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1397 27),Z6065,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2307 101),Z6934,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7426 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z4781 u8 8) u72 72),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1545,(R Z6372 u104 104),Z1545,Z1545⟩,⟨Z2439,(R (R Z7048 u10 10) u74 74),Z2439,Z2439⟩,⟨(R u56 Z3266 56),Z7634,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3599,Z7844,(R Z165 u36 36)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5100,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z1788 u36 36),(R (R Z6748 u10 10) u74 74),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u56 Z2665 56),(R (R Z7188 u10 10) u74 74),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3861,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1249 u120 120),(R Z5761 u36 36),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u121 Z2106 121),Z6855,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 (R u54 Z2875 54) 56),Z7295,(R u56 (R u54 Z2875 54) 56),(R u56 (R u54 Z2875 54) 56)⟩⟩,⟨⟨Z755,(R Z4564 u36 36),Z755,Z755⟩,⟨(R u91 Z1430 91),(R Z6140 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2351 u38 38),Z6957,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3111 57),(R Z7453 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z921,(R (R Z4806 u8 8) u72 72),Z921,Z921⟩,⟨(R u27 Z1572 27),Z6533,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2455,Z7076,Z2455,Z2455⟩,⟨Z3297,(R Z7665 u104 104),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,Z7737,(R u65 Z22 65)⟩,⟨(R u91 Z973 91),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1632,(R Z6624 u104 104),Z1632,Z1632⟩,⟨(R u54 Z2553 54),Z7113,(R u54 Z2553 54),(R u54 Z2553 54)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3651,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1129 85),(R Z5269 u36 36),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1885 37),Z6774,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2738 101),(R (R Z7214 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z3991 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1351,Z5960,Z1351,Z1351⟩,⟨Z2214,Z6892,Z2214,Z2214⟩,⟨(R u121 Z2943 121),(R Z7354 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z784,(R (R Z4733 u8 8) u72 72),Z784,Z784⟩,⟨Z1510,(R (R Z6216 u10 10) u74 74),Z1510,Z1510⟩,⟨Z2379,(R Z7001 u104 104),Z2379,Z2379⟩,⟨Z3187,Z7506,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3456,(R Z7771 u104 104),(R u65 Z62 65)⟩,⟨Z1015,(R (R Z4891 u8 8) u72 72),Z1015,Z1015⟩,⟨Z1654,(R (R Z6714 u10 10) u74 74),Z1654,Z1654⟩,⟨Z2591,Z7140,Z2591,Z2591⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3743,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1180,Z5458,Z1180,Z1180⟩,⟨(R u101 Z1938 101),(R Z6798 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u56 Z2807 56),(R (R Z7246 u10 10) u74 74),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z705,Z4088,Z705,Z705⟩,⟨(R u91 Z1384 91),(R Z5999 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z6912 u10 10) u74 74),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2977 121),Z7394,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z816,(R (R (R Z4758 u8 8) u36 36) u72 72),Z816,Z816⟩,⟨Z1533,Z6309,Z1533,Z1533⟩,⟨Z2418,Z7032,Z2418,Z2418⟩,⟨Z3240,Z7537,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3543,(R Z7807 u104 104),(R u65 Z116 65)⟩,⟨Z1036,(R Z5018 u36 36),Z1036,Z1036⟩,⟨(R Z1737 u38 38),Z6733,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2644,(R (R Z7173 u10 10) u74 74),Z2644,Z2644⟩⟩,⟨⟨(R u91 Z554 91),Z3816,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1206,Z5602,Z1206,Z1206⟩,⟨(R u101 Z1997 101),Z6835,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u56 (R u54 Z2860 54) 56),(R (R (R Z7267 u10 10) u74 74) u104 104),(R u56 (R u54 Z2860 54) 56),(R u56 (R u54 Z2860 54) 56)⟩⟩,⟨⟨Z729,Z4359,Z729,Z729⟩,⟨(R u27 Z1401 27),Z6094,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2316 101),Z6940,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u44 Z3069 44),Z7432,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z883,(R (R Z4785 u8 8) u72 72),Z883,Z883⟩,⟨Z1549,Z6395,Z1549,Z1549⟩,⟨Z2443,Z7054,Z2443,Z2443⟩,⟨(R u56 Z3273 56),(R Z7644 u104 104),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨Z176,Z3614,Z176,Z176⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5116,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1812,(R (R Z6753 u10 10) u74 74),Z1812,Z1812⟩,⟨Z2681,(R (R Z7193 u10 10) u74 74),Z2681,Z2681⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3873,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5774 u36 36),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u44 Z2128 44),(R Z6861 u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2915 57),Z7303,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z760,Z4612,Z760,Z760⟩,⟨Z1470,(R (R Z6170 u10 10) u74 74),Z1470,Z1470⟩,⟨Z2356,(R Z6974 u104 104),Z2356,Z2356⟩,⟨(R u121 Z3136 121),(R Z7463 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z926,(R (R Z4815 u8 8) u72 72),Z926,Z926⟩,⟨(R u91 Z1586 91),(R Z6540 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2477,Z7081,Z2477,Z2477⟩,⟨Z3306,Z7677,Z3306,Z3306⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3314 u120 120),Z7688,(R u1 Z7 1)⟩,⟨Z931,(R (R Z4831 u8 8) u72 72),Z931,Z931⟩,⟨(R u91 Z1597 91),(R Z6570 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7087 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R Z188 u72 72),Z3620,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u54 Z1110 54),Z5146,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1847,(R (R Z6759 u10 10) u74 74),Z1847,Z1847⟩,⟨Z2689,(R (R Z7200 u10 10) u74 74),Z2689,Z2689⟩⟩,⟨⟨Z642,Z3879,Z642,Z642⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5796,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2165 u74 74) u108 108),Z6873,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R u121 Z2932 121),Z7315,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z770,Z4652,Z770,Z770⟩,⟨Z1483,(R (R Z6188 u10 10) u74 74),Z1483,Z1483⟩,⟨Z2367,Z6982,Z2367,Z2367⟩,⟨(R u121 Z3144 121),Z7475,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,(R Z7744 u104 104),(R u65 Z31 65)⟩,⟨Z985,(R (R (R Z4867 u8 8) u36 36) u72 72),Z985,Z985⟩,⟨Z1642,Z6676,Z1642,Z1642⟩,⟨(R u54 Z2560 54),Z7124,(R u54 Z2560 54),(R u54 Z2560 54)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3670,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1147 u118 118),Z5322,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u101 Z1890 101),Z6782,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 (R u54 Z2754 54) 56),(R (R Z7232 u10 10) u74 74),(R u56 (R u54 Z2754 54) 56),(R u56 (R u54 Z2754 54) 56)⟩⟩,⟨⟨Z679,(R (R Z4008 u8 8) u72 72),Z679,Z679⟩,⟨(R Z1358 u74 74),Z5971,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2222,Z6899,Z2222,Z2222⟩,⟨(R u57 Z2948 57),Z7364,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4739 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1518,(R (R Z6225 u10 10) u74 74),Z1518,Z1518⟩,⟨Z2388,Z7008,Z2388,Z2388⟩,⟨Z3200,Z7516,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3472,Z7783,(R u65 Z71 65)⟩,⟨Z1025,Z4949,Z1025,Z1025⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6720,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2616,(R Z7148 u104 104),Z2616,Z2616⟩⟩,⟨⟨(R u65 Z447 65),Z3750,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1186 85),Z5479,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1960 37),Z6818,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2824,(R (R Z7252 u10 10) u74 74),Z2824,Z2824⟩⟩,⟨⟨Z713,Z4160,Z713,Z713⟩,⟨(R u91 Z1390 91),Z6015,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2278 37),Z6918,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2982 121),(R Z7403 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z826,(R (R Z4768 u8 8) u72 72),Z826,Z826⟩,⟨Z1538,(R Z6320 u104 104),Z1538,Z1538⟩,⟨Z2432,(R (R Z7039 u10 10) u74 74),Z2432,Z2432⟩,⟨Z3251,(R Z7544 u104 104),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R Z7814 u104 104),(R u65 Z127 65)⟩,⟨Z1041,Z5029,Z1041,Z1041⟩,⟨Z1760,Z6739,Z1760,Z1760⟩,⟨Z2649,(R (R Z7179 u10 10) u74 74),Z2649,Z2649⟩⟩,⟨⟨Z565,Z3832,Z565,Z565⟩,⟨(R u56 Z1219 56),(R Z5710 u36 36),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6844,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2867 56),(R (R Z7279 u10 10) u74 74),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z742,Z4464,Z742,Z742⟩,⟨(R u91 Z1423 91),(R (R Z6102 u10 10) u74 74),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2330,Z6947,Z2330,Z2330⟩,⟨(R Z3099 u108 108),Z7440,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z906,(R (R Z4793 u8 8) u72 72),Z906,Z906⟩,⟨(R u27 Z1558 27),(R Z6463 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u44 Z2448 44),Z7067,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R u56 Z3281 56),(R Z7652 u104 104),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3319,Z7700,(R u1 Z11 1)⟩,⟨Z935,(R (R Z4842 u8 8) u72 72),Z935,Z935⟩,⟨Z1618,(R Z6606 u104 104),Z1618,Z1618⟩,⟨(R u121 Z2519 121),Z7093,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R Z192 u72 72),Z3637,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u54 Z1114 54),Z5199,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6765,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2696 u120 120),(R (R Z7205 u10 10) u74 74),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z647,Z3883,Z647,Z647⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5817,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2169 u74 74) u108 108),Z6880,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨(R u121 Z2936 121),Z7334,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z774,Z4676,Z774,Z774⟩,⟨Z1496,(R (R (R Z6201 u10 10) u74 74) u104 104),Z1496,Z1496⟩,⟨Z2372,Z6990,Z2372,Z2372⟩,⟨(R u54 Z3166 54),Z7482,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩⟩,⟨⟨⟨Z35,Z3385,Z7757,Z35⟩,⟨Z1002,(R (R Z4876 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1647,Z6693,Z1647,Z1647⟩,⟨Z2581,Z7131,Z2581,Z2581⟩⟩,⟨⟨(R Z321 u8 8),Z3692,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1167,Z5382,Z1167,Z1167⟩,⟨(R u101 Z1895 101),Z6788,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u54 Z2762 54),(R (R Z7237 u10 10) u74 74),(R u54 Z2762 54),(R u54 Z2762 54)⟩⟩,⟨⟨Z686,(R (R Z4024 u8 8) u72 72),Z686,Z686⟩,⟨(R u27 Z1377 27),Z5984,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2229 44),(R (R Z6903 u10 10) u74 74),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2952 57),(R Z7371 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z804,(R (R Z4743 u8 8) u72 72),Z804,Z804⟩,⟨Z1525,(R (R Z6232 u10 10) u74 74),Z1525,Z1525⟩,⟨Z2401,(R Z7015 u104 104),Z2401,Z2401⟩,⟨(R Z3209 u118 118),Z7525,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,Z7789,(R u1 Z91 1)⟩,⟨Z1029,Z4972,Z1029,Z1029⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6725,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2627,Z7161,Z2627,Z2627⟩⟩,⟨⟨(R u27 Z522 27),Z3763,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1190 85),Z5500,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1970 37),Z6823,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2851,(R (R (R Z7257 u10 10) u74 74) u104 104),Z2851,Z2851⟩⟩,⟨⟨(R Z720 u74 74),Z4220,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1394,Z6044,Z1394,Z1394⟩,⟨(R u37 Z2290 37),Z6926,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7409,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z830,(R (R Z4776 u8 8) u72 72),Z830,Z830⟩,⟨Z1542,(R Z6369 u104 104),Z1542,Z1542⟩,⟨(R u44 Z2436 44),(R (R Z7044 u10 10) u74 74),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3260,Z7562,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z141,Z3579,Z7836,Z141⟩,⟨(R u85 Z1073 85),Z5040,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1765,Z6744,Z1765,Z1765⟩,⟨(R u56 Z2658 56),(R (R Z7184 u10 10) u74 74),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨Z596,Z3858,Z596,Z596⟩,⟨Z1232,Z5736,Z1232,Z1232⟩,⟨(R u121 Z2096 121),Z6851,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 (R u54 Z2872 54) 56),(R (R Z7288 u10 10) u74 74),(R u56 (R u54 Z2872 54) 56),(R u56 (R u54 Z2872 54) 56)⟩⟩,⟨⟨Z752,Z4532,Z752,Z752⟩,⟨(R u91 Z1427 91),Z6126,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2345,(R Z6951 u104 104),Z2345,Z2345⟩,⟨(R Z3103 u108 108),Z7449,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z913,(R (R (R Z4803 u8 8) u36 36) u72 72),Z913,Z913⟩,⟨(R u27 Z1566 27),Z6488,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u44 Z2452 44),Z7072,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3293,(R Z7661 u104 104),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,(R Z7733 u104 104),(R u1 Z18 1)⟩,⟨(R u27 Z954 27),(R (R Z4852 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1628,(R Z6614 u104 104),Z1628,Z1628⟩,⟨Z2537,Z7109,Z2537,Z2537⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3644,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1124 85),Z5216,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6770,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u54 (R u37 Z2703 37) 54),(R (R Z7210 u10 10) u74 74),(R u54 (R u37 Z2703 37) 54),(R u54 (R u37 Z2703 37) 54)⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z3980 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1330 u10 10),Z5951,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2179 44),Z6887,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2940 121),Z7341,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z778,Z4700,Z778,Z778⟩,⟨Z1504,(R (R Z6210 u10 10) u74 74),Z1504,Z1504⟩,⟨Z2376,Z6997,Z2376,Z2376⟩,⟨(R u54 Z3175 54),Z7502,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3441,Z7765,(R u1 Z41 1)⟩,⟨Z1011,(R (R Z4883 u8 8) u72 72),Z1011,Z1011⟩,⟨Z1651,Z6700,Z1651,Z1651⟩,⟨(R Z2588 u118 118),Z7136,(R Z2588 u118 118),(R Z2588 u118 118)⟩⟩,⟨⟨Z326,Z3727,Z326,Z326⟩,⟨(R u85 Z1176 85),Z5394,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1901 101),Z6794,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u54 Z2771 54),(R (R Z7242 u10 10) u74 74),(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨Z699,(R (R Z4044 u8 8) u72 72),Z699,Z699⟩,⟨(R u91 Z1381 91),Z5995,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2236 44),(R (R Z6908 u10 10) u74 74),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2974 121),Z7384,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z810,(R (R Z4751 u8 8) u72 72),Z810,Z810⟩,⟨Z1529,(R Z6264 u104 104),Z1529,Z1529⟩,⟨Z2407,Z7027,Z2407,Z2407⟩,⟨Z3234,(R Z7531 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3536,(R Z7803 u104 104),(R u1 Z101 1)⟩,⟨Z1033,Z5005,Z1033,Z1033⟩,⟨(R (R Z1733 u36 36) u38 38),Z6730,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2639,Z7168,Z2639,Z2639⟩⟩,⟨⟨(R u91 Z546 91),Z3792,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1201,(R Z5545 u36 36),Z1201,Z1201⟩,⟨(R u37 Z1974 37),Z6829,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2856 u120 120),(R (R Z7263 u10 10) u74 74),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z724,Z4320,Z724,Z724⟩,⟨(R u27 Z1398 27),Z6067,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2310 101),Z6935,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7428,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4782 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1546,Z6382,Z1546,Z1546⟩,⟨(R u44 Z2440 44),(R (R Z7049 u10 10) u74 74),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u56 Z3269 56),Z7638,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3602,Z7845,(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5105 u36 36),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1791,(R (R Z6749 u10 10) u74 74),Z1791,Z1791⟩,⟨Z2675,(R (R Z7190 u10 10) u74 74),Z2675,Z2675⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3862,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5765 u36 36),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2112,(R Z6857 u104 104),Z2112,Z2112⟩,⟨(R u56 Z2878 56),Z7296,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z757,(R Z4584 u36 36),Z757,Z757⟩,⟨Z1446,Z6150,Z1446,Z1446⟩,⟨(R Z2353 u38 38),Z6958,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z3112 57),Z7455,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z922,(R (R Z4807 u8 8) u72 72),Z922,Z922⟩,⟨(R u91 Z1580 91),Z6535,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2464,Z7077,Z2464,Z2464⟩,⟨Z3300,Z7673,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,Z7739,(R u65 Z23 65)⟩,⟨(R u91 Z977 91),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1634,(R Z6626 u104 104),Z1634,Z1634⟩,⟨(R u54 Z2554 54),Z7114,(R u54 Z2554 54),(R u54 Z2554 54)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3661,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1132,(R Z5270 u36 36),Z1132,Z1132⟩,⟨(R u37 Z1886 37),Z6775,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R u101 Z2740 101),(R (R Z7227 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z671,(R (R Z3992 u8 8) u72 72),Z671,Z671⟩,⟨(R Z1354 u74 74),(R (R Z5962 u10 10) u74 74),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2217 u108 108),(R Z6893 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2944 121),Z7357,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z787,(R (R Z4734 u8 8) u72 72),Z787,Z787⟩,⟨Z1511,(R (R Z6217 u10 10) u74 74),Z1511,Z1511⟩,⟨Z2380,Z7003,Z2380,Z2380⟩,⟨Z3188,Z7507,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3463,(R Z7772 u104 104),(R u65 Z64 65)⟩,⟨Z1016,(R (R Z4892 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1655,Z6715,Z1655,Z1655⟩,⟨(R Z2592 u118 118),Z7141,(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3745,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1181,(R Z5464 u36 36),Z1181,Z1181⟩,⟨(R u101 Z1940 101),Z6800,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2808 56),(R (R Z7247 u10 10) u74 74),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z706,Z4096,Z706,Z706⟩,⟨(R u91 Z1385 91),(R Z6000 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6913 u10 10) u74 74),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2978 121),Z7399,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z819,(R (R Z4759 u8 8) u72 72),Z819,Z819⟩,⟨Z1534,Z6311,Z1534,Z1534⟩,⟨Z2427,Z7033,Z2427,Z2427⟩,⟨Z3241,Z7538,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3550,(R Z7808 u104 104),(R u65 Z117 65)⟩,⟨Z1037,(R Z5019 u36 36),Z1037,Z1037⟩,⟨Z1752,Z6734,Z1752,Z1752⟩,⟨Z2645,(R (R Z7174 u10 10) u74 74),Z2645,Z2645⟩⟩,⟨⟨(R u91 Z555 91),Z3823,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u56 Z1208 56),(R Z5611 u36 36),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z1998 101),Z6837,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 (R u54 Z2861 54) 56),(R (R (R Z7268 u10 10) u74 74) u104 104),(R u56 (R u54 Z2861 54) 56),(R u56 (R u54 Z2861 54) 56)⟩⟩,⟨⟨Z732,Z4360,Z732,Z732⟩,⟨(R u27 Z1402 27),Z6095,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2317 101),Z6941,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3074,Z7433,Z3074,Z3074⟩⟩,⟨⟨Z887,(R (R Z4788 u8 8) u72 72),Z887,Z887⟩,⟨Z1550,Z6454,Z1550,Z1550⟩,⟨Z2444,Z7056,Z2444,Z2444⟩,⟨(R u56 Z3275 56),Z7646,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨Z181,Z3615,Z181,Z181⟩,⟨Z1095,Z5125,Z1095,Z1095⟩,⟨Z1813,(R (R Z6754 u10 10) u74 74),Z1813,Z1813⟩,⟨Z2682,(R (R (R Z7194 u10 10) u74 74) u104 104),Z2682,Z2682⟩⟩,⟨⟨Z618,Z3874,Z618,Z618⟩,⟨Z1254,(R Z5776 u36 36),Z1254,Z1254⟩,⟨(R u44 Z2129 44),(R Z6862 u104 104),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u57 Z2923 57),Z7308,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z761,Z4613,Z761,Z761⟩,⟨(R u85 Z1475 85),(R (R Z6174 u10 10) u74 74),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2361,Z6976,Z2361,Z2361⟩,⟨(R u121 Z3137 121),(R Z7464 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z927,(R (R (R Z4816 u8 8) u36 36) u72 72),Z927,Z927⟩,⟨(R u91 Z1590 91),Z6548,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7083,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3309,Z7678,Z3309,Z3309⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3315 u120 120),Z7693,(R u1 Z8 1)⟩,⟨Z932,(R (R Z4838 u8 8) u72 72),Z932,Z932⟩,⟨(R u91 Z1598 91),(R Z6572 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2490 57),Z7089,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z189 u72 72),Z3632,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u54 Z1111 54),(R Z5150 u36 36),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z1848,(R (R Z6760 u10 10) u74 74),Z1848,Z1848⟩,⟨Z2693,(R (R Z7201 u10 10) u74 74),Z2693,Z2693⟩⟩,⟨⟨Z643,Z3880,Z643,Z643⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5799,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6874,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2933 121),Z7318,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z771,Z4664,Z771,Z771⟩,⟨(R u85 Z1487 85),(R (R Z6194 u10 10) u74 74),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2368,Z6983,Z2368,Z2368⟩,⟨(R u121 Z3150 121),Z7477,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3380,(R Z7746 u104 104),(R u65 Z32 65)⟩,⟨Z989,(R (R Z4869 u8 8) u72 72),Z989,Z989⟩,⟨Z1643,Z6684,Z1643,Z1643⟩,⟨Z2570,Z7126,Z2570,Z2570⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3689,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1148,Z5354,Z1148,Z1148⟩,⟨(R u101 Z1891 101),Z6784,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 (R u54 Z2755 54) 56),(R (R Z7233 u10 10) u74 74),(R u56 (R u54 Z2755 54) 56),(R u56 (R u54 Z2755 54) 56)⟩⟩,⟨⟨Z680,(R (R (R Z4012 u8 8) u36 36) u72 72),Z680,Z680⟩,⟨(R u27 Z1363 27),Z5974,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2224 44),Z6900,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2949 57),Z7365,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4740 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1519,(R (R Z6226 u10 10) u74 74),Z1519,Z1519⟩,⟨Z2389,(R Z7010 u104 104),Z2389,Z2389⟩,⟨Z3203,Z7518,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z88,Z3475,Z7785,Z88⟩,⟨Z1026,Z4957,Z1026,Z1026⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6721,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2621,(R Z7150 u104 104),Z2621,Z2621⟩⟩,⟨⟨(R u65 Z450 65),Z3754,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1187 85),Z5491,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1961 37),Z6819,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2832,(R (R Z7253 u10 10) u74 74),Z2832,Z2832⟩⟩,⟨⟨Z717,Z4164,Z717,Z717⟩,⟨(R u91 Z1391 91),Z6030,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2281 37),Z6921,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2998,Z7405,Z2998,Z2998⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4769 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1539,Z6332,Z1539,Z1539⟩,⟨Z2433,(R (R Z7041 u10 10) u74 74),Z2433,Z2433⟩,⟨Z3252,(R Z7545 u104 104),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3574,(R Z7817 u104 104),(R u65 Z129 65)⟩,⟨(R u85 Z1069 85),Z5033,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1761,(R Z6740 u104 104),Z1761,Z1761⟩,⟨Z2651,(R (R (R Z7180 u10 10) u74 74) u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u44 Z574 44),Z3835,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1222 u8 8),(R Z5711 u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u57 Z2070 57),Z6846,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u56 Z2869 56),(R (R Z7281 u10 10) u74 74),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z744,Z4468,Z744,Z744⟩,⟨(R u91 Z1424 91),Z6112,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2339,Z6948,Z2339,Z2339⟩,⟨Z3100,Z7442,Z3100,Z3100⟩⟩,⟨⟨Z908,(R (R Z4800 u8 8) u72 72),Z908,Z908⟩,⟨(R u27 Z1559 27),Z6469,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2449,Z7068,Z2449,Z2449⟩,⟨(R u56 Z3282 56),Z7654,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3322,Z7701,(R u1 Z15 1)⟩,⟨Z936,(R (R Z4846 u8 8) u72 72),Z936,Z936⟩,⟨Z1620,(R Z6608 u104 104),Z1620,Z1620⟩,⟨(R u121 Z2523 121),Z7094,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z193 u72 72),Z3639,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u54 Z1115 54),Z5201,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6767,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2698 u120 120),(R (R Z7206 u10 10) u74 74),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z656,Z3884,Z656,Z656⟩,⟨Z1307,Z5820,Z1307,Z1307⟩,⟨Z2170,Z6883,Z2170,Z2170⟩,⟨(R u121 Z2937 121),(R Z7335 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z775,Z4684,Z775,Z775⟩,⟨Z1500,(R (R (R Z6202 u10 10) u74 74) u104 104),Z1500,Z1500⟩,⟨Z2373,Z6992,Z2373,Z2373⟩,⟨(R u54 Z3172 54),Z7484,(R u54 Z3172 54),(R u54 Z3172 54)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3386,Z7759,(R u1 Z36 1)⟩,⟨Z1003,(R (R Z4880 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1648,Z6695,Z1648,Z1648⟩,⟨Z2582,Z7132,Z2582,Z2582⟩⟩,⟨⟨(R Z322 u8 8),Z3696,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1170 u21 21),Z5383,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1896 101),Z6789,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 (R u54 Z2764 54) 56),(R (R Z7238 u10 10) u74 74),(R u56 (R u54 Z2764 54) 56),(R u56 (R u54 Z2764 54) 56)⟩⟩,⟨⟨Z687,(R (R Z4028 u8 8) u72 72),Z687,Z687⟩,⟨(R u91 Z1378 91),Z5990,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2230 44),(R (R Z6905 u10 10) u74 74),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2953 57),(R Z7372 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z806,(R (R Z4744 u8 8) u72 72),Z806,Z806⟩,⟨Z1526,Z6238,Z1526,Z1526⟩,⟨Z2403,Z7023,Z2403,Z2403⟩,⟨(R Z3210 u118 118),Z7526,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3508,Z7792,(R u1 Z92 1)⟩,⟨Z1030,Z4984,Z1030,Z1030⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6726,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2630,Z7163,Z2630,Z2630⟩⟩,⟨⟨(R u27 Z531 27),Z3784,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1193,(R Z5511 u36 36),Z1193,Z1193⟩,⟨(R u37 Z1971 37),Z6824,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2853 u120 120),(R (R Z7259 u10 10) u74 74),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z721,Z4252,Z721,Z721⟩,⟨(R u27 Z1395 27),Z6048,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2291 37),Z6927,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7424,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u1 Z840 1),(R (R Z4777 u8 8) u72 72),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1543,(R Z6370 u104 104),Z1543,Z1543⟩,⟨Z2437,(R (R (R Z7045 u10 10) u74 74) u104 104),Z2437,Z2437⟩,⟨Z3263,Z7563,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3589,Z7838,(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1075 85),Z5095,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R Z1786 u36 36),Z6746,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u56 Z2660 56),(R (R Z7186 u10 10) u74 74),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨Z608,Z3859,Z608,Z608⟩,⟨Z1238,Z5741,Z1238,Z1238⟩,⟨(R u121 Z2100 121),Z6852,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 (R u54 Z2873 54) 56),(R (R Z7289 u10 10) u74 74),(R u56 (R u54 Z2873 54) 56),(R u56 (R u54 Z2873 54) 56)⟩⟩,⟨⟨Z753,Z4544,Z753,Z753⟩,⟨(R u91 Z1428 91),Z6130,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2348,Z6953,Z2348,Z2348⟩,⟨Z3105,Z7451,Z3105,Z3105⟩⟩,⟨⟨Z918,(R (R Z4804 u8 8) u72 72),Z918,Z918⟩,⟨(R u27 Z1570 27),Z6514,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u44 Z2453 44),Z7073,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3294,(R Z7662 u104 104),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,Z7735,(R u65 Z19 65)⟩,⟨(R u91 Z967 91),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1630,(R Z6616 u104 104),Z1630,Z1630⟩,⟨Z2541,(R Z7110 u104 104),Z2541,Z2541⟩⟩,⟨⟨Z247,Z3645,Z247,Z247⟩,⟨(R u85 Z1126 85),Z5219,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1879 37),(R Z6771 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u54 (R u37 Z2706 37) 54),(R (R Z7211 u10 10) u74 74),(R u54 (R u37 Z2706 37) 54),(R u54 (R u37 Z2706 37) 54)⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z3984 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1331 u10 10),Z5956,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2207,Z6889,Z2207,Z2207⟩,⟨(R u121 Z2941 121),Z7347,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z780,Z4704,Z780,Z780⟩,⟨Z1505,(R (R Z6212 u10 10) u74 74),Z1505,Z1505⟩,⟨Z2377,Z6999,Z2377,Z2377⟩,⟨(R u54 Z3178 54),Z7503,(R u54 Z3178 54),(R u54 Z3178 54)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3443,Z7768,(R u1 Z42 1)⟩,⟨Z1012,(R (R Z4887 u8 8) u72 72),Z1012,Z1012⟩,⟨Z1652,Z6712,Z1652,Z1652⟩,⟨(R Z2589 u118 118),(R Z7137 u104 104),(R Z2589 u118 118),(R Z2589 u118 118)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3729,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1177 85),Z5400,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6796,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u54 (R Z2778 u38 38) 54),(R (R Z7243 u10 10) u74 74),(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩⟩,⟨⟨Z700,(R (R Z4048 u8 8) u72 72),Z700,Z700⟩,⟨(R u91 Z1382 91),(R Z5997 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2239 44),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2975 121),Z7388,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z813,(R (R Z4753 u8 8) u72 72),Z813,Z813⟩,⟨Z1530,Z6270,Z1530,Z1530⟩,⟨Z2414,Z7029,Z2414,Z2414⟩,⟨Z3236,Z7533,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3539,(R Z7804 u104 104),(R u1 Z104 1)⟩,⟨Z1034,(R Z5013 u36 36),Z1034,Z1034⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6731 u10 10) u74 74),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2641,Z7169,Z2641,Z2641⟩⟩,⟨⟨(R u91 Z548 91),Z3811,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1202,(R Z5546 u36 36),Z1202,Z1202⟩,⟨(R u101 Z1995 101),Z6830,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2857 u120 120),(R (R Z7264 u10 10) u74 74),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z726,Z4324,Z726,Z726⟩,⟨(R u27 Z1399 27),Z6082,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2311 101),Z6936,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7429,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4783 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1547,Z6384,Z1547,Z1547⟩,⟨(R u44 Z2441 44),(R (R Z7051 u10 10) u74 74),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3270,Z7641,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3603,Z7851,(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5113,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1799,(R (R Z6750 u10 10) u74 74),Z1799,Z1799⟩,⟨Z2676,(R (R Z7191 u10 10) u74 74),Z2676,Z2676⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3866,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5766 u36 36),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2117,(R Z6858 u104 104),Z2117,Z2117⟩,⟨(R u56 Z2879 56),(R Z7299 u104 104),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z758,Z4592,Z758,Z758⟩,⟨Z1447,Z6152,Z1447,Z1447⟩,⟨(R Z2354 u38 38),Z6972,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z3118 57),Z7459,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z923,(R (R Z4810 u8 8) u72 72),Z923,Z923⟩,⟨(R u91 Z1584 91),Z6536,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2465,Z7078,Z2465,Z2465⟩,⟨Z3302,Z7674,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,Z7740,(R u65 Z25 65)⟩,⟨(R u91 Z979 91),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1635,(R Z6628 u104 104),Z1635,Z1635⟩,⟨Z2557,Z7116,Z2557,Z2557⟩⟩,⟨⟨(R Z272 u38 38),Z3663,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1133,(R Z5274 u36 36),Z1133,Z1133⟩,⟨(R u37 Z1887 37),Z6777,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7228 u10 10) u74 74),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z673,(R (R Z3996 u8 8) u72 72),Z673,Z673⟩,⟨Z1355,(R (R Z5964 u10 10) u74 74),Z1355,Z1355⟩,⟨(R Z2219 u108 108),Z6895,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2945 121),Z7358,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z790,(R (R Z4735 u8 8) u72 72),Z790,Z790⟩,⟨Z1512,(R (R Z6218 u10 10) u74 74),Z1512,Z1512⟩,⟨Z2381,Z7004,Z2381,Z2381⟩,⟨Z3194,Z7510,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3469,(R Z7774 u104 104),(R u65 Z65 65)⟩,⟨Z1018,(R (R Z4901 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1656,Z6716,Z1656,Z1656⟩,⟨(R Z2593 u118 118),Z7143,(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨(R Z352 u69 69),Z3746,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1182,(R Z5466 u36 36),Z1182,Z1182⟩,⟨(R (R Z1957 u104 104) u118 118),Z6801,(R (R Z1957 u104 104) u118 118),(R (R Z1957 u104 104) u118 118)⟩,⟨(R u56 Z2811 56),(R (R Z7248 u10 10) u74 74),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z707,Z4112,Z707,Z707⟩,⟨(R u91 Z1387 91),Z6008,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z6915 u10 10) u74 74),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2979 121),Z7400,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z822,(R (R Z4761 u8 8) u72 72),Z822,Z822⟩,⟨Z1535,(R Z6317 u104 104),Z1535,Z1535⟩,⟨Z2429,Z7036,Z2429,Z2429⟩,⟨Z3245,(R Z7540 u104 104),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3563,(R Z7810 u104 104),(R u65 Z118 65)⟩,⟨Z1038,Z5021,Z1038,Z1038⟩,⟨Z1755,Z6736,Z1755,Z1755⟩,⟨Z2646,(R (R Z7176 u10 10) u74 74),Z2646,Z2646⟩⟩,⟨⟨(R u91 Z557 91),Z3824,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u56 Z1210 56),Z5641,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 Z1999 101),Z6839,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 (R u54 Z2862 54) 56),(R (R (R Z7270 u10 10) u74 74) u104 104),(R u56 (R u54 Z2862 54) 56),(R u56 (R u54 Z2862 54) 56)⟩⟩,⟨⟨Z733,Z4436,Z733,Z733⟩,⟨(R u27 Z1403 27),Z6096,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2320 101),Z6942,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3089,Z7434,Z3089,Z3089⟩⟩,⟨⟨Z896,(R (R (R Z4789 u8 8) u36 36) u72 72),Z896,Z896⟩,⟨Z1552,Z6457,Z1552,Z1552⟩,⟨Z2445,Z7057,Z2445,Z2445⟩,⟨Z3276,Z7647,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z182,Z3616,Z182,Z182⟩,⟨Z1107,Z5127,Z1107,Z1107⟩,⟨Z1814,(R (R Z6755 u10 10) u74 74),Z1814,Z1814⟩,⟨Z2683,(R (R Z7196 u10 10) u74 74),Z2683,Z2683⟩⟩,⟨⟨Z621,Z3875,Z621,Z621⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5780 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2148,Z6869,Z2148,Z2148⟩,⟨(R u57 Z2929 57),Z7310,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z764,Z4616,Z764,Z764⟩,⟨Z1477,(R (R Z6178 u10 10) u74 74),Z1477,Z1477⟩,⟨Z2362,Z6977,Z2362,Z2362⟩,⟨(R u121 Z3138 121),(R Z7466 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z928,(R (R Z4826 u8 8) u72 72),Z928,Z928⟩,⟨(R u91 Z1591 91),Z6553,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7084,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨(R Z3311 u120 120),Z7680,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34235 ok34235)
