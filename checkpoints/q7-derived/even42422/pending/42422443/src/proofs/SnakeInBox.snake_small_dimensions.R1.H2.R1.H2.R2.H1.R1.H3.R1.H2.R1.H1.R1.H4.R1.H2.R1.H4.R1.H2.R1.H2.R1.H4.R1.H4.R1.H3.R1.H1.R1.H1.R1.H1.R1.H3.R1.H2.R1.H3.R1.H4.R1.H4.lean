import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s24883 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1026943873429831776) (lf 155655) (lf 155655)) (node (lf 1515699) (lf 1153057308252569680) (lf 1515699) (lf 1515699)) (node (lf 9298167940976408625308) (lf 7674728328156437577760) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70927023726687)) (node (node (lf 1204243) (lf 1035937877941076026) (lf 1204243) (lf 1204243)) (node (lf 4228243487) (lf 1071931485487185928) (lf 4228243487) (lf 4228243487)) (node (lf 8634112179769926238370) (lf 8781641061171104284708) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195163)) (node (node (lf 4093878299) (lf 936826793187762190) (lf 4093878299) (lf 4093878299)) (node (lf 1794243) (lf 7231862345302922264590) (lf 1794243) (lf 1794243)) (node (lf 1126030764565946594) (lf 8191345264005464424508) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3342673)) (node (node (lf 2751766563) (lf 114354578415658) (lf 2751766563) (lf 2751766563)) (node (lf 6376054855) (lf 7305631313796454940698) (lf 6376054855) (lf 6376054855)) (node (lf 16712114405) (lf 8781695135152958406748) (lf 16712114405) (lf 16712114405)) (lf 1008913529384468508))) (node (node (node (lf 1597587) (lf 900805697581842456) (lf 1597587) (lf 1597587)) (node (lf 4362543145) (lf 7674485120582419595272) (lf 4362543145) (lf 4362543145)) (node (lf 140202699579551) (lf 8781587015776552484896) (lf 140202699579551) (lf 140202699579551)) (lf 70927023808577)) (node (node (lf 1243039680132513810) (lf 1144050658216755320) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 1859779) (lf 8781532959386884407304) (lf 1859779) (lf 1859779)) (node (lf 134706081079461) (lf 1153024867290284074) (lf 134706081079461) (lf 134706081079461)) (lf 3195179)) (node (node (lf 120957017759898) (lf 846775146571595802) (lf 120957017759898) (lf 120957017759898)) (node (lf 5436465167) (lf 1071934784022069262) (lf 5436465167) (lf 5436465167)) (node (lf 13503516619794991923246) (lf 8191291225207982391364) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3375461)) (node (node (lf 2751782947) (lf 891816085010481203) (lf 2751782947) (lf 2751782947)) (node (lf 8120885273) (lf 8707709964190497603610) (lf 8120885273) (lf 8120885273)) (lf 2023639) (lf 136352529055784))) (node (node (node (lf 13355835527) (lf 9150548914451132366872) (lf 13355835527) (lf 13355835527)) (node (lf 9224227824150620029082) (lf 9445426594857286320136) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332689952801) (lf 882795691481841700) (lf 53332689952801) (lf 53332689952801)) (lf 17249050849)) (node (node (lf 270361) (lf 1112467182413004808) (lf 270361) (lf 270361)) (node (lf 127007486189767) (lf 8781641045777941495816) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608643271) (lf 1062963868517138474) (lf 128108608643271) (lf 128108608643271)) (lf 3391803)) (node (node (lf 87421577519247) (lf 1112497970349654048) (lf 87421577519247) (lf 87421577519247)) (node (lf 16040714383) (lf 9445615749340171108366) (lf 16040714383) (lf 16040714383)) (node (lf 17248919761) (lf 8560226107782356140102) (lf 17248919761) (lf 17248919761)) (lf 3449251)) (node (node (lf 352293) (lf 1153024867290284083) (lf 352293) (lf 352293)) (node (lf 14832853203) (lf 9445804907121590779930) (lf 14832853203) (lf 14832853203)) (lf 16980599003) (lf 1144021519816441908))) (node (node (node (lf 43432789794823) (lf 9150620974244193681436) (lf 43432789794823) (lf 43432789794823)) (node (lf 8389107765) (lf 7305649318299359805448) (lf 8389107765) (lf 8389107765)) (node (lf 141302345474257) (lf 8117450188125295378468) (lf 141302345474257) (lf 141302345474257)) (lf 3195149)) (node (node (lf 10404369013426501156891) (lf 999873890375589896) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 936859236700815496) (lf 8559982882616152113166) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1621361843598295080) (lf 8191237177614407335996) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3162439)) (node (node (lf 10625756967207516225564) (lf 1112496871106445348) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 14430134419) (lf 8707854072781503954958) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 8560280156475442823248) (lf 2023603) (lf 2023603)) (lf 954870333587488792)) (node (node (lf 483379) (lf 1153030368271532102) (lf 483379) (lf 483379)) (node (lf 123709890978005) (lf 990879885126090784) (lf 123709890978005) (lf 123709890978005)) (lf 139105067180253) (lf 116561655914580)))) (node (node (node (node (lf 1161964990027153414) (lf 1135030264486920288) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 2023609) (lf 1071978764487606323) (lf 2023609) (lf 2023609)) (node (lf 69825498701855) (lf 8707745996286051516448) (lf 69825498701855) (lf 69825498701855)) (lf 140204578824415)) (node (node (lf 14161240211) (lf 136352864600128) (lf 14161240211) (lf 14161240211)) (node (lf 17114325151) (lf 8117414143935113560072) (lf 17114325151) (lf 17114325151)) (node (lf 57731139018789) (lf 9445732855025110859812) (lf 57731139018789) (lf 57731139018789)) (lf 3490079)) (node (node (lf 6241394717) (lf 990890333842407438) (lf 6241394717) (lf 6241394717)) (node (lf 1925259) (lf 8191093037137563779086) (lf 1925259) (lf 1925259)) (node (lf 8389501029) (lf 8560289152679581302844) (lf 8389501029) (lf 8389501029)) (lf 3277145)) (node (node (lf 6778331173) (lf 120952453488682) (lf 6778331173) (lf 6778331173)) (node (lf 122609976631495) (lf 8781370839695903424538) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549845) (lf 8781695136252470034526) (lf 16980549845) (lf 16980549845)) (lf 1144021518205829148))) (node (node (node (lf 13221568645) (lf 810731499300388888) (lf 13221568645) (lf 13221568645)) (node (lf 12416622745) (lf 8707502788712033533960) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161129118) (lf 8707854082677108604960) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926889394241)) (node (node (lf 5838725143) (lf 9150593984532266614870) (lf 5838725143) (lf 5838725143)) (node (lf 178127595151426) (lf 8707754990291166740488) (lf 178127595151426) (lf 178127595151426)) (node (lf 9003074085041039229092) (lf 1071964470836232234) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408175)) (node (node (lf 52229017165851) (lf 936847139119169562) (lf 52229017165851) (lf 52229017165851)) (node (lf 7449862223) (lf 7674692289463813898254) (lf 7449862223) (lf 7449862223)) (node (lf 17114718439) (lf 9445669822222513602628) (lf 17114718439) (lf 17114718439)) (lf 3457383)) (node (node (lf 6912598055) (lf 990895284127760444) (lf 6912598055) (lf 6912598055)) (node (lf 8120967193) (lf 8117450182627737239578) (lf 8120967193) (lf 8120967193)) (lf 8121032761) (lf 125357412614190))) (node (node (node (lf 1188972293469052934) (lf 9150296715071022415900) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 4362575931) (lf 7231844327605877866504) (lf 4362575931) (lf 4362575931)) (node (lf 6510321697) (lf 1044925280483098660) (lf 6510321697) (lf 6510321697)) (lf 3195139)) (node (node (lf 2214797321) (lf 1112477078017802248) (lf 2214797321) (lf 2214797321)) (node (lf 8486430125394151096454) (lf 9445732839631948070920) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 1044956066809085994) (lf 131407143297191) (lf 131407143297191)) (lf 3350935)) (node (node (lf 122608365592719) (lf 1044933530578911264) (lf 122608365592719) (lf 122608365592719)) (node (lf 184724396580942) (lf 8560181040999756775438) (lf 184724396580942) (lf 184724396580942)) (node (lf 1908945) (lf 8191345269503022563398) (lf 1908945) (lf 1908945)) (lf 3391869)) (node (node (lf 499749) (lf 1112503470323793988) (lf 499749) (lf 499749)) (node (lf 16846151899) (lf 7305649331493499338784) (lf 16846151899) (lf 16846151899)) (lf 16846250171) (lf 1116999922454822970))) (node (node (node (lf 10671480967) (lf 125357748158504) (lf 10671480967) (lf 10671480967)) (node (lf 103916332548252) (lf 8560027915313891016712) (lf 103916332548252) (lf 103916332548252)) (node (lf 1013431976714698912) (lf 8191246171619522560036) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3326221)) (node (node (lf 102815008792731) (lf 1112518859460280328) (lf 102815008792731) (lf 102815008792731)) (node (lf 745551) (lf 720654008523685902) (lf 745551) (lf 745551)) (node (lf 16712016101) (lf 9445615774628938547260) (lf 16712016101) (lf 16712016101)) (lf 3293511)) (node (node (lf 123705863954585) (lf 990890335318802468) (lf 123705863954585) (lf 123705863954585)) (node (lf 761941) (lf 8707863079980758712334) (lf 761941) (lf 761941)) (node (lf 1859763) (lf 8707863116264642429008) (lf 1859763) (lf 1859763)) (lf 1116999920173121560)) (node (node (lf 1532083) (lf 1044949469739221043) (lf 1532083) (lf 1532083)) (node (lf 123709890928845) (lf 1071944679626719264) (lf 123709890928845) (lf 123709890928845)) (lf 141304224653533) (lf 126457260564582)))) (node (node (node (node (lf 1335429) (lf 1144039662764933220) (lf 1335429) (lf 1335429)) (node (lf 1564839) (lf 1071984262649856104) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424664121374) (lf 8117459193125526880288) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445881521099733975230)) (node (node (lf 5704491027) (lf 1035945575461994582) (lf 5704491027) (lf 5704491027)) (node (lf 96718788228421268288241696) (lf 8781496930589865377800) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 128108474425509) (lf 8781713118765142343716) (lf 128108474425509) (lf 128108474425509)) (lf 3277089)) (node (node (lf 761885) (lf 1071934784022142990) (lf 761885) (lf 761885)) (node (lf 15906513101) (lf 846754799298101262) (lf 15906513101) (lf 15906513101)) (node (lf 16980484325) (lf 9445777904215524180028) (lf 16980484325) (lf 16980484325)) (lf 3277149)) (node (node (lf 125906229436579) (lf 127555362160682) (lf 125906229436579) (lf 125906229436579)) (node (lf 1108003719927611542) (lf 8707601877799440515098) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443416757) (lf 9445804950002544263272) (lf 16443416757) (lf 16443416757)) (lf 954870333990141982))) (node (node (node (lf 1006706695) (lf 1008916277895102488) (lf 1006706695) (lf 1006706695)) (node (lf 1531963) (lf 6936669400828223897608) (lf 1531963) (lf 1531963)) (node (lf 6510338141) (lf 8781650066171335786528) (lf 6510338141) (lf 6510338141)) (lf 14167680481138641207360)) (node (node (lf 14429659287) (lf 135798813253640) (lf 14429659287) (lf 14429659287)) (node (lf 7822338331541218279556) (lf 8191291192222633558024) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041038983332) (lf 999907975236206634) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375413)) (node (node (lf 52228882915343) (lf 1071941381091909658) (lf 52228882915343) (lf 52228882915343)) (node (lf 14966989007) (lf 8707709957593427836942) (lf 14966989007) (lf 14966989007)) (node (lf 1958125) (lf 8560289157077627813956) (lf 1958125) (lf 1958125)) (lf 3309933)) (node (node (lf 57727112224777) (lf 1112511166368432188) (lf 57727112224777) (lf 57727112224777)) (node (lf 1549304248956256280) (lf 8191291202118238208026) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 1153058410315284664) (lf 878304193998700596))) (node (node (node (lf 145138219417609) (lf 1116978477548240924) (lf 145138219417609) (lf 145138219417609)) (node (lf 68723570860085) (lf 8191075019440519381000) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838161) (lf 7305757420083579682852) (lf 8657838161) (lf 8657838161)) (lf 3547567)) (node (node (lf 828750302635278472) (lf 135798813179912) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 128106595147973) (lf 9445795890026731372552) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870067985174806694) (lf 1062971565098647594) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522881)) (node (node (lf 8191210140627843104910) (lf 1071944679626792992) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 22549364817) (lf 8117504219226196017166) (lf 22549364817) (lf 22549364817)) (node (lf 2023669) (lf 8707863110767084290118) (lf 2023669) (lf 2023669)) (lf 3383707)) (node (node (lf 61026049810447) (lf 1071964470836232243) (lf 61026049810447) (lf 61026049810447)) (node (lf 1810525) (lf 8560027928508030550048) (lf 1810525) (lf 1810525)) (lf 70926889607277) (lf 116561319460928))) (node (node (node (lf 1171593) (lf 1144050653250650152) (lf 1171593) (lf 1171593)) (node (lf 1135011022429913244) (lf 846751500763217928) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 6913040483) (lf 8117504231320823922724) (lf 6913040483) (lf 6913040483)) (lf 3260687)) (node (node (lf 8043618172539944263818) (lf 1153057303420731400) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1695949) (lf 8117288046444081840142) (lf 1695949) (lf 1695949)) (node (lf 1925227) (lf 8781541995173441486908) (lf 1925227) (lf 1925227)) (lf 3244363)) (node (node (lf 15100813469) (lf 1112518861339328548) (lf 15100813469) (lf 15100813469)) (node (lf 134705007206597) (lf 9445777878926756741134) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131109) (lf 8781695128555888640080) (lf 8121131109) (lf 8121131109)) (lf 107212853018652)) (node (node (lf 93091568025198314593337380) (lf 1062963873282097232) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709890863261) (lf 7674692299359418548256) (lf 123709890863261) (lf 123709890863261)) (lf 139104664527037) (lf 963886881576763476)))) (node (node (node (node (lf 1597575) (lf 1135043458626453624) (lf 1597575) (lf 1597575)) (node (lf 9076653869361316282518) (lf 6051171642093026263048) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025162911) (lf 8117504229121800667168) (lf 123710025162911) (lf 123710025162911)) (lf 70927023841401)) (node (node (lf 5704687645) (lf 1035953272043389028) (lf 5704687645) (lf 5704687645)) (node (lf 581699) (lf 8117450172732132589576) (lf 581699) (lf 581699)) (node (lf 130307766132933) (lf 999902477677985834) (lf 130307766132933) (lf 130307766132933)) (lf 3375401)) (node (node (lf 121506840682651) (lf 738675004706947098) (lf 121506840682651) (lf 121506840682651)) (node (lf 1695823) (lf 990869989521440782) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 8560181070686570725444) (lf 1957999) (lf 1957999)) (lf 3277151)) (node (node (lf 1026919682161262724) (lf 130849266098218) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8120885333) (lf 1071941381091835930) (lf 8120885333) (lf 8120885333)) (lf 974935) (lf 13086752808))) (node (node (node (lf 4764852231) (lf 8265096191712208519192) (lf 4764852231) (lf 4764852231)) (node (lf 105016045559963) (lf 8191047997842755108872) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510338129) (lf 8781713116566119088160) (lf 6510338129) (lf 6510338129)) (lf 17249067257)) (node (node (lf 1253401) (lf 135803645329459) (lf 1253401) (lf 1253401)) (node (lf 1630279) (lf 9445669789237164769288) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 1153030364848504874) (lf 57731273252903) (lf 57731273252903)) (lf 3408183)) (node (node (lf 105014166282395) (lf 98417028448288) (lf 105014166282395) (lf 105014166282395)) (node (lf 16040714439) (lf 8191237152325639897102) (lf 16040714439) (lf 16040714439)) (node (lf 1958097) (lf 9445795923012080205892) (lf 1958097) (lf 1958097)) (lf 3391859)) (node (node (lf 3959808043) (lf 1062952874139287612) (lf 3959808043) (lf 3959808043)) (node (lf 8255152219) (lf 8707854079378573721626) (lf 8255152219) (lf 8255152219)) (lf 8389615675) (lf 1008913530995081268))) (node (node (node (lf 1269899) (lf 963880281889751068) (lf 1269899) (lf 1269899)) (node (lf 68723839311925) (lf 9445453616455050592264) (lf 68723839311925) (lf 68723839311925)) (node (lf 123710025212113) (lf 8560136017098110894116) (lf 123710025212113) (lf 123710025212113)) (lf 3227913)) (node (node (lf 32437673631771) (lf 936823494652878856) (lf 32437673631771) (lf 32437673631771)) (node (lf 128107132035269) (lf 7231817309306648477710) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500754985) (lf 1153051255569743914) (lf 66527500754985) (lf 66527500754985)) (lf 3227973)) (node (node (lf 53328528793629) (lf 98417296883748) (lf 53328528793629) (lf 53328528793629)) (node (lf 1843409) (lf 8781587005880947834894) (lf 1843409) (lf 1843409)) (node (lf 2007219) (lf 8781713137456840015942) (lf 2007219) (lf 2007219)) (lf 878300893584719896)) (node (node (lf 11142328850567594852390) (lf 936857586157355078) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12839492374438441861204) (lf 846764694902751264) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 68726792364093) (lf 126456924258368))) (node (node (node (lf 14027071625) (lf 136352864600110) (lf 14027071625) (lf 14027071625)) (node (lf 4362592287) (lf 990866690986557448) (lf 4362592287) (lf 4362592287)) (node (lf 15369789603) (lf 8781587017975575740452) (lf 15369789603) (lf 15369789603)) (lf 3195157)) (node (node (lf 2214830107) (lf 78068748468238) (lf 2214830107) (lf 2214830107)) (node (lf 1695939) (lf 8781370833098833657870) (lf 1695939) (lf 1695939)) (node (lf 15906726115) (lf 8560226102284798001212) (lf 15906726115) (lf 15906726115)) (lf 3178833)) (node (node (lf 87650737709102135901454371) (lf 103358119960618) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 134154714497220) (lf 6051252716781923729434) (lf 134154714497220) (lf 134154714497220)) (node (lf 8389566517) (lf 8707863122861712195676) (lf 8389566517) (lf 8389566517)) (lf 109961632899100)) (node (node (lf 1098981675520925874) (lf 1071971072536854608) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8265136760400524181660) (lf 8707709967489032486944) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9445872513900345131196) (lf 1144030866671910996))))) (node (node (node (node (node (lf 286727) (lf 1035951072684589152) (lf 286727) (lf 286727)) (node (lf 1564857) (lf 999920075568562268) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 8117450185926272122912) (lf 1826911) (lf 1826911)) (lf 115457138711704186634616894)) (node (node (lf 188435) (lf 1117002671233892410) (lf 188435) (lf 188435)) (node (lf 8523341855) (lf 1152996279987814408) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 8560289139485441769508) (lf 1876069) (lf 1876069)) (lf 3277083)) (node (node (lf 6241361947) (lf 936847138313863182) (lf 6241361947) (lf 6241361947)) (node (lf 1925315) (lf 7305649321597894688782) (lf 1925315) (lf 1925315)) (node (lf 1941613) (lf 8560280145480326545468) (lf 1941613) (lf 1941613)) (lf 3424599)) (node (node (lf 3557072931) (lf 114361222430762) (lf 3557072931) (lf 3557072931)) (node (lf 5839052823) (lf 7674566195271317061658) (lf 5839052823) (lf 5839052823)) (node (lf 16712114389) (lf 8781713149551467921500) (lf 16712114389) (lf 16712114389)) (lf 1026927927893983260))) (node (node (node (lf 1597603) (lf 8264843990133075312664) (lf 1597603) (lf 1597603)) (node (lf 8120705081) (lf 8117206978352254140424) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918371161194702) (lf 9445669802431304302624) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023611969)) (node (node (lf 1243039680132513816) (lf 8265105231896812109908) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 1613893) (lf 9445615746041636225032) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 936856480001851434) (lf 130307497435301) (lf 130307497435301)) (lf 3244331)) (node (node (lf 120958896832669) (lf 882803943590625306) (lf 120958896832669) (lf 120958896832669)) (node (lf 6375989319) (lf 1152999578522697742) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538449985582) (lf 8560226106682844512324) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3391845)) (node (node (lf 3154452519) (lf 936852088599216188) (lf 3154452519) (lf 3154452519)) (node (lf 8120967253) (lf 8781496940485470027802) (lf 8120967253) (lf 8120967253)) (lf 2039929) (lf 138551552344104))) (node (node (node (lf 13355901063) (lf 9150593950447406153752) (lf 13355901063) (lf 13355901063)) (node (lf 1126004372998078618) (lf 6051252706886319079432) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329633) (lf 891802890870800420) (lf 70925010329633) (lf 70925010329633)) (lf 17249018081)) (node (node (lf 3825410057) (lf 693629112828510216) (lf 3825410057) (lf 3825410057)) (node (lf 127008023060679) (lf 9445723832432693313544) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777095) (lf 1071971067906097194) (lf 131407277777095) (lf 131407277777095)) (lf 3440955)) (node (node (lf 105014032031887) (lf 936836688792412192) (lf 105014032031887) (lf 105014032031887)) (node (lf 8781650092566125265038) (lf 7674737325460087685134) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2105581) (lf 8707800060372300988486) (lf 2105581) (lf 2105581)) (lf 3539321)) (node (node (lf 7315218469) (lf 1153024870713393212) (lf 7315218469) (lf 7315218469)) (node (lf 16846135515) (lf 738678302637850656) (lf 16846135515) (lf 16846135515)) (lf 16980598971) (lf 107214866481210))) (node (node (node (lf 1216014782356905990) (lf 9372062967922403770396) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 103916399665309) (lf 7674584199774221926408) (lf 103916399665309) (lf 103916399665309)) (node (lf 123709890896033) (lf 8560172045895129923620) (lf 123709890896033) (lf 123709890896033)) (lf 3244301)) (node (node (lf 10404369013426366930962) (lf 1112511162878771208) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8560226109437932765320) (lf 8707556835206096961550) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257893) (lf 8560172059089269456956) (lf 15638257893) (lf 15638257893)) (lf 3211591)) (node (node (lf 10625756967207516225560) (lf 936838887815667748) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8043744303020015894674) (lf 8781641049076476379150) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056403) (lf 8707854109065387671632) (lf 2056403) (lf 2056403)) (lf 963877532842246168)) (node (node (lf 417827) (lf 1153057307581481030) (lf 417827) (lf 417827)) (node (lf 139103053766869) (lf 999887084515049504) (lf 139103053766869) (lf 139103053766869)) (lf 139105067180221) (lf 117661167542358)))) (node (node (node (node (lf 1106053) (lf 1144037463741677664) (lf 1106053) (lf 1106053)) (node (lf 1564851) (lf 1062977062656868403) (lf 1564851) (lf 1564851)) (node (lf 69825364451359) (lf 8781532972581023940640) (lf 69825364451359) (lf 69825364451359)) (lf 140203773386943)) (node (node (lf 945853788618670227) (lf 1144037459110920256) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 70922862567457) (lf 8191201120230085984264) (lf 70922862567457) (lf 70922862567457)) (node (lf 59930162274341) (lf 8707908128071660404772) (lf 59930162274341) (lf 59930162274341)) (lf 3178785)) (node (node (lf 4093911069) (lf 999897533097164814) (lf 4093911069) (lf 4093911069)) (node (lf 8634058124478226382986) (lf 8560027918612425900046) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1639378441399517284) (lf 8707863105269526151228) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178845)) (node (node (lf 55528894308389) (lf 120958292295722) (lf 55528894308389) (lf 55528894308389)) (node (lf 122609976533143) (lf 6936714446720102334490) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549813) (lf 8781713150650979549278) (lf 16980549813) (lf 16980549813)) (lf 878300893987373086))) (node (node (node (lf 13221798021) (lf 109961363652632) (lf 13221798021) (lf 13221798021)) (node (lf 16711622837) (lf 8781289765007005958152) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918370892693662) (lf 8781641058972081029152) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926620958785)) (node (node (lf 10268893331) (lf 9150621011627589025888) (lf 10268893331) (lf 10268893331)) (node (lf 125908377215173) (lf 8781541966586139164680) (lf 125908377215173) (lf 125908377215173)) (node (lf 8707908163813707907236) (lf 1153029265336860714) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440943)) (node (node (lf 18144022421519) (lf 1112503467505221658) (lf 18144022421519) (lf 18144022421519)) (node (lf 6375989263) (lf 8117414147233648443406) (lf 6375989263) (lf 6375989263)) (node (lf 17114718415) (lf 8560280149878373056580) (lf 17114718415) (lf 17114718415)) (lf 3539303)) (node (node (lf 15503515811) (lf 999902477677985843) (lf 15503515811) (lf 15503515811)) (node (lf 1549291054145634328) (lf 7674737332057157451802) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 113643749955258445950943288) (lf 136347495456814))) (node (node (node (lf 145137145552902) (lf 9297870667660967264284) (lf 145137145552902) (lf 145137145552902)) (node (lf 35738222026781) (lf 7305631303900850290696) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010313297) (lf 1062939679261016100) (lf 70925010313297) (lf 70925010313297)) (lf 3227907)) (node (node (lf 87971199107208) (lf 806234502379896840) (lf 87971199107208) (lf 87971199107208)) (node (lf 8486466154191170060422) (lf 8707908112678497615880) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394310) (lf 1062970465587003434) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375425)) (node (node (lf 7010483411371519295630) (lf 1044923082466983968) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 22549241934) (lf 8707754993589701623822) (lf 22549241934) (lf 22549241934)) (node (lf 2105553) (lf 8707854103567829532742) (lf 2105553) (lf 2105553)) (lf 3416479)) (node (node (lf 892965) (lf 990899682174271556) (lf 892965) (lf 892965)) (node (lf 14967070875) (lf 7674584212968361459744) (lf 14967070875) (lf 14967070875)) (lf 16846119099) (lf 1135014320964337722))) (node (node (node (lf 13892837519) (lf 126457259802664) (lf 13892837519) (lf 13892837519)) (node (lf 138551150198964) (lf 8707601867903835865096) (lf 138551150198964) (lf 138551150198964)) (node (lf 9445746397716005126304) (lf 8560181053094384680996) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3162383)) (node (node (lf 102815008776339) (lf 1071931485487259656) (lf 102815008776339) (lf 102815008776339)) (node (lf 876623) (lf 7231844330904412749838) (lf 876623) (lf 876623)) (node (lf 15638241481) (lf 7674737350748855124028) (lf 15638241481) (lf 15638241481)) (lf 3342663)) (node (node (lf 15100813471) (lf 1044933530847346724) (lf 15100813471) (lf 15100813471)) (node (lf 696389) (lf 8781650056275731136526) (lf 696389) (lf 696389)) (node (lf 1728691) (lf 8781650092559614853200) (lf 1728691) (lf 1728691)) (lf 1135014318682636312)) (node (node (lf 1466531) (lf 1044949474772582480) (lf 1466531) (lf 1466531)) (node (lf 139103322218709) (lf 1153009474127347744) (lf 139103322218709) (lf 139103322218709)) (lf 141304224653501) (lf 136352865214584)))) (node (node (node (node (lf 1597573) (lf 1117019164512288870) (lf 1597573) (lf 1597573)) (node (lf 1564823) (lf 1071986461069115443) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424395685918) (lf 8707755003485306273824) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 9445881518900173848766)) (node (node (lf 3557007385) (lf 1035951073020133472) (lf 3557007385) (lf 3557007385)) (node (lf 11806492703664705601568) (lf 9445579717244617195528) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 130307497681093) (lf 882808885621522474) (lf 130307497681093) (lf 130307497681093)) (lf 3326241)) (node (node (lf 6241624093) (lf 1153019920428040206) (lf 6241624093) (lf 6241624093)) (node (lf 14832738501) (lf 882783596853936142) (lf 14832738501) (lf 14832738501)) (node (lf 15906676941) (lf 9445795918614033694780) (lf 15906676941) (lf 15906676941)) (lf 3342685)) (node (node (lf 98967120789636) (lf 127551335628842) (lf 98967120789636) (lf 98967120789636)) (node (lf 1108007568553853078) (lf 8781388854094412939290) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 991351) (lf 9445804952201567518828) (lf 991351) (lf 991351)) (lf 1116999920575774750))) (node (node (node (lf 2617319431) (lf 1035937875659374616) (lf 2617319431) (lf 2617319431)) (node (lf 33539064422427) (lf 7305604282303086018568) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690051153) (lf 9445732852826087604256) (lf 53332690051153) (lf 53332690051153)) (lf 141304359002361)) (node (node (lf 10671546515) (lf 135800692301860) (lf 10671546515) (lf 10671546515)) (node (lf 8412634141899923931268) (lf 8560226073697495678984) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1044943972181000234) (lf 1892455) (lf 1892455)) (lf 3391797)) (node (node (lf 86441664369572614550798358) (lf 1153006175592538138) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16040730831) (lf 9445579720543152078862) (lf 16040730831) (lf 16040730831)) (node (lf 1958121) (lf 8781650085962545086532) (lf 1958121) (lf 1958121)) (lf 3285391)) (node (node (lf 10920940896786378440740) (lf 1044938474622779443) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1794139) (lf 8560226083593100328986) (lf 1794139) (lf 1794139)) (lf 1153058410315186360) (lf 107214463828020))) (node (node (node (lf 13490135177) (lf 837755296490569756) (lf 13490135177) (lf 13490135177)) (node (lf 8389107771) (lf 8560009900915381501960) (lf 8389107771) (lf 8389107771)) (node (lf 6510223393) (lf 7674692301558441803812) (lf 6510223393) (lf 6510223393)) (lf 3383707)) (node (node (lf 101165808427144) (lf 846751500763291656) (lf 101165808427144) (lf 101165808427144)) (node (lf 110514274869385) (lf 9445804897225986129928) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 1071978764487606314) (lf 1908841) (lf 1908841)) (lf 3547567)) (node (node (lf 8191210140627843072142) (lf 1071955128343183392) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15101206735) (lf 8191291195521168441358) (lf 15101206735) (lf 15101206735)) (node (lf 2056437) (lf 8781650087062056714310) (lf 2056437) (lf 2056437)) (lf 3539327)) (node (node (lf 61026049777679) (lf 1112519962998456388) (lf 61026049777679) (lf 61026049777679)) (node (lf 51133398294557) (lf 8707601881097975398432) (lf 51133398294557) (lf 51133398294557)) (lf 70926889492573) (lf 117660831105088))) (node (node (node (lf 1319055) (lf 1116994970222805038) (lf 1319055) (lf 1319055)) (node (lf 138551150149788) (lf 882780298319052808) (lf 138551150149788) (lf 138551150149788)) (node (lf 6778806307) (lf 8191291207615796346916) (lf 6778806307) (lf 6778806307)) (lf 3293455)) (node (node (lf 8043618171440365453450) (lf 806229005224329230) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1679555) (lf 8191075022739054264334) (lf 1679555) (lf 1679555)) (node (lf 7449976939) (lf 9445624781828193304636) (lf 7449976939) (lf 7449976939)) (lf 3260747)) (node (node (lf 15100813465) (lf 1071946878650048548) (lf 15100813465) (lf 15100813465)) (node (lf 1098999269653364932) (lf 8781713106670514438158) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121131061) (lf 8781713142954398154832) (lf 8121131061) (lf 8121131061)) (lf 878300893853155356)) (node (node (lf 103916265447589) (lf 1062963869255565392) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103322218653) (lf 8117414157129253093408) (lf 139103322218653) (lf 139103322218653)) (lf 139104664395965) (lf 1008922877850550356)))) (node (node (node (node (lf 1335435) (lf 1144050657881211000) (lf 1335435) (lf 1335435)) (node (lf 4362543157) (lf 639585916695986184) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862863) (lf 8191291205416773091360) (lf 140202833862863) (lf 140202833862863)) (lf 70927023841377)) (node (node (lf 1243022086335823890) (lf 1117018065336205412) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 1614019) (lf 8191237149027105013768) (lf 1614019) (lf 1614019)) (node (lf 134705812644037) (lf 1044938474622779434) (lf 134705812644037) (lf 134705812644037)) (lf 3408169)) (node (node (lf 121508719730843) (lf 84665818234906) (lf 121508719730843) (lf 121508719730843)) (node (lf 5436465223) (lf 999877188910399502) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324271) (lf 8781541999571487998020) (lf 69826438324271) (lf 69826438324271)) (lf 3318163)) (node (node (lf 1026919682161262724) (lf 130853897093162) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5839167513) (lf 7231970438291049119770) (lf 5839167513) (lf 5839167513)) (lf 2040055) (lf 13423370280))) (node (node (node (lf 13355786375) (lf 8486457120597125791768) (lf 13355786375) (lf 13355786375)) (node (lf 138001394393243) (lf 8559982879317617229832) (lf 138001394393243) (lf 138001394393243)) (node (lf 8657838175) (lf 9445795903220870905888) (lf 8657838175) (lf 8657838175)) (lf 17249067233)) (node (node (lf 1677910025) (lf 135804450734131) (lf 1677910025) (lf 1677910025)) (node (lf 12027736550504854511682) (lf 8191345235418162102280) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 108203214782563847118798886) (lf 990906273405468714) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424567)) (node (node (lf 122606352326811) (lf 846764694902824992) (lf 122606352326811) (lf 122606352326811)) (node (lf 13893165199) (lf 8560172033800502018062) (lf 13893165199) (lf 13893165199)) (node (lf 17248919785) (lf 9445804930211334963268) (lf 17248919785) (lf 17248919785)) (lf 3252619)) (node (node (lf 7181033515) (lf 1112518862949941308) (lf 7181033515) (lf 7181033515)) (node (lf 6241869851) (lf 8560289133987883630618) (lf 6241869851) (lf 6241869851)) (lf 8523833403) (lf 1026927929504596020))) (node (node (node (lf 2195484) (lf 9150593952646429409308) (lf 2195484) (lf 2195484)) (node (lf 4362575901) (lf 738665108498317320) (lf 4362575901) (lf 4362575901)) (node (lf 141302345490653) (lf 8781496945983028166692) (lf 141302345490653) (lf 141302345490653)) (lf 3260681)) (node (node (lf 50029859676187) (lf 936847137911209992) (lf 50029859676187) (lf 50029859676187)) (node (lf 114912455598217) (lf 7305604285601620901902) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500738601) (lf 7305793462074738245692) (lf 66527500738601) (lf 66527500738601)) (lf 3260741)) (node (node (lf 53330676293663) (lf 135800692228132) (lf 53330676293663) (lf 53330676293663)) (node (lf 14430150867) (lf 9445669792535699652622) (lf 14430150867) (lf 14430150867)) (node (lf 2056439) (lf 9445795924111591833670) (lf 2056439) (lf 2056439)) (lf 107212584779800)) (node (node (lf 11142328850567594819598) (lf 1112503470458011718) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12839366271999406669852) (lf 882793492458586144) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 114852675792889672658419772) (lf 136352529055808))) (node (node (node (lf 1712265) (lf 139651399532590) (lf 1712265) (lf 1712265)) (node (lf 8523358271) (lf 999873890375516168) (lf 8523358271) (lf 8523358271)) (node (lf 15772475619) (lf 8191345250811324891172) (lf 15772475619) (lf 15772475619)) (lf 3227925)) (node (node (lf 2214830107) (lf 98415820488718) (lf 2214830107) (lf 2214830107)) (node (lf 1794255) (lf 9445453619753585475598) (lf 1794255) (lf 1794255)) (node (lf 16846266603) (lf 8707800054874742849596) (lf 16846266603) (lf 16846266603)) (lf 3211601)) (node (node (lf 11208532131) (lf 103366105989162) (lf 11208532131) (lf 11208532131)) (node (lf 1098999269653364932) (lf 720660605593452570) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852564565) (lf 8781650099156684619868) (lf 7852564565) (lf 7852564565)) (lf 109964250284060)) (node (node (lf 1098979476296319140) (lf 1112519963803762768) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9298167940976811344028) (lf 8781496943784004911136) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9445872513899808129212) (lf 1008923977362178134))))) (node (node (node (node (node (lf 548871) (lf 1117015862219309152) (lf 548871) (lf 548871)) (node (lf 1515687) (lf 1044956067815817308) (lf 1515687) (lf 1515687)) (node (lf 69825498701911) (lf 8191237162221244547104) (lf 69825498701911) (lf 69825498701911)) (lf 141304358887647)) (node (node (lf 221203) (lf 116561655005248) (lf 221203) (lf 221203)) (node (lf 12819325087) (lf 7231970428395444469768) (lf 12819325087) (lf 12819325087)) (node (lf 59930430971973) (lf 8707863092075386617892) (lf 59930430971973) (lf 59930430971973)) (lf 3326235)) (node (node (lf 270365) (lf 1112503466699915278) (lf 270365) (lf 270365)) (node (lf 1925339) (lf 7674584203072756809742) (lf 1925339) (lf 1925339)) (node (lf 7315742821) (lf 8707854098070271393852) (lf 7315742821) (lf 7315742821)) (lf 3211609)) (node (node (lf 6778298403) (lf 114357195898922) (lf 6778298403) (lf 6778298403)) (node (lf 52232641470535) (lf 8117288053041151606810) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712114357) (lf 9445795936206219739228) (lf 16712114357) (lf 16712114357)) (lf 1116999920441557020))) (node (node (node (lf 7158066364012550996100) (lf 9150287705672744402968) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541145) (lf 8190993954647226564616) (lf 3825541145) (lf 3825541145)) (node (lf 8265145767599913156766) (lf 8191345248612301635616) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889590881)) (node (node (lf 1237015) (lf 9150548947436481200212) (lf 1237015) (lf 1237015)) (node (lf 1459221260487139394) (lf 7674737322161552801800) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 134705543946405) (lf 990899676335603754) (lf 134705543946405) (lf 134705543946405)) (lf 3309867)) (node (node (lf 1302559) (lf 1112496870435356698) (lf 1302559) (lf 1302559)) (node (lf 7449731143) (lf 7231970431693979353102) (lf 7449731143) (lf 7449731143)) (node (lf 16040943847) (lf 8707800059272789360708) (lf 16040943847) (lf 16040943847)) (lf 3359079)) (node (node (lf 6912548903) (lf 1112503469786923068) (lf 6912548903) (lf 6912548903)) (node (lf 6510256153) (lf 9445579727140221845530) (lf 6510256153) (lf 6510256153)) (lf 8121131113) (lf 13086752814))) (node (node (node (lf 13356032135) (lf 9372062965723380514840) (lf 13356032135) (lf 13356032135)) (node (lf 1548349) (lf 720650709988802568) (lf 1548349) (lf 1548349)) (node (lf 6510321745) (lf 936838887815594020) (lf 6510321745) (lf 6510321745)) (lf 1157564759124410592)) (node (node (lf 204809) (lf 693629117391912968) (lf 204809) (lf 204809)) (node (lf 8486466157489772093634) (lf 8707863076682223829000) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108608413863) (lf 1153035862406725674) (lf 128108608413863) (lf 128108608413863)) (lf 3473723)) (node (node (lf 122606218076303) (lf 990879885126164512) (lf 122606218076303) (lf 122606218076303)) (node (lf 1712209) (lf 8117459183229922230286) (lf 1712209) (lf 1712209)) (node (lf 1941713) (lf 8781587036667273412678) (lf 1941713) (lf 1941713)) (lf 3187075)) (node (node (lf 499755) (lf 1153057306910392380) (lf 499755) (lf 499755)) (node (lf 14832853147) (lf 6936714450018637217824) (lf 14832853147) (lf 14832853147)) (lf 17114816747) (lf 954870335869190202))) (node (node (node (lf 1216014783430647814) (lf 109963645501480) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 139100906021045) (lf 8117306057544056471560) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345474209) (lf 8707745998485074772004) (lf 141302345474209) (lf 141302345474209)) (lf 3260685)) (node (node (lf 10404369013426501148690) (lf 1062947927477813256) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1044949476249747592) (lf 8781343811501069385742) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16712016103) (lf 8707746011679214305340) (lf 16712016103) (lf 16712016103)) (lf 3227975)) (node (node (lf 10625756967207516209176) (lf 936847139790258212) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1744981) (lf 9445723835731228196878) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 8781641085360360095824) (lf 2056371) (lf 2056371)) (lf 1008913529116033048)) (node (node (lf 417811) (lf 990906273405468723) (lf 417811) (lf 417811)) (node (lf 121510733455517) (lf 1044923081459843104) (lf 121510733455517) (lf 121510733455517)) (lf 139105067049149) (lf 123158725681248)))) (node (node (node (node (lf 1138821) (lf 1117018065000661092) (lf 1138821) (lf 1138821)) (node (lf 1466535) (lf 1062977063395098728) (lf 1466535) (lf 1466535)) (node (lf 105785658228184424664186958) (lf 9445615759235775758368) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9445881521099734106334)) (node (node (lf 1946361875) (lf 1144050653250650176) (lf 1946361875) (lf 1946361875)) (node (lf 11806208975238779568160) (lf 8560136001704948105224) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 107598678076773038304280612) (lf 8781695104366632828964) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211553)) (node (node (lf 6241394717) (lf 1062947927880466446) (lf 6241394717) (lf 6241394717)) (node (lf 14027432133) (lf 8707601871202370748430) (lf 14027432133) (lf 14027432133)) (node (lf 15906726117) (lf 8781650081564498575420) (lf 15906726117) (lf 15906726117)) (lf 3195229)) (node (node (lf 6778429477) (lf 122052099334186) (lf 6778429477) (lf 6778429477)) (node (lf 1108007568553951430) (lf 7674584209669826576410) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443547861) (lf 9445804944504986124382) (lf 16443547861) (lf 16443547861)) (lf 107212987432990))) (node (node (node (lf 107763146489989) (lf 1026904284635398168) (lf 107763146489989) (lf 107763146489989)) (node (lf 16711622809) (lf 9445372551661757775880) (lf 16711622809) (lf 16711622809)) (node (lf 9371950412022486253726) (lf 9445723845626832846880) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 14167680482238421467232)) (node (node (lf 10671562903) (lf 9372063005305799114848) (lf 10671562903) (lf 10671562903)) (node (lf 125907571875973) (lf 9445624753240890982408) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003056068993060733092) (lf 936857579513495594) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457327)) (node (node (lf 34636831121423) (lf 990890334647713818) (lf 34636831121423) (lf 34636831121423)) (node (lf 7449731087) (lf 8191201123528620867598) (lf 7449731087) (lf 7449731087)) (node (lf 16040960233) (lf 8707854102468317904964) (lf 16040960233) (lf 16040960233)) (lf 3309929)) (node (node (lf 126455045701766) (lf 999902483382517820) (lf 126455045701766) (lf 126455045701766)) (node (lf 12691900407449786155032) (lf 8781541976481743814682) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 1153058410315284712) (lf 136352529055790))) (node (node (node (lf 145138219294726) (lf 1026906483658653724) (lf 145138219294726) (lf 145138219294726)) (node (lf 68723839311931) (lf 7674566185375712411656) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555735073) (lf 1071946878649974820) (lf 53332555735073) (lf 53332555735073)) (lf 3318163)) (node (node (lf 101165808427158) (lf 74770213584904) (lf 101165808427158) (lf 101165808427158)) (node (lf 8486466157489704943750) (lf 8781695088973470040072) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394278) (lf 1071977664975962154) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408193)) (node (node (lf 8191075032088930599054) (lf 1112516662047604768) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 184724396580942) (lf 8781541969884674048014) (lf 184724396580942) (lf 184724396580942)) (node (lf 1153052362330144976) (lf 8781641079862801956934) (lf 1153052362330144976) (lf 1153052362330144976)) (lf 3441021)) (node (node (lf 892989) (lf 1112516664463523908) (lf 892989) (lf 892989)) (node (lf 14698569883) (lf 8117306070738196004896) (lf 14698569883) (lf 14698569883)) (lf 9372081034554964132026) (lf 1144021520219095098))) (node (node (node (lf 927828394254614662) (lf 136352864600104) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1135011022429913244) (lf 8781388844198808289288) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1153045214564843680) (lf 8707755005684329529380) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3211535)) (node (node (lf 120409073901723) (lf 1071955126732570632) (lf 120409073901723) (lf 120409073901723)) (node (lf 876635) (lf 7305631307199385174030) (lf 876635) (lf 876635)) (node (lf 16712016073) (lf 8191246184813662093372) (lf 16712016073) (lf 16712016073)) (lf 3162443)) (node (node (lf 10805813401) (lf 1112516662316040228) (lf 10805813401) (lf 10805813401)) (node (lf 6241820741) (lf 9445732842930482954254) (lf 6241820741) (lf 6241820741)) (node (lf 9224480056518695862450) (lf 9445732879214366670928) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1144021517937393688)) (node (node (lf 1466515) (lf 1112516665268830288) (lf 1466515) (lf 1466515)) (node (lf 123709890928797) (lf 7231970441589584003104) (lf 123709890928797) (lf 123709890928797)) (lf 141304224522429) (lf 138551888470140)))) (node (node (node (node (lf 1204359) (lf 1135033563021803622) (lf 1204359) (lf 1204359)) (node (lf 1368215) (lf 1153052355081388083) (lf 1368215) (lf 1368215)) (node (lf 140202833862875) (lf 8781541979780278698016) (lf 140202833862875) (lf 140202833862875)) (lf 9408965512754617893054)) (node (node (lf 5704491033) (lf 1117015866312949856) (lf 5704491033) (lf 5704491033)) (node (lf 11806492703664571351072) (lf 7305793433487435923464) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 130307497681061) (lf 891816085010481194) (lf 130307497681061) (lf 130307497681061)) (lf 3359011)) (node (node (lf 6241624093) (lf 806232304564568090) (lf 6241624093) (lf 6241624093)) (node (lf 15906480325) (lf 891790796242894862) (lf 15906480325) (lf 15906480325)) (node (lf 16980484301) (lf 9445804925813288452156) (lf 16980484301) (lf 16980484301)) (lf 3162463)) (node (node (lf 125356406513826) (lf 129754385449002) (lf 125356406513826) (lf 125356406513826)) (node (lf 9076798001593970114710) (lf 846761396367867930) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1040503) (lf 1135014319085289502))) (node (node (node (lf 4764803079) (lf 1117002668952191000) (lf 4764803079) (lf 4764803079)) (node (lf 94905178124558541550665770) (lf 7674539163777948139528) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 70925010329693) (lf 8707908125872637149216) (lf 70925010329693) (lf 70925010329693)) (lf 17249067261)) (node (node (lf 14429642899) (lf 16576307242) (lf 14429642899) (lf 14429642899)) (node (lf 8412670170696942895236) (lf 8707800026287440527368) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273482311) (lf 1062958370958917674) (lf 57731273482311) (lf 57731273482311)) (lf 3473717)) (node (node (lf 88521357615255) (lf 806234503990509600) (lf 88521357615255) (lf 88521357615255)) (node (lf 14027448463) (lf 7674728318260832927758) (lf 14027448463) (lf 14027448463)) (node (lf 17248936145) (lf 9445777908613570691140) (lf 17248936145) (lf 17248936145)) (lf 3309935)) (node (node (lf 89464347826474012186542088) (lf 1062952873400696883) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 6376104027) (lf 8707800036183045177370) (lf 6376104027) (lf 6376104027)) (lf 2056315) (lf 109964250480692))) (node (node (node (lf 900803497552822404) (lf 9371783744745506291740) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 68723570860061) (lf 8707583853505326350344) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838113) (lf 8117414159328276348964) (lf 8657838113) (lf 8657838113)) (lf 3178761)) (node (node (lf 1269787) (lf 846775145363636232) (lf 1269787) (lf 1269787)) (node (lf 114912455614601) (lf 6051225688587089690638) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500755045) (lf 1062977062656868394) (lf 66527500755045) (lf 66527500755045)) (lf 3178821)) (node (node (lf 1318945) (lf 1112519960582537248) (lf 1318945) (lf 1318945)) (node (lf 15101206729) (lf 8560226076996030562318) (lf 15101206729) (lf 15101206729)) (node (lf 2007267) (lf 9445732873716808532038) (lf 2007267) (lf 2007267)) (lf 3309953)) (node (node (lf 61027123585039) (lf 1153029268759904324) (lf 61027123585039) (lf 61027123585039)) (node (lf 68725987057693) (lf 8781388857392947822624) (lf 68725987057693) (lf 68725987057693)) (lf 70926889492541) (lf 123158389325888))) (node (node (node (lf 1712271) (lf 13422297134) (lf 1712271) (lf 1712271)) (node (lf 4362592315) (lf 891787497708011528) (lf 4362592315) (lf 4362592315)) (node (lf 15504023779) (lf 8560226089090658467876) (lf 15504023779) (lf 15504023779)) (lf 3326223)) (node (node (lf 8043618172539877081226) (lf 1112477078420455438) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1794253) (lf 8560009904213916385294) (lf 1794253) (lf 1794253)) (node (lf 7449960491) (lf 8117504244514963456060) (lf 7449960491) (lf 7449960491)) (lf 3293515)) (node (node (lf 1008894837821505688) (lf 1071955128611618852) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 120960574963908) (lf 9445795893325266255886) (lf 120960574963908) (lf 120960574963908)) (node (lf 8389566565) (lf 9445795929609149972560) (lf 8389566565) (lf 8389566565)) (lf 878304192388087836)) (node (node (lf 134702859460773) (lf 1112518864292118608) (lf 134702859460773) (lf 134702859460773)) (node (lf 139103053717661) (lf 8191201133424225517600) (lf 139103053717661) (lf 139103053717661)) (lf 139104127525053) (lf 1117009268907638868)))) (node (node (node (node (lf 1597579) (lf 1144052856904466556) (lf 1597579) (lf 1597579)) (node (lf 3825639465) (lf 6936615357632695353352) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862815) (lf 8560226086891635212320) (lf 140202833862815) (lf 140202833862815)) (lf 70927023841345)) (node (node (lf 1243039678521868306) (lf 1117019164847833190) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 1630403) (lf 8560172030501967134728) (lf 1630403) (lf 1630403)) (node (lf 128108474179749) (lf 1062952873400696874) (lf 128108474179749) (lf 128108474179749)) (lf 3457321)) (node (node (lf 121508719763613) (lf 98416625795098) (lf 121508719763613) (lf 121508719763613)) (node (lf 6376005711) (lf 1044913185855193102) (lf 6376005711) (lf 6376005711)) (node (lf 69826438094895) (lf 9445624786226239815748) (lf 69826438094895) (lf 69826438094895)) (lf 3342687)) (node (node (lf 125356406513796) (lf 140746078707754) (lf 125356406513796) (lf 125356406513796)) (node (lf 8120967255) (lf 7674692296060883664922) (lf 8120967255) (lf 8120967255)) (lf 2089207) (lf 123158389325864))) (node (node (node (lf 10134610055) (lf 9150539907251877609496) (lf 10134610055) (lf 10134610055)) (node (lf 855787295844221082) (lf 8707556831907562078216) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510338081) (lf 9445804910420125663264) (lf 6510338081) (lf 6510338081)) (lf 17249050873)) (node (node (lf 204823) (lf 135805256138803) (lf 204823) (lf 204823)) (node (lf 12027664488512300269574) (lf 8560280116893024223240) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 108203214755541699262988326) (lf 999913472794427434) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473719)) (node (node (lf 122606352326799) (lf 882803943993278496) (lf 122606352326799) (lf 122606352326799)) (node (lf 16040845519) (lf 8707745986390446866446) (lf 16040845519) (lf 16040845519)) (node (lf 15906709713) (lf 8117504250012521594950) (lf 15906709713) (lf 15906709713)) (lf 3408249)) (node (node (lf 10994736881380318601250) (lf 1071960072789655603) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6376087579) (lf 8781650062872800903194) (lf 6376087579) (lf 6376087579)) (lf 17114833147) (lf 1116999922052169780))) (node (node (node (lf 1171471) (lf 8486529180390187106332) (lf 1171471) (lf 1171471)) (node (lf 8389140541) (lf 6936714436824497684488) (lf 8389140541) (lf 8389140541)) (node (lf 123710025212065) (lf 9445579732637779984420) (lf 123710025212065) (lf 123710025212065)) (lf 3326217)) (node (node (lf 10404224882845128286226) (lf 1112503466297262088) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 128106595131529) (lf 7674539167076483022862) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621361843598311524) (lf 7674728343549600366652) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3293509)) (node (node (lf 53330676293657) (lf 846766893926080548) (lf 53330676293657) (lf 53330676293657)) (node (lf 14295916691) (lf 8191345238716696985614) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 9445804931310846591046) (lf 2023651) (lf 2023651)) (lf 109961364463640)) (node (node (lf 1466419) (lf 1071965570347876403) (lf 1466419) (lf 1466419)) (node (lf 12839492374438441861148) (lf 891800691847544864) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 114852675792889672658288700) (lf 138551552344128))) (node (node (node (lf 1712289) (lf 1117015860944044078) (lf 1712289) (lf 1712289)) (node (lf 4228341807) (lf 1044909887320309768) (lf 4228341807) (lf 4228341807)) (node (lf 15504007331) (lf 8560280132286187012132) (lf 15504007331) (lf 15504007331)) (lf 3277077)) (node (node (lf 237595) (lf 135799215833102) (lf 237595) (lf 237595)) (node (lf 1925327) (lf 738668407033200654) (lf 1925327) (lf 1925327)) (node (lf 16040943843) (lf 8781587031169715273788) (lf 16040943843) (lf 16040943843)) (lf 3244369)) (node (node (lf 15235063971) (lf 107764152565802) (lf 15235063971) (lf 15235063971)) (node (lf 134155184283844) (lf 6936696432321592819738) (lf 134155184283844) (lf 134155184283844)) (node (lf 7852564533) (lf 9445732885811436437596) (lf 7852564533) (lf 7852564533)) (lf 954870333855924252)) (node (node (lf 516153) (lf 1153035862406725683) (lf 516153) (lf 516153)) (node (lf 9298167940976811278492) (lf 9445579730438756728864) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9445872510601273245884) (lf 1117010368419266646))))) (node (node (node (node (node (lf 548883) (lf 1117015865977405536) (lf 548883) (lf 548883)) (node (lf 1515671) (lf 1071977664975962163) (lf 1515671) (lf 1515671)) (node (lf 53332690001951) (lf 8560172043696106668064) (lf 53332690001951) (lf 53332690001951)) (lf 141304358756543)) (node (node (lf 10403111059) (lf 126457259802688) (lf 10403111059) (lf 10403111059)) (node (lf 17114325179) (lf 7674692286165279014920) (lf 17114325179) (lf 17114325179)) (node (lf 59930430971941) (lf 8781650068370359042084) (lf 59930430971941) (lf 59930430971941)) (lf 3440927)) (node (node (lf 4093911069) (lf 990869989521514510) (lf 4093911069) (lf 4093911069)) (node (lf 1794187) (lf 8117306060842591354894) (lf 1794187) (lf 1794187)) (node (lf 8389501035) (lf 9445723861019995635772) (lf 8389501035) (lf 8389501035)) (lf 3227993)) (node (node (lf 3557105701) (lf 135803645329450) (lf 3557105701) (lf 3557105701)) (node (lf 103367511432038389123694614) (lf 8707583863400931000346) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549861) (lf 8707908159957497610334) (lf 16980549861) (lf 16980549861)) (lf 1135014318951071772))) (node (node (node (lf 11074084997) (lf 9371648634557661675544) (lf 11074084997) (lf 11074084997)) (node (lf 8120639529) (lf 8559928836122088685576) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918371161194654) (lf 8560280130087163756576) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926889590849)) (node (node (lf 2080579607) (lf 9150593983432754987092) (lf 2080579607) (lf 2080579607)) (node (lf 178126521409602) (lf 8117459179931387346952) (lf 178126521409602) (lf 178126521409602)) (node (lf 9003074085041039229124) (lf 1062957271447273514) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359023)) (node (node (lf 18144022454287) (lf 936833390257528858) (lf 18144022454287) (lf 18144022454287)) (node (lf 5302181903) (lf 7305757407988951777294) (lf 5302181903) (lf 5302181903)) (node (lf 17114718443) (lf 8781587035567761784900) (lf 17114718443) (lf 17114718443)) (lf 3408231)) (node (node (lf 3154436131) (lf 990895278289027123) (lf 3154436131) (lf 3154436131)) (node (lf 8120868889) (lf 7674728324857902694426) (lf 8120868889) (lf 8120868889)) (lf 8658034793) (lf 13423370286))) (node (node (node (lf 1122313) (lf 900806797361922076) (lf 1122313) (lf 1122313)) (node (lf 35738222026805) (lf 6936696422425988169736) (lf 35738222026805) (lf 35738222026805)) (node (lf 8657838173) (lf 990882084149346340) (lf 8657838173) (lf 8657838173)) (lf 3162371)) (node (node (lf 466969) (lf 806232303356608520) (lf 466969) (lf 466969)) (node (lf 7896134315035445444742) (lf 8781650052977196253192) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143526599) (lf 999920069864292394) (lf 131407143526599) (lf 131407143526599)) (lf 3506491)) (node (node (lf 122606218043535) (lf 1044923081459916832) (lf 122606218043535) (lf 122606218043535)) (node (lf 184724396580942) (lf 8191246159524894654478) (lf 184724396580942) (lf 184724396580942)) (node (lf 2105577) (lf 9445669823322025230406) (lf 2105577) (lf 2105577)) (lf 3219847)) (node (node (lf 892971) (lf 1112497972765573188) (lf 892971) (lf 892971)) (node (lf 14967070931) (lf 7231862355198526914592) (lf 14967070931) (lf 14967070931)) (lf 17114816699) (lf 1116994971498381370))) (node (node (node (lf 1216014783430770703) (lf 1116994970222805032) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 139100905971869) (lf 8191093033839028895752) (lf 139100905971869) (lf 139100905971869)) (node (lf 1153045214564942032) (lf 7674737337554715590692) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293453)) (node (node (lf 87421711769747) (lf 1062924286836965384) (lf 87421711769747) (lf 87421711769747)) (node (lf 1044949476249731208) (lf 6051252710184853962766) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638257865) (lf 8781532987974186729532) (lf 15638257865) (lf 15638257865)) (lf 3260743)) (node (node (lf 123705863954589) (lf 936838890433151012) (lf 123705863954589) (lf 123705863954589)) (node (lf 6241820741) (lf 8560289127390813863950) (lf 6241820741) (lf 6241820741)) (node (lf 1859795) (lf 9445723872015111913552) (lf 1859795) (lf 1859795)) (lf 1035911486507892760)) (node (node (lf 1482931) (lf 999913472794427443) (lf 1482931) (lf 1482931)) (node (lf 139103053766813) (lf 1062937480237760544) (lf 139103053766813) (lf 139103053766813)) (lf 141304224719037) (lf 125357748936804)))) (node (node (node (node (lf 1204357) (lf 1135032463510175844) (lf 1204357) (lf 1204357)) (node (lf 1466519) (lf 1071984266676387944) (lf 1466519) (lf 1466519)) (node (lf 105784551419033653416149022) (lf 7674737335355692335136) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445881521099734106302)) (node (node (lf 5704458259) (lf 1008923977697722454) (lf 5704458259) (lf 5704458259)) (node (lf 11806492703664705601592) (lf 8707709954294892953608) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 128108474425541) (lf 9445777891021384646692) (lf 128108474425541) (lf 128108474425541)) (lf 3244321)) (node (node (lf 499741) (lf 1112518859862933518) (lf 499741) (lf 499741)) (node (lf 14832771277) (lf 8781388847497343172622) (lf 14832771277) (lf 14832771277)) (node (lf 16980484331) (lf 9445732868219250393148) (lf 16980484331) (lf 16980484331)) (lf 3244381)) (node (node (lf 10773348927599102173218) (lf 127550328561706) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1108007568553951382) (lf 8560027925209495666714) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547829) (lf 9445795942803289505896) (lf 16443547829) (lf 16443547829)) (lf 109964250300446))) (node (node (node (lf 1105927) (lf 954873082366558232) (lf 1105927) (lf 1105927)) (node (lf 136351858458776) (lf 693629112224530440) (lf 136351858458776) (lf 136351858458776)) (node (lf 1843297) (lf 8707863089876363362336) (lf 1843297) (lf 1843297)) (lf 14167680482238152835136)) (node (node (lf 10268893319) (lf 9372081019704308629600) (lf 10268893319) (lf 10268893319)) (node (lf 8412670172896167502018) (lf 8117504215927661133832) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074083391570215076) (lf 990900775847247914) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506479)) (node (node (lf 52229017165839) (lf 999883785980239898) (lf 52229017165839) (lf 52229017165839)) (node (lf 14027448519) (lf 8560136005003482988558) (lf 14027448519) (lf 14027448519)) (node (lf 16040960209) (lf 8781641078763290329156) (lf 16040960209) (lf 16040960209)) (lf 3195245)) (node (node (lf 57728185999397) (lf 999902479355985980) (lf 57728185999397) (lf 57728185999397)) (node (lf 1549304248956272664) (lf 8117504225823265783834) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 9445854497302812360888) (lf 138551552344110))) (node (node (node (lf 1188972293469052934) (lf 1035913683047612444) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 4094124085) (lf 8117288043145546956808) (lf 4094124085) (lf 4094124085)) (node (lf 70925010313249) (lf 7231970443788607258660) (lf 70925010313249) (lf 70925010313249)) (lf 3326211)) (node (node (lf 101165338640520) (lf 98415417835528) (lf 101165338640520) (lf 101165338640520)) (node (lf 114912455614661) (lf 8781713103371979554824) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 1044957166320730154) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440961)) (node (node (lf 8191210140627843104918) (lf 1062947929088426016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 184724396580942) (lf 9445624756539425865742) (lf 184724396580942) (lf 184724396580942)) (node (lf 111830139851395718072385586) (lf 9445723866517553774662) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3359103)) (node (node (lf 25841409253391) (lf 1062957276212330564) (lf 25841409253391) (lf 25841409253391)) (node (lf 16846119067) (lf 8191093047033168429088) (lf 16846119067) (lf 16846119067)) (lf 2072701) (lf 13423370304))) (node (node (node (lf 10805698697) (lf 1144037459110920232) (lf 10805698697) (lf 10805698697)) (node (lf 138551150198940) (lf 9445471630853560107016) (lf 138551150198940) (lf 138551150198940)) (node (lf 1153045214430625952) (lf 8781541981979301953572) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3244303)) (node (node (lf 8043492070650799079562) (lf 1112519958971924488) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1486246157188972610) (lf 7674566188674247294990) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1117020816129425608) (lf 8707755018878469062716) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3195211)) (node (node (lf 123705863938201) (lf 1062947929356861476) (lf 123705863938201) (lf 123705863938201)) (node (lf 121510330785989) (lf 8707908115977032499214) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389599349) (lf 8707908152260916215888) (lf 8389599349) (lf 8389599349)) (lf 878288799225069596)) (node (node (lf 1482805) (lf 1062963868517138483) (lf 1482805) (lf 1482805)) (node (lf 139103322218701) (lf 7305757417884556427296) (lf 139103322218701) (lf 139103322218701)) (lf 139104664527069) (lf 139651400097918)))) (node (node (node (node (lf 1335431) (lf 1144040762276560998) (lf 1335431) (lf 1335431)) (node (lf 2023591) (lf 5903597689503081414664) (lf 2023591) (lf 2023591)) (node (lf 140202833862871) (lf 9445624766435030515744) (lf 140202833862871) (lf 140202833862871)) (lf 2105473)) (node (node (lf 5704687641) (lf 1144037464077221984) (lf 5704687641) (lf 5704687641)) (node (lf 565315) (lf 7674728314962298044424) (lf 565315) (lf 565315)) (node (lf 125909316706469) (lf 936852081955274794) (lf 125909316706469) (lf 125909316706469)) (lf 3309861)) (node (node (lf 103914654638235) (lf 1112477079225761818) (lf 103914654638235) (lf 103914654638235)) (node (lf 15906611405) (lf 936826793187688462) (lf 15906611405) (lf 15906611405)) (node (lf 1135037413930598604) (lf 7674737355146901635140) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3211615)) (node (node (lf 125355399856260) (lf 135805524607018) (lf 125355399856260) (lf 125355399856260)) (node (lf 6510272597) (lf 936833390257455130) (lf 6510272597) (lf 6510272597)) (lf 974951) (lf 107214463729704))) (node (node (node (lf 1543626759) (lf 7896161310237346398232) (lf 1543626759) (lf 1543626759)) (node (lf 94905178124558541550665754) (lf 8117261021547782684680) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690051105) (lf 8781695102167609573408) (lf 53332690051105) (lf 53332690051105)) (lf 141304359002337)) (node (node (lf 14429708439) (lf 135802974158899) (lf 14429708439) (lf 14429708439)) (node (lf 8412670172895966150788) (lf 8781587002582412951560) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616135) (lf 1071965570347876394) (lf 61029942616135) (lf 61029942616135)) (lf 3359031)) (node (node (lf 88521357615247) (lf 87964353118240) (lf 88521357615247) (lf 88521357615247)) (node (lf 14966972615) (lf 8117450176030667472910) (lf 14966972615) (lf 14966972615)) (node (lf 2105583) (lf 8781713136357328388164) (lf 2105583) (lf 2105583)) (lf 3482023)) (node (node (lf 3154468899) (lf 1062952878165819452) (lf 3154468899) (lf 3154468899)) (node (lf 6241869907) (lf 8781587012478017601562) (lf 6241869907) (lf 6241869907)) (lf 8523849851) (lf 954870335466537012))) (node (node (node (lf 1171595) (lf 954873082634993692) (lf 1171595) (lf 1171595)) (node (lf 4362575925) (lf 8781370829800298774536) (lf 4362575925) (lf 4362575925)) (node (lf 70925010214945) (lf 8191201135623248773156) (lf 70925010214945) (lf 70925010214945)) (lf 3211529)) (node (node (lf 17044376608787) (lf 1112496869227397128) (lf 17044376608787) (lf 17044376608787)) (node (lf 128106595147913) (lf 693632410759413774) (lf 128106595147913) (lf 128106595147913)) (node (lf 57731273498665) (lf 1153049056546455594) (lf 57731273498665) (lf 57731273498665)) (lf 3195205)) (node (node (lf 35736342749213) (lf 90163376373796) (lf 35736342749213) (lf 35736342749213)) (node (lf 1712329) (lf 8707800029585975410702) (lf 1712329) (lf 1712329)) (node (lf 2007251) (lf 8781695123058330501190) (lf 2007251) (lf 2007251)) (lf 878287699444989976)) (node (node (lf 11142112669538808283150) (lf 936857579513495603) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 68725718556701) (lf 9445471644047699640352) (lf 68725718556701) (lf 68725718556701)) (lf 70926889361469) (lf 125357412614208))) (node (node (node (lf 1319049) (lf 123158724870190) (lf 1319049) (lf 1319049)) (node (lf 4362592303) (lf 936823494652805128) (lf 4362592303) (lf 4362592303)) (node (lf 15772459235) (lf 8707800041680603316260) (lf 15772459235) (lf 15772459235)) (lf 3178773)) (node (node (lf 1286173) (lf 806234502782550030) (lf 1286173) (lf 1286173)) (node (lf 1925325) (lf 8707583856803861233678) (lf 1925325) (lf 1925325)) (node (lf 16040960235) (lf 8191291220809935880252) (lf 16040960235) (lf 16040960235)) (lf 3342667)) (node (node (lf 2885984291) (lf 1153019921904435236) (lf 2885984291) (lf 2885984291)) (node (lf 134155184283858) (lf 9445804900524521013262) (lf 134155184283858) (lf 134155184283858)) (node (lf 8389566549) (lf 9445804936808404729936) (lf 8389566549) (lf 8389566549)) (lf 107212853215260)) (node (node (lf 9002857885867424759972) (lf 1071971067906097203) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9298167940976811344076) (lf 8560136014899087638560) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9445872513900345131228) (lf 1135023667417153620)))) (node (node (node (node (lf 1335443) (lf 5829873772398985314328) (lf 1335443) (lf 1335443)) (node (lf 8120639541) (lf 7231763262812585050120) (lf 8120639541) (lf 8120639541)) (node (lf 122610245099679) (lf 8707800039481580060704) (lf 122610245099679) (lf 122610245099679)) (lf 70927023808609)) (node (node (lf 1243039680132481042) (lf 1144040762612105318) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 1728707) (lf 8707745983091911983112) (lf 1728707) (lf 1728707)) (node (lf 134706081079493) (lf 1071960072789655594) (lf 134706081079493) (lf 134706081079493)) (lf 3522857)) (node (node (lf 103364831715482) (lf 846761396367941658) (lf 103364831715482) (lf 103364831715482)) (node (lf 7449747535) (lf 1062927584633110542) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538450182222) (lf 8117504248913009967172) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3514795)) (node (node (lf 1368103) (lf 882808893070671932) (lf 1368103) (lf 1368103)) (node (lf 6510272537) (lf 8191201130125690634266) (lf 6510272537) (lf 6510272537)) (lf 2023655) (lf 125357412614184))) (node (node (node (lf 11208351879) (lf 8265105198911463276568) (lf 11208351879) (lf 11208351879)) (node (lf 1126004373065261234) (lf 8781343808202534502408) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 70925010329681) (lf 846766893926006820) (lf 70925010329681) (lf 70925010329681)) (lf 141304224751841)) (node (node (lf 2214797321) (lf 135805658841139) (lf 2214797321) (lf 2214797321)) (node (lf 12027736546106338197510) (lf 8707854069482969071624) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407277777123) (lf 1044949469739221034) (lf 131407277777123) (lf 131407277777123)) (lf 3359035)) (node (node (lf 122608365609119) (lf 891811143248035872) (lf 122608365609119) (lf 122608365609119)) (node (lf 14966972559) (lf 8781532962685419290638) (lf 14966972559) (lf 14966972559)) (node (lf 1941737) (lf 8191291226307494019142) (lf 1941737) (lf 1941737)) (lf 3424633)) (node (node (lf 4093992997) (lf 1071960077420576828) (lf 4093992997) (lf 4093992997)) (node (lf 14967087323) (lf 8781713113267584204826) (lf 14967087323) (lf 14967087323)) (lf 16980599019) (lf 1135014320561684532))) (node (node (node (lf 25840603750407) (lf 9150611967044938924060) (lf 25840603750407) (lf 25840603750407)) (node (lf 68723839311901) (lf 7231862342004387381256) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345490593) (lf 7674728330355460833316) (lf 141302345490593) (lf 141302345490593)) (lf 3178765)) (node (node (lf 10404368998033204142098) (lf 990866690986631176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1044949476249747652) (lf 8117261024846317568014) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1621361843598311464) (lf 8117450201319434911804) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3342661)) (node (node (lf 10625756950164884652056) (lf 846775147242684452) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 14698602707) (lf 8560280120191559106574) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 8191345275000580702288) (lf 2023635) (lf 2023635)) (lf 109964250251288)) (node (node (lf 434227) (lf 1112519963132674118) (lf 434227) (lf 434227)) (node (lf 12839492374438441811996) (lf 936836688792338464) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224768189) (lf 139651063988288))) (node (node (node (lf 114359947870344) (lf 1144050653250650158) (lf 114359947870344) (lf 114359947870344)) (node (lf 4228341791) (lf 1062924286098227208) (lf 4228341791) (lf 4228341791)) (node (lf 15772442787) (lf 8707854084876131860516) (lf 15772442787) (lf 15772442787)) (lf 3162395)) (node (node (lf 6241361947) (lf 846754799298174990) (lf 6241361947) (lf 6241361947)) (node (lf 1695883) (lf 6936714440123032567822) (lf 1695883) (lf 1695883)) (node (lf 16846282987) (lf 9445669817824467091516) (lf 16846282987) (lf 16846282987)) (lf 3293521)) (node (node (lf 1351717) (lf 108856349188138) (lf 1351717) (lf 1351717)) (node (lf 1761367) (lf 7231844337501482516506) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 8707908158857985982556) (lf 16980582645) (lf 16980582645)) (lf 963877533110681628)) (node (node (lf 93696104730989123072213014) (lf 1153035865829670992) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298154428528259072156) (lf 7305793446681575456800) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 2089087) (lf 1135024766928781398))))))
set_option maxRecDepth 524288 in
private def p24883 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b2433a46bd8e8e1af2004c74700111c563a587388e131d2c3a447078e961c8a360c74b0d8105e63a881788d4f1d4435346f58e361d52379c7330e11192e39d864a8de31cec38346e58e761b9234ac7450d29191e3a286468ddf1d1438a42ef8de60bba376c6f105dd1af637782ee8d771bd417746958dda0bba0ffc6bd03fd192635d81fe82f31a540bc40098c920022327c64f0011192e32580088c8f191c0044da3864e368a731c0290565377e2cd8dde9bdb0d846f64dc58b3a3712215c29b085517f602c85fc907f166c41f4dbd8b3636f2078c05901e103ce02c80f281eb016407a42cd853a0b32162c29d0589365602b8d9480db015c036424383d2090a30ac59d0c29183e2ce860e81df01640774363853e0d8a2d7c59b0b5d16b62cd85ac85630a6c15846138b3a184a045c1ed011507e60f381f889a3167c26844cb8b3e132a266c59f0999133e2cf84ce85970a7416542c7853a0b1a240c2a109010abe14d82ae856f0a6c15b42b585360ad2159c29b05650e362d0838c872b16841ca438f8b420e3a1c9c5a10725158614d8e62841b15841064e6b86ca0fe238cc7330e3139a67288cfa9ccf0a5c062836b00960a9c732c6d70cad398e015831306e2129415b4e6186720c2a724c3c31c91397e02d8e5d8062198239ac38105de0af437787470dc5126e38d8734891f123c24d856c9cb70c4c14d82e5056539663008522827b0cfc1df845d0279395e0d1804d009608943434e55896e1372729c33d084939460e38c969c9f03143808e4d80961976364865c9b57169c44a46b980b619a633486c90e020d2a330c6610e8e195c2a7c0c50095067601a867e832b07fc2a78dab0d7100460ce80110329392e0a082189c930f042b646818e8e1a02723c0270339391614d830d0561390e32b8e418e8e198271fc29f061538f614d802b0565337e66f85d319d109060f482409c771f543ef861f0fb51c4638887330db538e61df83f89c6f19843a386570cff0324025423384662f9a33bc67f013a1d1433b4e3586b615b239cc7390a9d1c7e00b81968d131c7c3444e3388920f6a718c0c900a138be0948e2d887a3692715c2e906ce0d441ed870d0df538a61b283fe9c470c4c71146798e8e19e2713c3671ba9388e14d8e2307ed38961b8836f1c2d388e1b8836f1c31374e2d08dd29c43030404e4e1f814219ee39d867a8e071d043814e1d818a014211fc1e9047d386e33f87450d1537ae1df8dea8d271b243494e199c2e0c2a6e8c5a11ba1385e27f84fd0ad93856010830a8bcf117c2f34e138c1610a2708c5c3047d383e150856c9c1b10d41ee4e0b8d9219a2704c2e91bb11a4639986908e1b1d1c38643918b420e42703c3bf085138161df860508b610a2701c45706a1380622883509bff16842ce842c9bfb16842ce8422841b08342b484cc9bb703ec6ed8df28d071ccc34145e78c0a10a22efc5df0bce15b26fdc03b05a60b226fcc44508a6309209ec13d084937de380871306920ba41ed4df59bea37dc21c84451af937de6fa8d67086235b26fac43b08a2111c6af4df3820a016a6f8c44d06a11cc638d8730885700ac15a442788560bec2134def85fa0c14212452b8a56149c1854ded816a0e3a35bc59d050e1ada308c59d0c2108a60f3822903f119ae025866b0e8a19526f5c45d07f937a633087470cae012a37bc6f705dd379e14b8349054e379636b86fa9bc70d246f0c6690d921c022d8c59b0b61196639d86588b67166c2d9472f8e8e1cba6d6c59b1b59377e1168dac8e9f02b4066423783c208da0a5c05900ae081c101814a8d971b2c3a8874e9b97372c1474ddd877a04c406f4ddb8cbe1d1433f8dd9810a037a36bc7470dad375e6ce865e9bab0a5c6e7cdcf00b5374e05b8dd186b60e426e7c2a71b4f19a436486de8e7f1b9439d866e8d7f1d4435f4687836607fc6d3869886fb04cc0ff837d0d0d1cde143873e8c1b16742de860c8d3b1cdc34e473f80b207a42e382428e7b1d0439f46d18b7a17e20a8c6b30e7905360a6821302a1194632886d08e531cdc3944dcd8b36161411585ae88fb07fc23e828c9b971b34359c74b0d651ade2e386108ca7194c35b81fe8e4b1d443924d9783d2365a6e4c1e90b3a171c2b641f783ce07da0fdc1e703f5371e2dc823583c208d26cbc5c71b2d37162de860e9b87070453f4dc182f606b26dfc6db0cfb1ccc33e484186b60de22fec3c501dd17ee2fe85530bf512c62d080b106b60e3a11ec1e9047911f66d386ca8357167c0d5847d099912ae2a9856306ed034e25585550961032e069820701951cb62c684a68c9b193439646d98e761b6241ec3b10e0b1b5c3a3870486fb1d0435d42c9853a0b221bac3750aae0df2356c7370d5920e641c883d10820e5c421483f845a16ca41cc837107e0e6441c4837873a0e8c41b4dbd8b0216b26ddc297090a0aa26dcc6651b6f1ccc3884db583620132352c64d0d491a5e38d86969b6717bc2b646a18e8e1a826d8c3cb061536be01a804c9b5b15fc2d84dab8e961ce2370c7450dc136a60ff86b11b4f1d4435b4da5817e057a6d1c03900c9366614485bd1b31368632f8d9f8e8a19aa6cec7450cfd366e34087470cd909d613a81e10372092411a4d998b3a107431b86109b2f0a1c1214241850e171c1204d95868201b2439c27504ee21ca25dc4710975) (q (ReplayFast.packedGroup 6 0x3bda7a4c40f06fe0b1a7a3c3391c3133de0798cf701dd3d162e9844f07bd3d0e10f85aa9e8307446d14f3f8dde1c2a79ec6db0dbe19f432e8f379e6e027279dc601104d3ce61fe83f90b1216fc2b64f378002012a79ac0851dfd3cce2e382870c1d3c067388f010cdd3996018867f1cca3a12798c3c502a60a140794f2f8de61b9a796c3cf079a3cae249849f0ad93ca601a8ddb1d3e19fa793cdb705dd3c8609280669c1300c433f86570caa1a046cf8e089e3b0e5c15e4f19824e39c2781cf1d00cd39a60188f209c6712740cc4dbf86ce38ca1c9c0b707251c161538705075533e678386e299eb161c2544ceb86521a525f8c36b1e3236fc1534b29820a33f2543c147029208623a4c36107211d1e3a48b2900e21d1a4d1c51707c60c2a3a3c74916521d1c5f88a87134633d4086805b0cc619640ce8ceb0192112466ec6650d22314e0af81251c55268e3a38bf119ba39a462987491652015c14d83131e0633ac19d8cf9078a268c1854cf999f21d1c5f8810501962a1c064811f10413c96760819c9d0f067401a832307023a1a734c74717e2337467c8313005639a41594cf98e8e2fc467c8cdc9e470efc1fb4cf98e8e2fc40828a870e8e2fc40648f231e4a0b4467c81b11d820142792ca870e8e2fc467d8cea9e471d1c5f88cdd150e314c01583130e8e2fc4064810500b6198c32c867b0cfe000404e83651cd20ada784c38906c539a62518e689e071d1c5f88a8719f73c240ce49a38396268c67d4eff82520ef406f4e7f820a3c0a725c03d007e08626edc3251cfd2e760a18e4a8e932e743a48cf50e8e2fc4086805b0cca36dc34886630cf611241b480c107b6057c1d981251dfd2e763a48cf50e8e2fc45ce83bb024e376a71bc0311c6d3bfe3a38bf119ea04340918efe9b63385c6d846058c0a11ba77fc0ef01023ade1b48e208e931d1c5f881050e923ada4d2c29d1dfd1d26734874913493c86097843d1e163c7e0af8f1d8d2219c278dc05d00fd3c661b58e209e2f009c02a4f15808a0862789c1051d693c2e1958f0a9c13049c70480629e23021404e4f0b825e018a782c039064e049c07d8da180c6368402d4cfd85323ad23a4c74717e21d2467e8cdd99ba3a5608287549ca313dc6d8c0591b6133f63a38bf1020a3a523a4cceb0e923c2c7824cf7850a1b4a3a4c74700ba1d2416e807e8e93394467d8ceb053633e401c8327062e268c3a4866f0dca0afc25b8cfc8e9300e4193874717e2368c0318127025e2e7467b80591b621d22782cf0505bd3c360648e769d2b0b4c74a8f0c9e1f12146d3cda700b53c363a38bf105a63c0c5434f0585321d1c5f881051e0a1d1c5f882dd033a2a1a785c74717e23c2632b8f079c8237ca782ceb519b93c0e71b805a9e03196433f475186721d4277fc4f71cc13bf602d8efb8cfa199277cc5851da93bde18a84991cc53bc61c08ef0912312dc4484ef5865604c40334ef388ca0ff2778c325096e0aea6d3cda705513bbe27d84f90ad9377604280fd1bb93bb60f7809e9dd71b943874ee987020af23a3c0770e8d3b9e70586f69b670c5c18583fd09f636ca772ce490ada13ec1854ee3862e1264157836f06e239242b684fb1dc30a6c18a830a89bf0c9426f4edf865639b24d2ced913493afe14b8ebe9dbb390476dc11100b53b6618a8ed09daf05f426084809dab08ac2d84ed3803e065a768c4a31c793b3e11581f89d573aac0254ecd8dae39d2765c1b11d463994026474780e61d1c59449a5934a314a764c3cd0ad91d1e5438e690e8e33f62988cfc8e8f00c419687469d8f17bc2f08e3f9c9238fc2b64dd981fa3762762c0351d8704446f4c0c51bd2016a726ce4d0dd53b06721805a9d7f04441b68dce8e8f1d1c7368ebd818a19aa75dc02b094614fc72d4eb9862a0b4c2518e629d6f1d5466e4eb586d6373a759c02b09460ada30ac2870b8e1852758c47509993abe19681d11cd93ab61ad838e9d5739941534e8f876a3a3a754ce0b00b53a9e32f805a89bf122426f4ea58dc21b52751c48905513a866d781890551137e15484b70daa1b8415f44dd89be062426e4c979c82016a4d2c1c1192d268e18a89a3134a13ec27c8c970382314c0158561094615b41b782b69d3f1b8432a4e9d86ba022a74dc60508453a666cf80629d2f1a0c33880629d2b00c45434e9386f20ffa748c6d507761a52747c43107b536c619e8db09d1b16342544e8b80760092744c4b1058d3a1e32a86e10579060e05081830c9d12fe0be84be9d0b0d9c1534e8382f60092070c3bb01c13a062638480894b125c252856c8bcf0f2c2f34e7f896e0afa73ec2bf1cf7148473cc49b0dd139de018804a9ceb0dac1534e7387021d2a738c03100c539be19c82c6897f124425f84809cdb00c40324e2b8676384e020806c9c2300c42a74e058b8e0a1c11f48378262377400080628eab0dac6ea475189860b223a5c03905791d2667e874783a2325a3a2c3131cc51d062228e2a8e770c6c35c473986360d2a2f3c33d0bcd1cce19e8e128e4716441bc471b875220da25dc597097512f62cb84bc854f0a5c15342a5852e0a92154c29705510e1e2cc83868b57164c2d546038b2a180a15dc29905750afe14c82be83e3077c0f842bd85320af2369c1e91c211b2619e8e048d3f1b4c34f46498e821922327c6c90c9d1a1636486848ceb) (ReplayFast.packedGroup 6 0xc475e4e71865639c2834c1091b49419e2299060a0c703040af503d80821bfc81e849b05da147a824c0391bb53c060188f0090ef21dc692cd2520c62cf4190834b0df61bf472086592092384454f506586060092831c8771a4a01cc6048df320be390418f86fb1a6e0d4429b84571a7141867838350a0bf3e54604505d806e04ac0314e999d32012a82dc03106961bec37c86fd1c82367c32c805b00c6012c07b9059824a02e40ba504980ee37cc604487786b20d5c29c854b00fa01d46048b3d20b234dc8248876a0b3115469c471f80161c7a82bc01703560b2273dc3251cf60afa82ac6011159414e01c8ddb0dd619d41968064a0a30cbc16a803b0591413e23a84ca9d3f18042d388a0809f3a7c027504d864200c41a58f690099412e39c8f691b5d41260e88ca6a08f00d46d78e9f1bb5411676e866c826b021c09a80eea08705ec0c95041894212542b6503f9bc63b6a81ec33b0df21bbc208812500d93f1e2198fc6a07707447eb5039863e0c74699503780520ad27cec31f1d0a37947ce44bd88e212f27adc6fb0df21bf436b86e10cb23d6c1544e1580b20f3c11d8e148e970c9c3a54e3d861a38f2454c8a91b7540d60cb801102fa07d42b64f4b9ce600e47a586eaa0670b747314f49861a0b3c1574f0b876a1bbc6cf84371e1604bc0178f488e971b846cf80390e96018c1bf8e12a06300c40538189009940be0188ecaa05b0c5c182850f07fd0afe01a82be9dc713047714e6b81ee39aa815c45510613c960868f24a05302dc1c75027861a0b3c15847138e260f721b1c08906c5409625182e6a0470efc22d8f64a0430b4471e4f1580863c5280fc14501e940760188e7ea03701f463b434f88a20d3a80cc74700fa4062809d01320333a545fc4423877e0cdc211501780e62cc280ac0fd1ebd404e14b9011821e3ad2730c29d1cc1403e082810f17f14036020833b058d402e058839086a70b1c1a9833708d93fc67f886faa013325c3464e159c2a03ca7c2c03106423e14025500786260ada802c2bf1ec20d2a801c1251b2940061908fff86d6114c6f34ffd86363fee22983489ff311041a44ff7862600a415b4ff5864e1d2a7f9c36b01413fc67208fec9fdf0c841a44e71826239c27f6c10f00b53fae18982ae9fd317d42f984a69fcf0fac2c485f69fcb107414486129fc73f8c5808b0b090a2c327f1cfe30912122c5b74fe3967a121c59d4f5587223d541c74fe1871e1c6a7efc4a51fbb00ac15b4fdb80623a640264fd988720d227e8c1e903ce3f42057c11d04dd02ae05780ab00493f5e190866b806219ac0324fd591ee00c44654fd3823a17b41fd4fd1823a17b41364fcf8df20d2a41bcd9d1b3e0cac41b4fcd80723eaa7e5c32100cd3f2621c8fc7863a0d3a7a1c321069522a66f2834a914f03f46ea48a58ae63d0a451c031009920e602182c88e3720e438d88a3073e0e6c45348a3914a0e94454471b874e1c6c1d088a29f7f0da46dc4c8b9916318c18a889c9d53378c02d4413824a0dfc20947139d521c4a709c1250849322e6458c75061e3afc63e4c8b9c26322c7df4fc586da3f061da84331b73044476d8db907b5384e7098fc117a1384e2298f911f862e3c1788321063a0c6c5858c8318d605147094fc3810a03e45f84fc1864201cc5854fbf9f6231f2645c317113b2274645440180720afa1fdc3fb05ea10027dec4450691382607c8e089f7736dc1ef4fb98c021042747c1190bf9395e1b48e8e8e230a9c38883da814f00c47368063009a012c14080a71cad3ede21c8de69f6b3b7437d4fb3806a0af27d8c44506ce379a7d7cde5054d3eb6081805a913b071c62447518326065c2748dcc8b830f2c07845bf8b7e1704185463789aa12ea16bc2d700761d422eec29b06260c2a2bbc5bd0c6e17da1ebc57707ae1772148c61d04f60a4244dc5290c2514ae295860e91330c34731486d8aa2157c1bc4869913221b443584d510d1226644d84db09b2226244dc89d09ae226a7d5c32106963dbc0324e0d876a38327d4c3bf067a0c2a72dc02b1cb53e9e18f834a9ed70a647b54fa5806a3e8e7cf8dda9f4319343744f9f9ec21ce27cec44b068d3e6e2e783f68d6b0bf46f784230512183a34ec69d0d691a6e0d9869b09191c1e08c83c507f11a6e383869a9f330c141fc4f9786363e562298f909f27116c74d4f9186923c1e78386fa9f1f3e346f08f6c9bef382c6fb4f8d821a016a7c5c65903393e2618d8f8788a606747c2cf6906913e0e1e280f29f0300d42a74e9b867a3a6a74cce990ca93dfe32586629e3b03f4042805b0cbe198c370867b057a3c741cf809c9e4f3a3c1da8f269efb159c2804f7b8056127415b4e4f9c9e1ce27bcc6890265393e01a8e4e9ee339047b88f778df60d227bac4fb09f20dc47b9c36f0ad93dc601a865f0cc61b8432c8f7082ef05dc0044f7180960e7c15e4f6f8cea1c027b6c44d06913dae6ed84f30dd93da632e87009eb73d6c15f4f67810200227b2c5e907ed3d8e25180109cb7128c72d4f618dca1bf27afcde100b53d7619f84249eb7135c6d74479853a11e423a802505960b2419b8dec9eb3116c1fe4f57866e12c27a3c29d1e8d3d5619b82c89ea70ac41638f5186de0e3a7a7c0010cfd36fe1b38dbf0e220a9a7a6c039064e018a376c6e50dd93d2e33a8f0a9cd303247344ef785ba))) (q (q (ReplayFast.packedGroup 6 0x269432f86d50df2042c05090af1f4e24dc231898091a7039403d88d30a6202824abc1c51235234e0e28ff11f4e260241bcfb9124d1a0e6f282a885df25cc1774671839207144ab464b81ca0a5c0f281e30072191c32f8fec85df07144c440e592f225cc4d3805f123e0f1402c8317052e07940f081e30a7e26cc07289a1134a028427a81d1037a1a8c35286d90c961bfc01888d3014226cc1548483091225744e881ab20a23e9c3a340e5852e07940f18039001214c43718ff280bf0a5c0f281e100be040441b89ab065604c41de80e50d0619c41778ef5037625e241bc97300be04044d3831701ee42ec1df845d1bd60fe42f4836513820184071c07d0e8d018619084511bcd017e85d829703ca07840f18a1300b600c4333865f0cc639043528d9d106e1b6437d80dd01c6018402f82ed076606f44c6897313120c5c22e88cd00f22604153834f06ca3d944ce50bb83ca078485e90bb024e016c6eb80dca1770a5c0f281e103c6284c02d86670cbe1a946ce80dd01c6017c85d50bd81f6040449d50bb85da06f449b50b9878a04641fe4fb786d63eda85bc6fb216b114c7f7503b8bea3b8a7f9cddb01413ee61548f7f9bca3e9a79ac5c90a013a5e21a8fb89cd7163c2534a1383ca078c7bf805a93a3009c0cb40a19cd62744050805b0cc619ec0f281df1fe5028607b80a113ee0444082810f01fa281c4a889bd12620c3c23183c507fa17d45094e6b814227dc73588eb1e6a041474b4f3580b639ac47580a113ee198c33d802905b639141b281e503be027c0608e9780f22542735c1e503be39ac5038edb0222198c33d80c5013539ae01881e503c23cd44a88e6b07660f141df8931141203f4071832b02623a5a79ac105214a19f43328df29cd739ac07b80c51e6939ae05089f708c600c418681e503be0fe41b280c5013e19f432d854e8143028437e86591cd638444754e6ba16a40ea050c0a1140e42d44a890b913a20c841898349085e10e450483bf216e07940ef8031018a153c32b8e410cf2016c735809ea1730c847e790b512a20a5c0f281e30c8e00c485bc07711d542d60f281df1be60414331867b0182026a858c3bf08ba0fe2050c0a113a2387e1908fb092e707940ef8edb06da387a050c1e503be42c44b98edb0222198c33d80a106ca3acc50950b392e642c60e089989427284c0e38998885712742154e1f8222387c33150af854e39ac02d50ad86420a5c0f281e300620d2c3278700a14f19ec34750a583ca077c838c0bf013540ee03b89509cc70b4c731489985b62262812cefb01353fe61e18f2a9e6b07940ef90709e2300d402542bf86360afa771c3c502360ffa6dcc13b0796045c0774cff886e0ed46dc4b338912369a549c9a315262ccc03d8cfe97fb08b42d84b3396662ff44d1807715253b461908fbc9667268c549807116663b361908f949d8b114c8314df7865e0b1a674c33706152e9618b83f89347268c0188b331bee2e924d1c9a31cce33a270ec31d1ff13866017867e9c1f04347134df793463a546744d158616344e14f8e0e9a1f3b3437d4d0781f23cd2679c2e90691328607c8f1098bb160c2d643e185360dbc1f08e18974b01cc5fe49a393462e9468949c385b2270a5d2c1c71941270e24e8e3c934731744d18cf313861d1c18d80350caa367c3708fb306fe2e945fe8df71a2a38746838ee91a1e04f45998f41194138764d18cf313861d1c18d86590dfa3ef26fbc9a319e6270c3a3831b0cb21bf46fb8fbd1a0d37de27b89a319e600d44e187470caa1b845d28bfd062a0a6c6fb8b3300ae3ea470e4df78dc237dc70ecee91a1d37de1df845d067a1d2a5d2c31b0cb21bf47fd49c39386343c5d286eb0cba31764d18f8119e52e964d18cf3138b00d477449c3974a341c19884591942270c0e08c5c93870efc4d18cf3006a0c544e289c3094615847ee836f1dde153c2ee865500ae1d2c5994ba593463b1467949a39346341c5d287471a23111476d811106d237da5d2c9a300fa01d48528b3293471514062874713460cec19c8b331a2a40ec65049a3a14e42b418a89c51386268c68882d109320acc005800d1dc60b224d1c9c513860dc477783150536011c5d281b118ba128c768902513452e963a389c513860dc4777831505362e941858e1d1ed242c25d2c059215e03f45d250b1877e3f2468750af80ae3b0459950ad86de429e75990a718b93ace18a8eb2a15700a416982b0a09b06c482650a981260142853c1c1194142965fe8d071f1a198c32c8f0d17f9428e1908f6ca1430cac031509f8062399a734c1051cd1427601c8f6a914b0d6c1c64573876a33aa0a8c57302a22292741c29d008a3a0a774c3231dd1426e088810f1511426625683150951425e05880cca12b1adc13745718ae2136c11385aa99b307040e58cd8a127068c0d945738ae607c2848c1c717b1423e0e5908d83822f9a845c1c715f942260e38bc2a10f016402b908581fa2b8a841c1cb038e3112840c11d20ed41fe2bf85aca0fb187483dc5b70c0541e624d86ff069941de2f683fc9d8300c4760804ca0eb16444205025803600340cb853f204908ae2418da683ef08ac2c281f6a0e7192435581d8800b001403250719dfa026a837c29d053e402a303c607027e10a2836c0390e7e376a835c02703e6064a262c4c51b8117ce2f9856c9d7b) (ReplayFast.packedGroup 6 0xdac0c848bb867622ea48fc673004919de05f8d0701f2021433b440f82520ef4207491b878a03c2483cf390615240608d83fa81d70a14075814e85170a2c0b048ff81fa041447cc111170923ae0078ed291bf079c0f5819a91b3042c08a8c18917f07140e48c4487bb0eec08183dc917b2a040e28a909177167c2d08041059922e618b902d0a2d22de088810f17e522ce18f834e91632ef421f8bc090cb219462d81c51899227e18f831d1af5220e18f831b155521960e481c1193d21564ba81c1133520de61e843f1861209e219844b18651d062cf82cc8ce30c5c772452b863600d47ad451d97a2144e0e08be4899f0ed427a8cea87cf02fc33f800101350bbe01a8dda842f0c7c18d8d4c83cb07b40f480f283bb110422b8d7c835b0f3c7644191854e37941a8414385ea0c1428b40e99f1a043472086fb0e823db206dc441063a378a034c31f1f61017e02f806901b623fa06ec5a70761036e034805f052e14c42a280db12020c7c7d386fb0df2390436b805b054e03dc1b288f909ea1a541d983d3120e0c5c2fa83fe80d7162c0fc4069936614fc298854500d207942a18073123603a446c8483002201ac6e6821101ba279418f81911c56050c45f4191899e06b206ec297137a24c40858143142638ac475406b8a7e150c4d985310a8a01a40f280111b9a1c7c03981e10546064406e85150a1e19c42f088df13ca0c7c0358e2b128e0b8c4eb888309b62192035c31f0022162c6e6871f00ae077403583e705de085c71f43e780ae0a8418583c5077e0f9c413814e81bb26cc298854500d201cc29f81e50e3e150c0088dcd11c201b406e83170a2e0c1427c88df13ca0c7c177820503f2164481683f701ee0c662178ea885df0a8c26681ad054b0b9c16441ad8546251c171886883231b4c11f88e10b9201b428b831701b903b60098023032501a62a185450a6214fc4d9829700e60a9428e84830a1a14442898855092a237c074883700d209bc07b811b142622f445b802f067e01b2034c48301d220dc11c806881d30a5c71480fb127501a624188df00ae0a8c0348e2b05c6132c0748e2900da20dc18c82f905f60cfc11d89d705de14ac4f489fd13ce12dc300889e81d30a5c4ae40698906015c03580691c5220dc0a080e901da07cc0c8830b116206b414e904e90ab3964152451d854a147472c88df11721c7c714806d117a052414288b70bea09ba152c29712a224dc4a1899d09ea251418f86fb062e17d472086d70d7a016c15383b30549147628e8e5910a707cc008451d80ae078414b88b31cb2237c45c88bb007e05ec714806d032e22f4009826f0a2a143c6e2830b020a21541d9805b10a6147428d8ee691770a5c45d80f7142600bc71488bd00d922ee0ee826f104e17d410c8973117522f607b805b1c821bec4d08145023622da45cc33f11c217d445b48b3916600fc7148e590022099413188df11c201b445c8919124d22e60a280ed117222de082805b0cc6390433d86fb214a22da45cc317117922ce0ee88b30022099413188df11c2209c10c88b912333c1c7d34827807a38a40368141015a051c49988c3125e184c30080bf020a209a470c2f105fa145a46fca1513ee115c83048b383ba42cc459821911be03dc47048df807a38a448c8141010e01b417d80ee91b3369c08589bd1f721d1a45fc957123d22f623683fc916f237c46c48b183ba3ac44bc8219059a22c445e88bf11723e9445b4837906e24c24bcc5a1016e08624aec02f020a284a074c26b01d209ca49dc02f1425246e49d81c5126d19c64f2891b1331079633889790382257206ec12503ca07844f28ded00b6197c7208d9d0df60374503891b863e3e3c4c481c5134d23ae4ee803511d5246648c81c11235281e4fb8a07126205147e38a089ce7120c4694e59a1660414470c6b911c1260637d834a91c3258c0e0898091bf23847e388de8d730c7c35c4e2983ca078407d805b0cbe39046ce86fb01ba3bfc092806d067e28247d389e69bdb042c08689a69bbf0c5c2fa811d1bd527061948e58916b07143a348b39166070445a494592e625124d9c07100be270447fc8ff038a23e24a3c9b3128e042c35c49e58e8e07144c049d78d060bba4ccc9bd038a26624e0c9c1062e017c2fa85310a8a01c406d89011f4e3ee437d84831c821b5c28b805b054e0c1415246838d061ce24e0c97300be01c448349a19f4e249a4cecfa712851576192909c88f3157423c460d8c1a4252303c3271e95054610f815088bf117c30341e3864e39ca0bcc1e302f111fe23f8f34931b009c821497f84f641f2200c327080124462328fd28bcf04ec2f348cd867e052403646bb8c7e377a351c0b11ba112fe27e84be8ce716846f640db8142244202fc8cd01b613dc050830509e2017c2fa831703c2078c2a286bb03a206f435186a50db2199c33946bb93023e9c37d8e410dae19ce02d82a7054b03dc71440db80be17d418b829703c2078c28b84830a8a14c4050832d12fe074427a81bd0d461a9436c86670ce61aec152805b00ce036c1b28ee3106d25fe7dc898091a704146d348cd92e623342a289e4919b25cc4c481e103c614c47a180a10df6074427a86a10379192e21783fc85df275c072c6830695017e469864b01ca071407282ef062e017c14b81e503c6233448d897f006201641e286471426)) (q (ReplayFast.packedGroup 6 0xa5c3278da71b9e023c54781c514fd023e02d86630cb2197c2bd80311d8239dc04781890185193e772864f021e2a3a327c3211dca0a5c018810f136a26e404682a7012a024473b866b193a068632b8181836e0022046c031052e1b7c36b865d1c5239dc4518181011a193a061c0c3034135f601886d50dbe1b646cf865d0dfa35f24f7cee50a66431c6d3805b0cbe198c7208d9f0cb21bec7a189f313de2ad46b9832d2061431e2998ee5218e27cc4f78ab51ae60cb466081c103a238a433586d7012a0a9a863c5331dca0c847a186fb0df21bf436b8d9f0cb20aa4153848301fa025473b8acf147a29fc0e081d114d6019c0928700a18b2cc40e28b1e9fa73b945ab8d0f1fa5430e73a836b018a399c36d86df000219f432e809f00a207bc0c3801116192846198845914213dc618d8f70a1830c141ff50bf863e2daa85ec31f06362dcc16b8b4a83430684239869aa1771bec7fd50b79c6e016a752cea503c542ce1958acc9c73116471c50af81f62ee24cbca43038229124b8c997038225c2856cc2902062e1a852c1c1163139ce0e08cc88c97192c2418e7305512e2e5c581c117293d2e07d8f4b00b5427666581c118fd31b665a81c118d942565f081c1179942368468bd29b87370c5354a5d94ba07045384fef95fe07045884d7d9cee0c847f78063017210bc6be464b8bea0c5c8218f7f060a0d943258190a0fb070466a50438bea0c5c28b502d979607045ef5025838229da801c1c115d13fce0e08a789fa714cc7d38b729f77112c3328db707b93ebe0e08b1e9eff17d445c4f65825e3d327acc3971fe91d3e116874e9e97390485b4f3983ce07ac0c94ee58b6201c47724f0f87da0dd2772c5b100f63a540e382eb1e7214145ef4e738db21bf47a14e3180b637867208dbb8df63d0a454d0a31bc23e32349c1cd1dc916c674a81c700661a4a2cacdad0b62160c1ff4033806622a44f3859497b3197473b48a9806601d42ca81c70396407457e459580ea071c175909f15d100ce0198dbb0dbe382c4548df31eb100ce45480330b2922a601988a917b131362f6811e97b30bac0e38a7d1b761b7c7058df3148922a601981c717b2279c45443e793fa0f9a454c2eb17ca12146dd88a90d061b541748321063a2f746ce8ae917c638ac09281451bb22dea5ecc1c700663d940e58c49020a3c3a380c11b11d617f2019c0331bca00cc380908313cf39cc00881ef020a02fc73f8df300024092392d00902bd1c060198f588d4f071c5ef469385d62912019c0330d2614cc0e3891915011a4e01982eb097b071c5224033838e00cc25e89191f1214cc65b44bd838e0bac25e8692898b25cc39c44bd85d63c545ee4033a0ce3d2c02088bb006607340e382eb098a38ac25e86938a662fa225ec2eb1f4e1bec72086d700b60aa42418bd90022079c4298b9d01fa2dea019c0331eca3e240b1c1c70396310a019c53309a63d2c02e81c7057238ac0928f650066072c626403383963e9c37d86ff0dfa1c0436b849b0cb21a4c154867f00660324718845302c608840d986990e4a1a9c25e89e704ee075a7b2c1c703960bac5e14f59838e0bac5ef4f39838e3ce27a5c2eb00fd3cf60e38b209e732ba4175c07305d514ae29587389e6b072c0e38c4c9e47343c4594f1592e63e9a77fcdcd03313ba636d867d01453b9e2c782289dcb071c5384ed380760b2a748ce911d093b2678a838b05993a66279850a9cb3118c18783fc9c7f043c3a34acd80623a624ebc0fd15b90f5622583dc85d70f5456681c705d6275c59143d5959a0f52053c6f90dfa367c32c80a69c53195c33680a6959b141403e81c700ee427c53b4a8d86423d0c7b7806694230efc3a54911838e073458845059a1e3d0a175c0770a0a0bac2a5909f1bc916560e38cbe8a0b0bac1eac1c700fa2c5a1e9c07d16a90bae2a382eb064222a41e981cb14d214dc1ea43d385d6151c0bf8537039a0c84454829707aa2b3454684f31e861bec72086d70d7a016c15383d306ca244455e43d5864222a47a190ad0df61bfc37c86fd0dae126c6cf86590552029c282859514210bae2a382eb0a6e071c0e68e3f1b760a9c597836512210bae2a38e290dba1b7c36c87311c161bf402d81c7163a2c6424288a906a20bac1ea850a9c7f3dfc5904e299b763a145af4ded8396071c52d4de5838e29da6f1cfaf069537160e5908a9afb04940ba4d7b9c821b5c8574ceb80820b1a64fc359106116562ca85970a3d2f061e2811b07f92ef61b68ac0970b0c3c22c8f22955703f402d4a158396298a509c0fb02bd24062f68900941317b42364a07820203ec5fc49fd83de0042390c1191235023e047804a891b350460e8cfb156505e60bc8721091908be150817d004907ce0f9822e93cf0c7c4f349f7863a362a07fc0c501fe02724f4c45d077e1cca4f3c4f30a4127967b08ee893bb16842ce842693af114449349bd826e3a3a4d9c6fd1f91269e6878fc89343041c04e499d89e60c9434a4999817e3a141b681091e792626742836d02123eec36d497989920b324b9c6fb0dae0a9c37e86590df21b8418d8fb307363c424aec31b1f61255e0be848092a300bc8014947877e3d62047c08f0c8d1c160608704928b122c2428bd0928709640a8470586d61c1249dc2151267081406649318422053a497c231037903ae05980ea924f) (ReplayFast.packedGroup 6 0x6062d88997057201c478a848d149a04142b98a9705c63b9455a81810456150c0388a77156614647cd88b48ae701c415c8573155e396c7e7457380e22acc3538ab500e237cc27982990cbe26742b9833f1561267627982990cbe1b844ce85731bb60eec558802f146a38a60a2806c8d4f01c47db448d9e2a16c415c8071006a1a9c019848d1c520bbc3718e410dae3f4c02d88b90bea38fa7e9cdf31d0a3062789c2e51eb91a9e01a85b11e2639fc3534f139e2a16c44cb82b900e23c4c794848c9e270ae40388c011e26307a78ac5b100e23c5429f8fcf94ee071c55a4de580e237927aec02b06260aca78accfb0b6214fc6bec6a7183d29661e581451eb916c66be85b1064a3ffa2d8cf1500e216c452a8f230a8629627cdd04309f200442658dcd10d13b2e18985610056401c24184970a1639247cd4d7d9d9635f27dbc2b91e2535f64cb82b900e235f45248fb714aa01c425e4fb79db214fc1724f87986a071c5f24f7798123dae0e38bda9e43071c5f04f1385ca3b62323c3170d2d06160c286469bef10bc7bb499780e2265c6fb8bcb19f6298a6fbc32500e235f47ca8a429afb00d47784997932e35f46fb4ea587823fe26becea5039607046be8be50a7e4232778c54f1ed23e9a6fbcdf7205910460948d07077a10426fbccfb132f37dc7658071132d3b2e1928f94957b2af402d4ec19f2a295275ac499055d3a961928f869d473e545244e99879605140774e299cfe307a6fbc0712049373e1928f6a9afb06c48234cd585320ed437689c49937174c74c404f806a06c40278dda8227044c2ec83de8b8b17142804c939dde410a636c5ed1dc5312e0e08cb6881f103c6834c4183822fa238ec1c119851c5e38b86648d0b169c82a440f881e1a1438e4bf78df63e9a4d9c9b31de1036e06d8df293671b944d94b3383962cca5c0c5630bf12cce0e38c40965f2cbc0e481c518812cbe62781c119252af672090ba8e2f36dc72b4681804e3ce2208c6810e2e1042529c457068d281e08690ae907b169c41e4a05820a2fc2239c11108e5017e02f8c49038a31624f3c99512df07044b748b99c821b5c02d82a9054e03dc45c494b932207044b5490181ea03bc08b823e91a70c7c7ff48418912234a34bc5f51781192e2f68bc08be717942f9416382c631b20eec44d03b9113e2278d5e8bcf041407e8b808473291c0e28a448343043c07e8a30831f367c7e741819d7e2aba09cca071742042c5c340c388a20372047c44701b9018614b808f0272030c75a8ee5201e3b9407e80f7020a2e1c030807b183d01861908ee51d7e30a41e282a31cea0dac7db86d900c2379c61786fd187610bc7d385ed120230e4139859110823a6a09ccee5052e030c7898af6818701dc047c2971d6a023c09c8ee5213e030a09cc7551dca427c07e8a3d027201f455a41399dca0c8473a836b1f6e1b640308ac50dfa2b447d385e7159d027e1968acc811f023c7728a29013e279c57b409f8eaa3b9475f8b61001203dc0878b31013e01f45ab409f9452430c24182a90db619f47dc8b73068a28a42698e67005e000401a8b4b067228a415182e706d60314164809f08ea07bc7f48272812304e411c8720811f0024772808f0122060453580c31665060681780311cfe2f4a061c10514a9024677280911b4e016c2448e410df63d0c80d40919dca370c817901b01ee0a5c81780311afa0a9c04880951fae39dc32b81811895023e26982a314522c347f181b11d463b2c6d386dd0dbe000c34b865d2152063a046c1251599002632583d30342030c004405f8382072464d400980123afc6b0805f00f62af202fcebf006239fc03e8c2680130c8475f80091ffe309a004cebf1dca0c8400480771579002675f8a0500be0a5c018808f011a0a9c04880951cee19ac32b8009036e3322325c3d301863afc5af43d383420f4c061894b00ee0a5c2a2864b1e263072325cf430df6390402d8df31fda03dc3258bf69297030c0d083d3165e017c772854512962acc60e8105011d252e1908f430df61be437e8e410dae367c32c8df30552294c4a59030965f141403e909f1565283601d82d51bed0f4e06183d31d2a2bd2505c2a9054e22e6241836511710f4e06183d301860a5c5059011165d282e06181a1062e17d408e8deb134e2d9a0d0c0c31dca2dbc77281a11ade427c03d8aca83433b940d08acb200201dc61a41a18642283450582970062023c04682a70122025466a8e7703423f5a64ec8bf0e8d297618d834893df3a9473a49b9818a0dac41749b59fe62992451cebf1445193e7f781c503922bf20d3ca5d038a072452d4179820a043c523408f852e023a061c53f018601ec0d38ee5052e05e47898c1e82f3030c0bc81a71dca0c8475f88a30c9e3ffc61448a39dca404a327c0c3034e05e41908ee50a663d0c37d86f91c821b5c6cf8df300b60aa461c80fd09062e1c8468be70e02074479041a780ee030a0bccee502f201ec5ab41799dca01dc57b90bd1ffd030e7728297018605e47898a5482f3030c84f8ee51d2a2bda061c07d1fa63b9406181a702f23afc6b141799dca0a5c0478ee502f111ce0878d04834f3afc55f417981ee0c8414b80311afa0aa4153857b012a024473b866b0cae00242398185036e069c0bc40c39dca0a5c4f780c3156a1d1c087808f9b4e023c6e740c39dca)))) (q (q (ReplayFast.packedGroup 6 0x3abc49c416182c2017a297c107161631244ac865f1b3e14bc757869780f629a2083c107125a058463e884b0d2e2f42425c9591c821bec6458db900423944425469792b2390437d893d1ed905864ac8e410df624f464585f50d2e046c6f5845908b62f4463a8a53191d041e0b08c4912d2256472086fb0cca1a44331867b127a322c62c807317a201d40388c7514d2248c083815b0691248e49e8fbd18f9233609185c0820f041c19f83cb00b202fc0b2842f0852381407a8015004202044668e510616268427d83651242183a0b0c1611091212e4918c8c82c3058462c810f12b2199434880751d8a31d20b0c161109301cc5e84161989225a44ac86650d22322c082896f18fa17d434b811b128e3b8c217884b191e31740b08627109125be4ac892d0cca1a44226807120d229a24b4c3cb00b2256432f8d9f024a0514585893d1916019c7a681d118d62694646495f8796016414e8ce892b33b6c63e805b12b237cc5e8495981ee322c0878deb0bea31624a9cf750bb9253e00580451d620aca4a5c13b1d1d25260a284289287389446a493d927a2c2c1968c8d064214e463a493d927a227249fce631d1a42aa297c52f191924f603a8c75063e24e62988c8c925b01d463a4923863e3ef2490c317204524760938f4c922701c4004490d8c4e250a0dac1f10d3a06d2484c4e50b5a16cc2aa8205099923ee5fa8e9519c1039e27c8480816702cc0738e9c91ef3cac73148f3877e3a6c6e986c891ab0a6c1898fa8882b106c20a830a918f128c015819681170d8405a808a910300c4850452d89ee32a215fcf9f057d09a62968269020222040e6897a84d3040428180d10aca15640f481e704d204742fb826a8a5b0404296892c9103071c08048558056231a296c0d102023d0c37d852d1fa207340e3897a8a5b390408081c71db6262a1eac04106760b22138c881037239ea080c10110aa14b406881e903ce25f40e2899f04e209a44e5826b11aa03dc08b85cf13aa016c7dd892282033afc42a83d501a204044d481e50a6224844df88eda02a3e9a080c85501a204040e2805b1c821bec2988fa713350f56068826901ee016c72086fb0cca36dc7a1807307a904060e28101022a24744c581e58232079242ac52d139e0344415c07300c109a60f481e704d114b6415852d1e72279a415c53f0a5a2154479817f129614b442a88cf11e605fc41580311b6a196437e8fa711d923ce19080d103d2079c49a8959038a257c138826911aa25a407b897708963aa2415c935105523560f481e7127d233e03b80d091970c54465485581a201cc296890d10aa24d447b48cb89320b4415943d581a207a40f383d48a5b00ac49c852d11ee21560e088fa87ab09c413582691212173c2f5811712260f54479452d919614b44ca88cb0a5a00ac4b7452d805600a446a88cf03a223b4296885491db14c44768975209a283a467c8cf12b214fc826899091ab0c84015802903d2079c13480f700b6197c6cf8e6d1055232e4658939005600a47458fd512be043c6f448cb805600a446581c911a909c60f481e70bea0474138493980e60342388c2e90e2124b60e388fa9217072c4f3456b81f23b12068c56b01a2242c1a28f4b00fe23ec34081c111ed242e2b580d1127224f46f98e410df6242c49690a311e5242e6f98e410df604940f481ed01ea0f2c4a489091f8e242a4a4c321025e3e3c501493d820a24f249fc5eb04d524e6068856b03d207b449c81e5078a03dc07a8125127b37cc33286911d8924e676688f2926b07ac0f384a3033515ae2b5893903821a0449a48c783d6079c719456b81a20ab61a2807e81a30d142ac82010ad6083c0389067118e0ab449e80d11dca253c29f837905ce26e2416c6d70cba3a82156c345055a010449f818112a624e40e38531129d0ab603888c70402083c068829b00ae07ac0f68025005624d406282ad1292072c29f894e9057232c0e088ce90530c541688eb4855b079c0d88829055a20aa414c1b1105206344164ee99be6041405f8cdc9d1707040e4897a9cb707ac0f6829d1d1507961e281e4923f010419d829d00ae247a675c0c900a306c4028491f99d6415c48f4de585ca0ac2687c2d11339285650a85dc806724640194c539cb6022a50ac38f0ac63df2285c4830a1500ce6f281811a1e00cc05f81051be6198c32c867b038e32ec2ecc3691e6d0f9e75683fe806702fc0828df30cca1a440198c5282a311ec2664033885e38ac019815107ce0efc28c8503017e04146f986630cf6196418981451e6e0d941fb83f9023e17b42a643e78a3202fc0828df30cca1a44331867b0cb2199c3988041067622ec79b836507ce0b341068c5309e610bc0e58ecb087a31ca1f3c33b1c56140c28c8057016e0e3c2b1856706be14042ee43ad871e02dc71541518066060403884d307ce2a9408282d1067637cc67586630cca0dfc33d86f11b6e285455780c106d2112405183ad07be17642e981cb02a128560388181154a0b444ce8a149cb7158c28043e787ce0604687c1c71959313662683f687cf010419d803305a20b240828df30cc619ec32c84e307ce420a21bcd67086e35b24cec49d1eb900ce48c8071133a071c0388032933b3b9454b40338066328a4cbc1c114e522d60e38a728d4f413c0d581968b630bec1ff45739a1e3e9a246cee9054d) (q (ReplayFast.packedGroup 6 0x1ce47b08ff48d1736743458106934b174c706496d836225b24b7cf1d12dd17a62f4846c8e4b0cac39249a19b3e1a5403183b31c25267e09790b2921b00e44868dda9337284432a44079e9a3fd42038348932b0fac1ba471186ce1c447d84935862e0efc2f4892107fa0d9449a4991894a3f7c2b685910335122e17b8f98890f122c2438d2a931707442314485890a301a1c9c419072508ce0718233170d25161518945090a30d2191c32319a925de056814f883a053a242c48517a612246044485890a121c5e34975831601e24b6c1311fb525ae2f0850f0bde345249ac0f71ba9247618a90aa921b3d847a148fb9bba366c73845d99dd6395a05fcf8d0cc619ec32c80bf020a176247bd06d12392206190805b1baa3aa4440865e852b136c0c5890c852709fc6e341fd852a07f414948df85f60bf42e64849805225d2413c02905a600ec02a4749862e23da39fc02b12691bb60aa8180889b1134413413f827e27a205ac0b50e910fa608089f087c30fa41f0447f865240f222fc8df206904e627a86ed05dd038e071813919c90ec606083b0827304e480c40e382721d1c0718bf908be33bc03a807b16622a3c743819d0086195c32a8e4114223e3468244739c6e3e3222fc0e317f204e43a3807b151e032416780cb0a961cfa071c0e302732124672829b137626dc239845f17f204e45478029007623ec18990ab06ca0dc41b78453018204146f9889d0cc6049433d8ca1013a2e840408059078a03d40128f4708fe0c2c4af833b008604bc59847259e163a9a09cc96b08be2fe4064845308e63e1470e8b31008638ac092814502721c924b5c45f1e0e2fe249ec58d06ed1b4e0628f8488bf23ec22f8077151d117e80b884919ca11cc49e804308ba0efc062833706260c8473b8acd0cae19640928e410dfa2aac02d834f174203dc549872107fa117c369493da02e10e418e83490dfa196403b8e11151d11ce67784731f2e2fe247dcd111a0911ce2398cef11f62a3c491cf7100b523ee2398c9700de23ea239c473201d23ee6dd8b3088e723ec677893d151e03dc18d8473078a04d40388b311246010c22e894b02761d2439089699c0a109a49ece4f19dd24b632c86fd069523ee07e8ba090930f4c547882b17f221244158bf907a62a3c0308e2b024a23ec174831d008605145d0813900b6197c3318d9d0cb23d3c06f48fb90562fe455e882b201d22063708f5890933e2467746698642248a026c323006a10e44b4404380861d1c3348b2d064201347ca807717e919a6038804c8a7b398c81b82f11d11013629e804d165a01cc6f98bf48a7b390437d853d1a16010c3a38fa70a62343205dce410df637c2026c0430e8e0c840268b9f0cd22aaa026ca8b00ba010c03f81550e8e0c844d589af01aa0d2c01886f90dfa367c32c8e6d00c601340258281044a068c05d837c908f0d2c7b48e768087010c680807d17ea01ec5458f8d0cc6196403a8f0d1659207e2b3855506ed0cd601c8ec28087010c03e8bf4829b25dc17740f981fa1d52021c0c100862e7c03a8b2d024e05540a680f9023e055440f80cb00a6211a021c04319da0cd4670807d16522fd219ac3351516010c676803500fa39fc5fa473f95261c5e22a8c9e866b01641e283350bba0c3c4d889ad00520b6c1588f751a1614f60e38c98866b010c676833506662cb4686853d1a12412437586751e82326229ec7170a7a342a38bc9c30396315a021c07d0e7e0c3c02c829d078a0cbc18589b1135a23ec02182c7058a002c022847b0e2e13fc2a484cc808701f447d88490016010c7a89026909319cc03e830f00b20a741e2832f061623ec39f884901ea1724440838f042608fa440c9ad1362172438b802b18ae0cbc164835b1102072c68548818b9213dc414823f04220542424c07d0e7e0c3c19788fb016e3d4c0158c570382326239fc2cf11f5021e0218087058e02dc2fe4717859e0c3c15990270b1a11dc7b94697858a20e475645218e7e3fd2231d0491cf212dc27983250a410f4e0388060820f10f4831407980f231f40838c8302c33b6c088871680f301e4631892d07a501e64248c750d2e058403c8a6882c305844248c750d2e118c4968b0b020e320c49e8c8b12da25ac018888100c639c40928b8f1d1e1c8402c8119078a003c00a80891cb20fe415985890b8603142b6847918d60e047268fb2910324b475e8b0a8d2f041c641892d16162f44097893d0d2e3c045344697909201ec63a4161925a2c2c4248c75020e320c4c58bd102c229a416a869682c3041c641892d16162f44097884918ea220433780090cb20584631498b909201f463a497b806a27144bbc6eb0cba153a496c849125925d673182d3007611e449f496f81fa3aa24b4c9e5069125666ec8dd71555251e70d8d0692731bf432c8e10913b04143924849913a29a40838c83087224f40628f851f2a2124585489d913a01dc5e8492388720d247b081e291ef17a4779489d927a3e5234bc60718d5041e083889c82c30b3c0ce8c6a820f05840838b8f12b2197c6cf893d11ee2c2c4918bd11e321a5a491c07d02c123de03a8160909713ec17e803b215623dc1ad82c68a5f01cc0c0416198ea256472086fb127a0d2a083c10702c231f2083c52f18ea256472086fb127a041c7b68bd0820f01dc0838b0b1892256432f8d9f14d2) (ReplayFast.packedGroup 6 0x1b8a442c2571109230e39d8d1c916f002459d488d8b4e115444a487f83563ac40cc4871938a2f6437546f7852e1bda423c3251cf918ce2de857f0c6617e21ebc6190b6e0f5a3d7cc3b038e2faa3d6c7af0c4e1eb2422c105116d1e0e03a852e8d3b0f2c19f894883e315e40c381f10d3a424a13fc0d904fd1dc6725806c8afb026404a8758890f1dc43b9818b0f0506d62be818b036912061aa84eb05bd11f618a82b088f33b946ad41759a5a121c63040cf80523912063c3c30b7e0ffa05ec0fd019e11e405e853f090102f606780fd108e11e451a88c51186068445781050d7a043c07b8a3b090217d46ef8a3904e602bc2a185311b9a1adc5208a3f087e18040ba81730b4e2114446887110fe031c05e8277034611f24ebc46520ed120651e81c7145d11e607e8480860f0c4c855836f06e2398c01d82d300520bec18383c31252396c23c856c916336f462e9006915f044406780fd146e120608280770d79050e0a183fc819f1204067810501fa1af408788af00fa22c24d1c36f120f392448349298b42167c16249279d4a050a458c7470062399c5d3892b12522e5c45881c712ca2ed2458c1c1171922be067810501fa1af4423807313ad22b62d3843b075d222e17580e2908f041407e807d0d79120608280fd0d7a0444067807d175d033e08280fd0d7a044406780c5108e01cc56f401786260f041e1848f055e0dc417d83051c921304240801705911b6682c806282eb22b445786271115033e08280fd0d7a043c36c80cf174605d45df81c7173105d60628ddf0a8622c47c28a8e819f043c07e81050d7a03dc067817517363c8c4d38ee51526010c48b80e282eb05d407181c7172905d60628543134622cc37d86fd0cf219642a7800115162e2a067c0cf02ea14fc6ef8073018a249c7d386fb0dfa211c33c86590a9e01440008a8b15a9249e5dd8ae108723e120bac0c500e605d44238ae282eb071c4728ad6819f033c472807300c22b62067c0c5008e211c18b85f5015e2af4121821304060a14067817500e610bc4938ad8957b158c2a985cb1d252a3e0398ae495173acc25183651dda00424ffc4c712ad23ce724836f1c2e177236cc0c5020a03f435e88470a621b640e3807315c51b660398ad68d8f0efc22d88f307ed0d1e574834703822b9a1a3ca11068e285c241829b15d60aa436a86e1053a2bb44ff800905de17c62988af8868f2844241829b15d61b1c15486d90dfa01ec57789ff053a2bb418d85430a220d1c57d86290be128460118013032d1b1e36389ff95ee0a6c7728aea8d8f14c429f8af509a60a7457682a115f2132c36343738b120dca363c4b70fb117c614e8aed054214c429f8af915ea132c25b88148bc7178c2f88d12883f107c814427f84fe08dc09986890d8d27e618682ae93d70efc84043d98db61b646db86fd19e60f624eccf4d1ede1ce24c1c11b1f0525f61c482cc928f23d445d8940926b22e437d491788b624d21f2c34107c902ae05580cc922b02e420448f985ba2672472c0311de10f961f683e507ea388a35ec6bd1706245c48a894717123e9c37d8e4100b623e44728b8716f607040e28b7916fa17d445c8b7f12cb128c7598f752085251e5bd81c70a622e1a1f0c37107c11c36186889908ea24fa35ec54511ca2e1a26fc03509bd141e18682d905650f761dd844505320d2437d870d0d7a141c1ee490b85ce4032472c1c716f5233e0ef82791b5221ee2bc825903e121e62c18bfc90eb0fb4235412382e2048a2c2c5851d9d21561ad8f548e7f003c07745af87da0dca2b4c3eb06e5159601881d11f5515662698008895301ec46789830d021592138c9471c5d08360f481ed0796407a105cfad0cc619ec07fc08501fd07ae0188ec2820304042a281eb02fe242a0f5c1010a8a152410581eb00f1082e0808549040215642a585af0a7208342a2856906ae07ac254886883d715a42ac81eb03ce064c008802b094d040610582710a0604044c1856583822592105c20b0a7e21541f48ee50ac9082e1388531041a082a138ca1104e115960e3897c84e30fa40e3898284171a042b28559041608040f485030a62150c39f810111ca183c2d789ff130627e44f5827113b20b9c4fc898307aa240c0e8887b10f2188443a427189ea0ae425b82e304e10a96020833b054929a619d8041201a139c166497589ae25d2472c8db0a8a2392529c9f9142303440398268941f12dc3f44835906a0d544214a07818a211a210c421051202dc3088563072921460828c08909f044442881c7109d280e50181c713e1280e07e810516f527c607e8105170d27a60e5907c84fb0d542364235837209f411a49e795ce07445ea471d8e3a31e22afc55f06ed279608881051805275650390ac90bf423442ec1cb211121460828be0909f041461448478642211a3bdc1c7188d0c2618490648813044476d8efb01450a0e204828320f51de63bc877b00492136426885110bd213642e884d09aa213a42ec4d909b621724e7c3c507ed16c617885b0939710e46fc49bf821e2caa17ac2f105ea10a24bcca93008610fc3a34045808a0ce44bc49bb80122d020bdc17b032d26e62288f84936f060452549b185ee43024d7ced3058e0ce40d549ad935a337c07149ad8bae17546964861861a3f72428c86109ae21424d5c6c10d5103fe1b480fe9353))) (q (q (ReplayFast.packedGroup 6 0x7d624380bb00aa0a8414d84d901da07d457284a689b3099c0764175890e02ec01180130b6a05d43ee85fb04ce064c31941758176015414d84d90f02034c3eb81750ba621da3c0c05501760a6c2e788770a122b943eb44d980aa173c01180130f021364572819689b3015405d829b0b9e21dc2e987db0c321f7c69589bd0fb213643d047818b9e3be440980550eeb008c0098ae5033116d63ba85b48eff0a7c14e887a8eeb1dd402a80bb053621dc2e98ca5038631823bac29b00aa02ec4d685cf0046004c0cb8ae516f11dbe0e38ca48b6b16d424380bb0bf6008c133829b0026064c59945b58ea21dbc243424982fe015440c8621103a1674111810101760a8414d802300260a7c3d181970326163c2538d131b92134c27185b50f96230c12481a503661a6435f823504c11dbe02a8ae1101205c45bf47518c66008c00987508c6702ec2bbc29b1665121e05d80550eee18cc2bb8785090e18a431187870f1215fc2de85f6890f15dc3c284871df21dca243c7810aee1e14319829b053e07bc24387570ede1e1c2bf837b17011dbe0f785770f0a18cc3bb80bb00aa0a8414d829f0b9e18744d6878904da37242c18b80890f15dc3c286330176015414d802300261aec5fe87870b0221dc2e98199090e31822bbc6330eee02ec02a86270c5618843c387810f1215dc2c4877d074e1d5c5bf81730f0118ce3bb805506020a8414d829f00320be40108b830c661e1431586210f021e241f5859d1b3216f4080877d00da03bc3b785f31a2609042c587750ee6091c5cd8b25074e049c3ab817317d918ce3bb8b8301760154150829f0b361dfc3c086230f1204042f986328eff1ddc5c186bb0eae0fac3be830105e60a7c14e8595040e0e441cd877e9707015418082f305360a7c3c383ff0c4e1e145bdc58306f1094e01180130b0e094a599cb3316f52e0604b877c96ff0d642374b7d883a1ada4dec2a1053a26f25bdcca7038231925bcc2a10536008c00980d3094e07d40c94b318b120de2597c4ed0f9d2cb606c8b9a9617061c0c487ba95cb13ac274818e95c72b8c40e862310112b8e314861d10152b86314862b1031278e4f188190c56202256fc3990ff515a62c4856895b3206c30e881895af01544f186270c3a3f9440d4ad580aa1f743ed86190c4a1f7c7f287d4941f0e643e849ef8c4a1f524f1c6270c52201a4f0c7690c4e1d6a4e9c3990fa526f629484ca90f7105c1c647a58b3a16f468945118fb613543eb4479843621ea130c7ad0f4902ee4de80bb0a2214fc298847900aa0a6c25687a113a6338c12489e105420a7c13087cb0fba095c31087bf13c62072130c2a1053e098412e86190f661f0c3ef89e38b1e37224e9c9d309b227823d0c7a10f45278640c825d0fb5274e14d829d19b612dc67349bd8a8a0a7429f82a10a62132c4de44ad85420a6c01180130ea2160425649bd85360a7416f87e8817711e450880ba9027008c0098dcd032511e629f8055053611e44e688130a62274a409c29b053a271c2ce859b0b3e12dc40988170c421f6223cc53f08f226f2461c8c3102926f618182f30202178c28b829b054212b42c0858f053a14c4265854505be1e6c3f587b50fd213640c3807888f314fc08085e30a8a008c009875108f11e863cc86270f41230e40986270fb111e614e829b08f20b7c3f64479853a0a6c23c82df0fd511e602a829b053a189c16f87ce831f1f3c3f586270fd902ee14d8b2e80ab0a6c23c80551a720a744de88c30a8a34a202ac479017601540c789e115a233ec61d49e18a7e278c4f084790176063c4f78d8f001214c40c08d9093df0a7402a847901760a844f7853109961fa425b8d770a562b4a4f7cd750a562b424f1c9e1053a11e405d82a10a7215142658d93141e363a4f0c29b053a01541ab82e288f30a6c77289ee868f04bc6d040bb85360a7468e8479053a063c60b89e313c20c0c17982a1003a0be41a38ec71a9e3e3405d85451a8d0d1e14e829b1a3a0c0c17985170a6215142418d5d1f72351a02ac29d00aa01c45a7829b1a3a063c60b89e313c20c0c17982a1003a0be403d8d4700c2387c85a8d4f0df63b1c45c4055831e01ec02a8c2316522b5202acad5031e01ec14d829d00e2002403084d305be01543f58ad7068e00e47d1853118792b5e18d8ffd08a61bec37c8de70dae1b841cc82a909aa0aea56ac29b00f6063c6068f971a512ab61ce87e2907f1d7c1d487ea80ab004c00c883f00a926f614d818f020a3032129c58b0331092612482530fb9093e124824f0f6526ee1d087d2831f2b5c14e89bb00ba01dc03089bd06422b54556818f19723abc2988d5c95ab26f403b89bb00ba2b5c004806100723e8c56a853115a52b5601c83211eb61ce24decad515ae01f467e8ebf017a26f46b34ad5853a01f46a38ad515ad26ee56b807d05360a7403b807305d628b45ad89bb169e2dd47d2853116ed2b5e03e829b1a520a7468e807715462b5c69c853f1a6a3e942988d3a95af0a6c4f7c1c7195526f603e829d1a8e00844de894b16b627bc6b64ad580420a741b58d11134e37546a78d55129602f2566c29d05360b7a547c7e320de1d7a545c36b0fc129063f987f50fe30a7c14e83a9073a1d8480587f094770a6c1ba42558eee1f0c12a87dc9473155c5c041ed83da02248204949871e257c1c848c59dba) (ReplayFast.packedGroup 6 0x194c36680a501520a343c981550512053a079c0550c5203cc51d81f5017607dc54540f38c4e0a6c3de809906ea1fd206cc57d0f6e024c3b040bb853605d407b80d9036603cc05d822904820dd4129424180aa02ec124817501e618743df824101261daa120c0d9017603cc3df817510f20902124c17501b203cc3d9809301321d6c43c87d084032b8c3ef87dd0c361f5205dc20101b2166c150829f095e03642bf817501ee02ec18080210bf2170c35f420181b215fc0ba80f701760c0c17982f90bf6163c2fb41f58f7202643f941b381e607d40d987b30fba03640ba80f701760154150829b053e08a44d6826d1b92160c31541f581b205d407b80bb06020bcc2bf85bd0f4a17dc1008594836703640ba80f701760c04179829b036621e41ff81f502ea03cc06c81b310f21efc120c0990fed06ce0798175036605d407b80d9045202ec14d81f583ea21da114c30105e60a6c14f8b7b07fd07d60ba825f05360dcc66f41b38ed6024c3df40f39df203660ba80bb00aa0a6c2ea81f5036603641208229103221dc07984e304e903ce4f187c90496008407b830101e60a6c14e826d0c66336c1c9841d0ffa0e04021424181b206cc124824103ce162c3d2424981b2092402a40d9836600840ba80f7060207d407985d501760154150829b053a1f6c3e1859303c2121c3ee825510ee26f42b785d10ba6189446187d501b21e3456a82890842107428c87d30c2209842a981a9094e1f5c2888471097634646988727070a1c52243c7db036604043d2858b0d3106ce010817501ee0c040fa80f3115e06cc24387b30fb601543ef86190c3e1f72243c05503661f6c3ef86190da21f720d9c05502ea07d42ea829b0f0206cc31087cd0496040424387750b4e338a3bac2a105360a7c2f98fe90b3e273440884d5102d121e010817501ee0c040fa80f3115d06ce02a878109b200840ba80f7060207d407988af036605d20fac175017601543ba84d90f161e042e184871fce09040fa478b80aa1dd426c817501761f6c3ef86190fba170c2438fe70c561eca26cc4d91c751dd602a82a1053e372435b87750f16278c3ed89ef0fb91e2e0ba80f701760c04179829b004216241fc85fb115e36e44f2477582ea03dc3c38d968bab05d407b805504521dd43ed87dd0c3218943ef87d50f0e365c0ba80f70eea015411487dd0fb618943ea86190fbe1e1c05d829b10ee174c2ea80d90f1a14cc56a40d98f8603dc18082f305360a7c06c8b9b17521d44136477582ea03dc02a822913c61e043c38d970eea08a40ba80f704da1e2a3bac17501ee015411489e30f021e1c3ba478b82ea03dc02a822913c61e043c386330a663f92319c29b0f16189c3e486330f251e2e14d87cb0c661e523c3c301004203cc5be80ee8f032b64313862110391dd607b830105e60a6c14f88af0ea31c8c1ff422984521a64368c02102ea03dc18080bb090e1afe07980bc8d3309043d9861f05360dd43e883a707321d6c83787d28c3f01540ba81010d321f7c30f87d507d618aa34cc5bd0b3a344c2c4862b81321f42120c05505360a7c3108b3102ea02ec14d82410bf6094c1b9c9e502ea03dc1808021115e03cc6dc86b6848305d407b830105e60fe41b980f706020a6c01082531b3203bc120862b0c661ec404c87c48c67092c596462b8f1602643c8437385420a7c129859d020217ca129c7f901321f02114c17500aa1f6c129837303670fac3fa81b300aa05d43ed825307d61fd407b80bb0602008424380f3045216d604a87688453162c0f382a105360a7c11485f301fa2492243c58b0b8609942fc437385360a7c1b980bb0bf605d407b830305e60be4243858f9c2a22ba243c7f5017605d42fb858b0365094e26c859d0b7a040468985890b1607d63fa81b381321ef20bac055090e05d40fa86330ea206cc2c7877507e613642de859d0202094c689458f83661d44319817f03ea05d424380bb00aa0a8414d858f094e154c2c388770b6a1ef440c8ad90baa174423c86b10f5a1afc11a87c91c0a0a1c08d82428b6b02ec14d80550ea2163c15084a70b0e07d4124c6330c4e09222c7c1b30c66008c009819a836718cc05d8023002606cc0cb84e385420a6c73541b38c66008c00981b30b1e065a13ac509101906ce26980bb053601543a8848702ea07d42da88770c6605fc150829f0f42088450884e30492230c31385d1034a2b646e487c903661a6435f827504c116d602a83f304ce162c36884d88b031fcc40383a707321d9483787fa89b313644058621100d13663158623103512be2f982011b5907de14d829d09da0d5416f41f581760154150829b03ea07dc25780d30b0e2b920fbc7990fae16d43ee80bb053621dc08081f502ea121c150829f03ee16042f98b0b12c107de24381750b6a1f741fa87d107e61f5426c829b03ea16d43ee848702ea0fcc3ea81f70f66062c62780bb0afe17e42e1824f0f8507de05d80550b1607dc2fc87db0b7a187c3ef45b581760a6c2da458184ce14243ee41f583ea1f5c05d829b0b021f742dac50910ed16060fa8175090e0fcc1fa87d50fa2008c009858107463bfc3ed4581965e13661d187da83eb05d424380bb00aa0a8414d81f509b20fcc2c385f90faa129c2de87df0c3e13a43ed44d98176015457287dd053621dc2ea82a119c6129c2c085a70fb5)) (q (ReplayFast.packedGroup 6 0x18d402a80ed0202076c27682a1053e17cc2c08451088e31c200cc2f900323664036855901e5057629f80f281b30a6c14e80d882b70db4742844b07b103ce566802081a7034c27180ec814b1e243c286210eed0266150829f03fd008608080210132029431c81f10125029601080a50fc902663e787e50fde0264052c7eb107e1f9414e83a30fc21a8c55640998c46015431e87ed0132091412c85850f69026631180550c7a1fb404c87530ca20294148815502b605743c7874f0ebd0296110879a813325fc0c68403080a1e3c0da87e280431e6c05287eb044e008c0098019004203cc10087ed013218ec3e787ef041e1de40ba829b053e16342d7420f84f616dc04c86170ade0a8414d825f051e1b3c366873d0e1216ac1eb85db09a61f84281872c84030404320858700aa1e943f786210f9d03ce05287eb0fce080407981e10fd903ce11380230026006401080990c2e18ec2b887cf0fde1d0c14a827b0ca21ed414780f304be1de2100c0a50fd605d63f08399074e2a3a052c29f053a190c0ba80990fda1aec6d6875f040e0e4405241ff83ce162c2b6406b841201aa0d1c1a3148241bc1d18ade83eb166c2ce84d883e315fc3d241e185360a7c2b441db8b121e920ebc1c5188d06ce14d829d0a76150416f41a39482068c1d383a5100d068e3b281a30ed102de05b81d703661fec1d487fc83af1d943b4839d0ec502de180829f05f20a741c68391016e10a20dac29f053a02dc1ca41b387420e7c4034093812602643ee41a9860a1ad20a7c20f029d068e1d187f0833f04744eb419188b627aa0c7c03b135d063630d82828317124476b4189893a40820b7c30f1c7100fe01f8dc0819f0b6c067416786be107a04cc5cf0131054e17b884a829f081c764410982123ada019c1550065036602982e0815b2c2c3cf818d0f2d02660498099029e026404980ac8133015404980d90fb618943ea809904fa063a04cc09300aa1f6c31287d502ce1ecc10f81df02a61f7c20b841d0fa61e340b787c304a202620c3c3a10eb505be05480930fb6164c02a81530fbe0a8414f8dc91e661464294826111860a040d481ff0e5218dc1cc87d70b1a1f4204cc09302a61f7c02a87db0c4a1f5420b87d3053602647878a0e813308c404980550fb618943ea81670f6602ec3bb826d06b202640c8874682cf024c77c87db02ce1f4c0c38a0e82cf0a7c150815301261f7c0b78dc91df21f6c02a86250faa059c14e8421031505be04980d91df21f6c02a86250faa059c18082f30b220ffc0c7835508dd059e04981530fbe03cc3e887db0efe274a079c29b053e0fb407940d9812605bc06c814f8faa053c11687cf09da16ca0a7c75b029e0e943e8414f829e1f3a06cc09302de059c0a987df0efe1f4c0b987d107361d6a04bc0970eb21dcc04a87b6812f03643be80970ead05be02a81890c4a024c3ea816b0126062402a86250faa05bc3ad819f02a6024c3ef86b7082e26ea0b7c0550312189404987d502a61f7c0b4816f0f0e365c0c5419f82e2062e010830101ea024c05e87768313024c3ed415382a6024c02a81890c321f6a0c4c0930fb9061e14d829f0e4505d60b387e082a717fc0498055040202b60fb87ce8127015404985ff0c3a08043c081f70fd9024e02a8093103a054c40c8175101e02b426984d5137a230a056c093103a01540a989e31032088c0ba880f0efe1ffc14d829f015a061c130872b0d3e0e643fb87230f421efc0c59092815b024c40e805502a6278c40c822302ea203c0c7877f0ffe0d5414d829f053a3ccc3e5839905c20b7c3fb804709ce1c8c46187a1015a1efa0c3c5190a52098446181a9097505d602a8153031e054c02a89e305360a7424041538256054a0b3c29b053e2dea0a9c09302a613b43f64153812620740a988151b9a1efc407802300261e8c0cc897482a713944de414f89da3172056c4d7034a091c0da4093812602b402a8629029e2b8c0b38153025620020b3c4ed0fc9054e241879d0046004c6e689bd03321ee44ba8802829f024c056812b04ba07dc0a784d309ca054c3d4879f044207c477c87ba82a715d4284879b0f4e1fa411081a3031211c434d414f812602b409581f71b9a1f9c12e87ef0f361e9c3da89bd044207c426b87e8825713a425640ad80aa189c3c289e30f0202b43c9814f02561f242e386b7050e105c30782610ffa14a405488c303521e043138e0504c61ef410d88cf030e1e82095c0ad00aa189c2dc824d025608843d0412b80aa278c3c0814f02a607843c9827905420a7413081b9046a1b0c36286c10d5a1b34146812b033e06a426888c28257192409581d682a71e4c13c87810a3214a44618261035206e411a89ab03b1053e02a82a1053a165c2cc88c30ffa14a426884170422184a056c0550f02278c313829d02ce2b5c5be841d084214643e487fd04c221cc2dc824d015a1da41cd87f506b221d2056c05513c61e0420e82891136230c0d4814f015a03540a9823700ba1b1435681da829f0a240b48976814b0e6c3f1409381263be402a8627017602940a7836b0fe9053e14d829f01e716441bd40a581ee0c04179829b053e1d42049c25f01ee0154313830105e60a6c14f829d01e60ff41ff82290f021ef43c3809313c21a8c3fe83790b1a203413087a104ee166410d81df0316068c23c86b10d66) (ReplayFast.packedGroup 6 0x1cfa128c25105c909563348ac4816b252c22e813b0b8202d44b442259296089422e813b016a37ba129c071161909462b084bf093a23cc15b424f9f860062126ca9b1bbe2a12079c4b701e508de0398b1c843f0cf410f4235879207d2116c33f1c5108863a5853708dd087e1e484ff03e907de0388ac082b7056c54f41f1819220c20f4c3bf067e07d20f3c457088236320ddc457088232220b8c071161d056e0388b3c82a712ac40f850103e904ae5608f4114f1048e1bf840e8033006409185310255048e0918c12825700640b8815b0032292c60a8153179225040688d11182206e45ff8fa70df622e42fa812a82a700640a941238032048a0dcc029048d06d611681a38476237a079c03903d1006607981e7046a00a4038821f034607c42988237037606e40e387390dfe1bd401c8023097227644d480a90b320dfc7d58281024a14640ec8937036a006435486af0cd20cf41df86c90b521b043448425085a2fac4588133085e17fc304860b01aa0734316862f04860a4c11088668373079c0798235043e00a403881a303e214c411b81bb06260c6c5f38669185e06e41a78c3b0d8e17b40c641b98a6206ec3348c2f077e0cf45f386f91b3e1b843a58da31e9a3fd422d812506fe30ec458842d0b4e149c46a873703721f1a0ddc0390a3206ec4ec8fab1352008c05484b91e42071c140831b03b21abc33483dd1ef106ee6148be70cd23b4461786f90dc23fd41bf8d9f1b460cf401c831b05320d1429b846f037626820f8c1a301a207dc486895503e2091c125cc390493071c5f441f1921a07c20fbc0d111ea07dc1238237846e2bda0d1caf5034614c47c342419f6a3b420d1c039129a034461b824103463e1c123c3131d66128c1b78f750a2e178406c42419da21be46cf8f4117c9087e42f80f3046a14c4038821f0482400a10fc21f00f109060e0851d121a2fa211ac15b03c208d2079c53301e5078629881a5897a2952079c1e7046a0b740ad834501e60694120899d1a223c820d2c2dd1dee0d1457b8241133a2f9c61481e10349090677b885e846f071c574423582b60d14079807e818f167c2cd84ee8027004c06342318026241a055c013015508b600984148453004c3384227802616fa112c0131f51088e0098db2841f004c6d841f580260c2a012c0130049079e0f38ee51ed5079e0ad81e7041e30220f3c15b03ce29240fa8531181507d60388aeb121a14fc60341e783ce07d4108c5f5042107d629881f483ff113461641f583fe244c038831b1bc607d42a1890d15f63e74578421f97aa243457341ff8a6207fa108c8b90df61ce20f3c1e704032fb40e28bda83cf079c0ad8201041f0f4c52a42018a620804489802709a61a9c1a28683090600442c282df10d108060ad823883ff056c1a280f314ae285c486800883ef344457841f586da30aa0f8cd11185507a60e884f5108d079e0f38bc703922fb20f3c15b03ce07c40f441e794862f14038810f03cd07c648984890d0507a60e48a4683cf220457341e19b3e1be476841db80261584189834100ae0acc158849707ca0f844d141b58cd22f8a0d9c6e3105a1baa0d2cc3903023d0457b415b9c9e056a0d1cc271f4630aa0ccc605085906360e280e2830f0c6c0728de30e7214ac15f904b08e215ec37e81a50cb21a6c1128f1082eb0f041b7836282bb0efc7c9415b82b605d45ff8ee5182614c41a28047182a057403f4175802600ac4a0804701a20d140658d11018a30441898561030e0b947ae875d0562125c03f836f02ba30541a08174830f011c1a2807f002600ac24e900706de1584189894101a2015c0ae8c15068212fc0bac3e107ca241a0aec345030205740b8c123182505761a281811f4e1bec720805b00ba251c068815d17922f740e28bef0bce044460883170bea22e47718bff06de0dc42518c9282bb0d140c0815282b72f240a9c1c117b904ae5ee81c517dd048e0e38bdc81e701c44db8a5681db0c4c08c83fe81b3065c008817d0b2215b2069c1d11f9502ee02c83cf1e8d02de2c68e34815b283406784b1104d02967c1826517810266169815312bd025e7af8e02812b0f145d2409386de0fe2011c31b2009008614c83b50e6900664ec89a91f9a02a400c401d865e0c3416782c7129e0b1200cc28120e5004e0498023002600740cb80190aed007601084eb0039024e0108019036602ea02ac10d068d006614d829d00420d5c16f80190a8e024a00ec29b01a5006600c8357004100662e7830105e60a6c0118013003a0be414e80210032025404b805509b207d4276812b014a04041718dcd033202b404c83d312d6178c62a815b0e8d02960f485c301d9025e010829b053a0b84010809500a618f400c80b6812b008400c8123012e03640f0864103ee015405280f3012a18842da4095812a1db204bc097004203640f0858b0eb61f440ae8ed5074e1f6a0aec0d90b16079c150829f053a18fc3ed81870fa616841c885df040e07e2091c09707e6099c0914097812e0fcc0b8864108dd025e01080d90536265404b40f38ff21fd431087d081db166c2bf8d128133093c3e182570f6100660ae80f30b3a16f404c802106020bcc080863509d613b40ed80ed015a00640ba85fb1c0a0fe40c6824f03461f220c6c0f7053a314439d874682eb00642ce85bd0132008407984eb015a))))) (q (q (q (ReplayFast.packedGroup 6 0x306a14acdcd002107760ee843718450a4e221843518310a4622b844d087e3092146c08b004907fe2d08740835b06b407741dd83ba07fa145c5cb047d01560188054850300c46da427d8182102213dd0a5160d09e60e08b1284d303041d54255817a1d52129c05d0ab10906221828a846f0f1415982af001e0fd467b41078d22041a0fbcb550b4e2d6a0f1cfad1f1a1af20dbc2e508f9061e2ec81e2827b016479681f48257071c11b40a9838e2c62011ce4f0e7202a40c3812b03ee01741348241004502a615c8345004602a40c3812b1d7604f40fb803906362b3c4868acb093a19a47ca896f158a006451e88eb129504ae39c813d03ee02a437d86f91c82367c76d812a827b1ce40c38023036e04f40fb805d04d2090605486fb0df239046cf8f4d024a2aac0e38693145e234407841b78e72094c09ec187004614c40548241157e158447481f700ba09a409e866d0cde39043728aab1fea28f41bf820f04a904f618d8279069210bc29880a904822afc53f81f70072368c7a68125036e1b8c09e8ff5158a0dfc1df8e5284f314c40548241157e29fc0fb80390df61be46cf8da31e9a04940dbce4101520a6415c8df3155600640db8a3d1ece3a3a120c24103ef02a40fb827904c3071c50d425381523ed4112c1c714f1084670e8ac483ef02a415c83450046061c0fb8ebb1452084415c8345004602a40c38ebb0f062b3a108c05701520ae41a28023030e3aec4748313020208920fbc0a9063607dc37d83490422111455f421186360d24054821104a6288a108c31b01520ae47b6801900e609820fbc0a91c8207dc76e8abe83ef02a41a285311db607dc2978a22830f0c6c4968f81030e02a412e8211030e02a429f827d121a2a72108c1870152084412ec8b5153d08460548187143e14c43c18aa0830f097402e806104ba220402e818701520844004890d0a62043c548425d84ba018413cc2b904f21cea12ec1870152084429888bd0e76043c3c18a1c830f09ec12e84c5030e1dbc696418784ba061c13d84c50a6234bc486853f1a5509ee0c3803900ba02a412e8a9900c200247d1853115810976120818784ba061c13d8073166d097612e82b91f12006213dc25d0222248a12ec1870152344454c41879dca0974011817f030d09764ae80a90572288c12e86fb1c82016c13cc105032109760548ee5157e2974129c0730572006422b828681530c6c15c80a884a30c5c81d40f1878a0c4c015811b0e0217f40788497003e022411d8990841f0efc1898059041e250c1b1423580ae0c4c112c02b04a107662b0802b200e255c7b941af822e08ec078419586de3aca0c2ced900ee0b92099c3bf12a5035e27d8234816b0da41d8406f8b5216940ca404d8d920574092837f0a423d32011c04d140e008a026c023009a3e9406b806f0a620ae401180d71f1200640398afd038e2c32037c2b9161e3e240c840239a22008c298806e815301dc12f406f80de0614011804d121a00e406b831b190225bc026890d01ae321c18d82b91726097c6ef81190169008e0118185009a01bc486803901ae0c6c15c80a9038e31fc1468c85026625bc5c8413386260164112825e8153035c0e38c90804701bc026890d00720c6c4ec8fab00460a0425c81d90d5e1a247ca806f135200e47d589d9050202a40c2831b12de04ca0c2c66900dd04f618d866d0dc61bec203406f81ae09e403781af04f6071c0c2813d0a6205c20d7c06f01ae01344d98171038e14c40c2c25314d504f606b804d06360ae425b8fa70df61be472086e100b60aec1bf825f1bbe04f40878afe82e305c4536406f81ae0c6c15c8afd04be01bc52d40d7809a035c0d8904a81af3444026829101ae14c40c2890d051106160fb81c10f062c6206bc291009a14c415c825d02aa0a6439c86fb0dfe1be40e481c11c8219346cf86e100b60a4c01c890d01423f344d48f4d080219a41408599015212e40ec86ab0d5e192434481af0b5204cc27080d703090a4e2a187390dfe193414985a709ba12dc03b807314550a4e5498ddf052601c456989b315910a4e5b689b316ed0a460e582b90e721bec0e08e4114fe01dc6f98018851f1194323428d98ca0f4c535428983823332143c543158507de0fb8b62850701cc514427d8a622a82132c92707fd06ce1e28cf707d6003c15b404d83663e2402682650011075e08a81d6836706cc03c804d1dca244c29f8a6a8367013418d827d006a06cc4b982bd14ba0e7c1cb8eaa84fb01347728913038229f429f8a7e809b3e5c026427b961201c45334279960e01c4532404d809a09e450382b9003201e413d853f00ee29aa13dc2b90032071c03b8a5a84f30ae400c804d00f209e4039853f161909e60e3807315f90136026827904f6072c0e0827d1152332213ec31b068a3e3c5af8d7f0dda14c46c0427b838209ec1208cc884f7070415c8237003109e60268d11039609de29f909c84cb0ae40c8c0730031013602682b904b901360c882650382013213ac9270bb9013613a804d199e377c02f427580ee29f2132c9e9032314fc1328b33039607040e480e3062601dc53f8669032203147c2845119b106460c88cd084db0f140cf426783962a7a132c53f00e6072c7d74263817a3aa2130c31b1f7a288a12fcf95003109767cb801884b3020c1be4251868209440ed425782d6) (q (ReplayFast.packedGroup 6 0xd1400fc03300e63c82006cd11068a003400f82fb072a008c1e7439587ba0bee1a28023072a0bec011834507363aec2b28cb48737008c1cd856519664134621439b8046159429f8cb4872b008c47281c7196d007e0118d4d168a1594657400d803e34440808337072a281c1d2800d16e62c840e08b0f0826075e833839a801b003419b834503ae1074209807e883b193c6ef831f083a07047ca8ae6883b2bf458e8417818a0e620ebc31f218a2c7c7d386fb03823904586805b082e2bdc22981d6882f0e8c842400d877e0cdc1688d0f1252003458f81c116190e965b18b61063e105c5af834b0dfa09ec3788eb306ca150c1d28b64882f0c540c4827a882b03144dc4413877e11746fe824687cb31045ea4289851232021cac101072a371479e831f038e0f947ca8ae887cb3e9c37d8e4100b60cdc48883a301790e561a283e5080e01fa162c389072a0b12203c45d07fb0c8482d43e591ca0b2e0e38ccc801b0c4c4658829001a3dd40fa425782761c82123c02b048d007e688801f04ae0b2c1eec02307b3071c58a42cb80460b2c4728d52859710e436942578046095c1a282cb079f2d2c75d8b0303822c52165c2570596008c1a28d511d7631a40e08cb0859710e416542fb9ab23aec6258c6e85970dec49c834c84af008c6a48023168a35347e486f91b3e3abc657401f9a22040412b801e8583072c0e68c5a84af08dc5038257038e2c6a12bc257038e10e48308ae884af3cf47d386fb1c82016c0e381cb12222bf405e826d1a1e140c1a2854c846f281c05442098b420b2a0fdc661079d066e07b8ea880d731ec0e08cc6803f007c0cd806b06f610140ebc0c51f0a3e5457b419b80d6066c0eb83d906260624168811d06f6098c4b8809104da184c0fd85e506f60d3437c8d9f04c60f1418982091fce095c158420986f6225c1ee8b7316d218045ba41fb823a09b4168831304e602bc7718ef904760dc41b7848f0ada130427741d7868a0ff40ddc26d0a99066e6c18b610aca332a035c06b068a066c03f41438bea150c2368142833717d418a837b023a09cc0578143085e3aa40cd81950ac2128c38f81fe833703b405e4143862a0bec0a140ed84a208ec1b8836f03f608247958c9280d714fc1bd834506961bec37c8e411b3e016c07b807f06f60d1407385431bea119c03583dd05c22d8c5ae8b5f0d0a2d92073c6150c1a17ac137406b8a860f9200fc01f01c60dec1a586fd038a19647088b1e803f075c1a2801f00fd017e1a281bb039225e200fc53f06f60d1400f82630a8625e47f8834a803f0c541a28119078a1d2409a805f085e25e438390b906e20dbc2f08cf7071e003c00a801f080e08dc0738209039207140fc819b12b5017e08c83c500b20dec754805f00563b64251871f01da33dc287801f0bba066c160806a81db0c54076837106de07fa02fc05f021e3fba0ebc1d707f907fe28b88e103fe3bba0ebc34503ae150c6fa41d78a7e075a207c3ff0b6207fc72440e786de0dc41e280591eea15b42ee82c101cd101e79582ab0595101621c8453185d0ff61bd834b07f71bec72083ce87eb249c1fb42fb862a0ff41fd82fb124e0aac49443e586f60d1423383dd160e2d8c5ae8b5f16ca06c4300886e87bb00c436c8f84879f02f402d434f86aa35e20ddc1bb17ae10fc5e7405f86423aa4432805f021e15948268c3e83af227c754834d01ee1be46cf81d71d660d3c40f89bf1d66128c0188063024a3d8c47585910359075e0eb83ce87b310e45038b6887af10e46c343cf965631548268d0287930bcc70143c7894a117a077c673071e0f3407743b183a227021d5c1c714e90d7652a835d11390e9e0008064872b005416640059b3e074400284ce847f17241ca413d862a127c09e423d847e172411e43a5818a030a09eceef02790bde427805a8317198c33286590d22032433f895102bd031e0c482f70316127416880c708560bc4008871f09560b1c2c88e34874704ec1e58db91bfe06be0d78089094a0e864758db8873f2d342988b4a873717c457b43999f4e3da402843979626071c59e43958b9607d21c9c5ed033e1194322859d1c9109b6189826c871b04944ee431b85a600ec6fd8ed310aa0c6a1c2cde115550dee18e837a86ef10e46994045808a19cc741428d858e415c1464347862a00a477b82d32156398c01d849f06ee0d6c1a382ff058d0df682784cb103e0ada1bdc321217d0de6064889c8597167c165437385fe11d46fd436d9176271a02ac32b00a90d7e062835d818229521aac433088230a21a7c5510abd0d1e01d835d06b6063c0124325938a1bac32e8dae86370bc4855430b8d1a1a3c33c86591e6d0c1639886590cf63b2c1b28f368607385c4ff4301895602da00bc01710520cec4a942f982161d52179c33b0082180418e843f0df211fc37784b31c56104c16642e3a0f22702145c46d0c8d07662eb83b503b108f6145823d00b207d2170cc5d1d65075e0e481d6816b112405a41b98d0206e2052c11b014904e6192813883cf079c41b42959b7a0a5205bc5a1016d03b61e280ec829f0cdc0a742c5878e3c2215fc10112d50aee10d88ce82730a6409c42a1852e3a4200bc2d1002d0a7e3869050853b2514242429b888a1c420ecc1150e2501ae2f085f500d60762149c019181d0a4683a83f683bb07741488293089e) (ReplayFast.packedGroup 6 0x89455f40139582004c511831f00e63e545274013844a2afc0098a4f020a025c1434013958229e427a81d1038a07045448a650946150c7a18ac300261bfc1d0849b13822aea009c385146d0036009800d014e01cc07e40a78026029c006853100e6057460488510185057600980a700e63dac22980731dd23daa053c00d002601cc05380fd81fa0062061c453018503f622980c91cfe254444e40c38316016a053c1011a22003400980730a6238ac0928163014e03f418e80c3185d03f61a285311c56029c20283490df6390402d89f1020a03dc45d80410682015c2988c2906260f142ee900f10be13f42b088f3081e28241fc40a7824a05140538f950a6222ec02b86bd18520c4c4a1821f17ce07045e98fdf071203f40ae8ea908a230ea0b1c00d002601cc0b6818d02c60c740e3906717c5058e45d80410682015c1a2810102c6072c1a581cd038e1bec720872f00b603dc6f983c50bba13f42788313178642442b088f3081e282476541638a62058a0c6c53113960d4437d8e4105ed05b671581250a6205140b180a785d2030c053416386961bec720812b9406016a061c45306f1029e4ac86bc802700340098531140e0e5a009cd11001a004c0118531140e0f645a5405f804614c40b14013868a01fc08085330a62017c1898013014e04ac503890f16d23f2437d86fd1c821bc402d8faf161a158429b908716ea031405e88ad01860f141bf836506c63d1a095cb6f07ae1b4a053c531080e2c7c0e08b0d031a02562b083bf067211746fe8313023a42c46f5836f128617942f98e17094a006c74040138202017c04a80a7140e071c6e2856106262c6c47e831d1f9210e437e8ea9039a1bc458880c5017a01641e2826d1e8e004c59140a78a66072c05380c7838e2c72053c1c70642263c4c980a71f92333a04ac53306720efc22e8dfd012a031c01585371162281c0e3845d1646169c22880c5100a210c46a894302da122a063c1cb07fa422a04ac5330a6e04ac0e3841519ad017e2988237140e2d82028c1cb00f1005e0e38cc880270dbc1b1837f115900366888101001a004c028809500be008c68d831f002d017e0638345004601cc605833b06da0b9c02f900d20ae34dc05981fe818f01cc19d802306da0d14173900d20ae031c18b80b303f217d41008223078a046c04383e684030c7c602834b05e6150c60641f9868a0b9c48f833b062e40341ea80570402088c1e281f5005a054410a8205071e155c28681f90021088e18f83fb1ff502ce18b833b0082015c1df838901ae07d427c8eef1c5617bc20c808b0522088c05980b70612004401641499232006204ac149012907fe81c8f9483e3071467341498a7e031e039831f20be0d140198f6a80a334bc18f80731f2a300a009c2ad1a2200340098051018e2cfc0a48ddf06ee1b4a0a4cce7038a32a2063c05f1a6d014602883451a22003400982e7018e281c45b8fa70df6390402d80f70a862d0422885a704f22c0414a889508ba2ce4444860104b622843068b24818f0e5c18f834520b611942a64051801a014404ac05f0a7e34da02fc1c71951014629f839700a210bc3694051863e416a009cb371a5e1594652400d801a004c039803fa0ce0062012cd59039631ba00bc07304bd004e0068d110202031c0128017007e004c03988bb048e017c02880950a86079a028c31d1b12321c61880c51be6390c028405f80ae010419d88bb048e052418f8095085e150c02f819b862617d41fa4095868a015c020833b11760524131854308da066c04a417b9c560854498414986260dc41b78f7504521774249814787c607fa009c073028e0c4c45d833b0082015c20283490df6390402d80f70292403c015891f14060f1407885dd02820a2416681ab08f6065c28082ab002505260a3840506921bec7208df310bd051e18f89f681d70c4c2fa811d04c900fe00b831311760cec02b8073077e177401f80d709f23dd47158921024a05240a2808b0c1e108c217826305d225641bc86bc807f419c03988bb18722f9c01f8fa70df6071472080e300b6280c0a280f081170efc1c48419045217bc1fb403f97a6105c61a401780ae22ec00b80731a1e00fc8338c38807f246442f4025818e04040f8803f02f601cc012906704910096015850300e60cec0208057068a0c7c01981c71f4e2f8c0e6843905e6424475487af0bda03dc165826f059a06ac01280eb1c5500fe281833b0082015c1df85dd02f600ac7158147028a0a3401f82cd035611ec6298024807f05142b0802b077e01cc18988bb0676010402b838908320b0c0458227007e08bc1558a870462214c08f417b80e605ea165c02b0ac222ec19d804100ae19cc1178e490bba14042b183ac8513059c50a422786263f7c11383f683e301cc687817b9e6a140c1a2803310bd031e45d81010596031c44f807303e209dc4e58289069200ac25186fb1c82016c47f88451c56214c0bd8b9c8513227c4e583490df6390402d828903820e646664289820a2f3213bcc29069e41820f8c53f05a2403403980c7068a30a41a7909d085612c423481f0818f22ec19d804100ae01cc13b80c705f60a246c142fb80560c5406b82fa85130c7c7ca8c2884ef09dc1448073063e0e647ca8bcc87330e5406483991ce50e560e08be085f73acc25188c701b206ac4be42cb8596))) (q (q (ReplayFast.packedGroup 6 0x1a602280970a62220c0b440458186022404b800d008a01a405980e11e0e058a059c5f5016614c445c86fb1c3a3e9c56340b38bea294418e88b90df63f62034c00d012e030c022806901c2039c074800c80d30d1403f853100d202cc55d8ac107920a1a059cf8f021a0c7c0594069949e01a452b40458186022404b800d02860524030814902da01040728d95024a3b94022416d9dca29544698ace829317d429888b9122e1bec7d38a571c062b4a0a1c00d012e030c0b8816d031a050c0a4418d81ce23fc14d41718a6205b60b68111020a293a0b6c0b3063e0a6c7ff8a4e82d3008c7d88aa68187022404b800d018605a44158073022e05c42fa828f1bbe0dec0b686fb0dae282a0b8c0730a0a228a061c00d012e0224061816900e601842fa8ddf0a860dec49a816d9f4e0d24563843f15a5030e00680c302d301cc0a440c3812e00340618ebf1581030e47680c282c73b94108415d9dca2aa2044c00d1d2a025c0448238829314c403040e79dca2afa072c53101c33b9452a4089812e0034070808901ce03944d3814881cb04641e283450a621d24039837b01ca010c5388a1d15222a4c4bc84f503a20b8a072c531021e03920a4c2eb1589039e0448097001a039c518804311160c741de8531152229c427a86f70cea01cc50e81d11de9039e04b800d021e01cc0738060811303841df845d02ba052408c813b04ae252c09a80891c0a0bd4214842705fa25220aec0e108ba0efc04b800d111614c418b8a911af62fda0a4c097001a20ac0d080e78a6203960e286b915010386070882b0019038600680970a62426c6ea86b91779030e51f80bd0d7102ce14d8ac0812f030c04b800d0202038474a8191016614c42a1807301ce2fa40f38c31063a03946f18ea9038a120c1b280f71efe2fea073c0b30a7e150c0398345054611b4173900d01ce0c5c4598e2b0df6059c6bd40e7934e30ca059ce9503220d1429882a3117614fc05940e1801a030c0738e951dca01cc07040e7801a3a54061800d00e600640a1825481c3269c61740c3812e003406180610a620dec1a586fb1c8222e42fa89a71fda010a061c097001a0d1403080c300fe245c18b8531077e11746bd86fb1f4e38045bb40c3868a01fc1908061062e0efc22e8d7b1301029e1b580c50919025e00680970a623b9403080a700e6038429880c31f8a30ba070c097001a14c403080a700e6039c1a28101001a025c053853100c201cc2998ee5054622ec71582a5024a051426489d503c62a1c6d3865f1b3a03a424186bd053a0384429823281cf0064061c10d0185029e29880611dca01cc13b8ee50a6201840118d4b00e630a4715814513aa030a04bc0a7012e003475f80e700e6052474a8c2a829301cc0a4807302ba24646128fa705e6150c616415d80e6050c47f86b88287051471540e780e6039a09fc34f1f21039e74a8c28814f00340538ebf213e2d8a053c5730019025e772800c80270474858400d801a004c04b80231529025e009800d0202344454c80970a62097204bc8d7068a025c07380a7153e01cc52480b301b62a6a059c2a505ce06ac059900c814f029c55040e795420c7c12e8ea3143e2a8418f8a7309ea07440e2824d0a862a8c21f82e2814f00cc0398a48812f14fc12e409583962982009cd11001a004c04a8345014e025c75d802314ea070453040a780460eaa04bc023155102560118aa68117049c2b54013801a3444080808b0a62004c0398e2b024a025403990670979025652a804588a60d72009c2ad002614c41308a288027004c19085330a620c4c04b802b0ac2025407388e9158a29fc21c8ea9038a03dc05e80e300b20f1409a80910a6e01147a382191162029a073c533012e00ac2b0809506263d0c37d81c70d263904468811d0a6e016c45880bd00b20f1409a8091008a3d1c10c80a786de03c40f981690e0d025604b8339062604fc04a823d04ae068471840978a6237b46e1408b820234440068013012e029c073816d1176091c045817103822a02045c8bb0676091c02b8345063e022c0a181a70bea249c2ee8f750632066a045c05711760cec18983bf02c638ac06b85dd1eea13e402d8921011639046fb81a881cf01cc05388c1048e029c29f8a271456230450c815d144a10e47e485430dfe28b437a85a70c0207243168a1d0b9e047407580e704e609bc62e80ed02f302f443140a7814e05e4567831f1d8105e6053816d02f2419c52b4179868a00cc25e416d9456246450b4131839605c2053c28300e6098204bc101001a344400980a7012e04c20b1c31302f2041405e88c912be3dd4128414381ee050c0bc413180ba0ab204bc09711de2b3c54081c1038a29b44b28a90812f0c4c098809702c6158425181950a863d0c37d86ff1c82126c02d810f02da06348218c9309e223441d888f0831b29c4549818b89ea0ec20b6c8e31926010a0b1c32102c610e475480f7017a069c2fa826f01da09ca0b1ca7b0382299a04bcac514fe025c7e484f503a20f1437f81c50936038c4e0819f15a104c619b8131082605766ef81a68263370c53f8f430df6071472080e315560e8c51e40a780ba0d140068d110026029c03f40fd838e2a02053c0a70a060c841a281c706961bec7208693155606ec51740a79a1e37b204bcacf147a2b1453f813103a22a32009c0130a62) (ReplayFast.packedGroup 6 0x7e600289ec83cf001453b41e3800a32ea0ebc0051959073e0028ca2837b001465e41bb800a32fa0d4c0051989069e0028bde8343001458b419f800a330a0cdc005130906660028d448327001469f4191800a2a920c7c00518cd06360028d408317001469e4171800a276a0b6c005155d05a60028ab882c70014526415d800a317a0adc00518e505360028a62829700145e54149800a31120a1c00518e104fe0028c78826300145ac4113800a2bba072c00516a5038e0028b5481a7001458240cd800a2d42063c0051205030e0028b428167001451040a9800a2d5a04bc00516b5022e01a814c80a30cdc1df81f4806f207c180400d93ce2f0a002c00d00e200dc02880050a0602cc0eb400592320012044c17d045100162b9800d00e200dc002807715d500de7668505001a00140288531006e01dc60540379d9a14147d386ff093602cc0028037180a0224606818b17b502262a18050806f1be46cf86ff09361bec3508e4101660c84002840317b613d40e880d300ca148c0e28003006e06f402d85bb04fd014600683d3001a014400280b31812011c0ad90b500a200140598f071811014600683d3001a01c402880050166419c575405180ba0184766800501663daa012c3690225008e1a081450332296200cc3a70211005e0e78064800b344400b800d00e20014298851900462d8400c8088804702cc00280170a62038c00c8c291e0e005c05980050a62038c00c90b5185100660068019104e02cc2548005003604fa00cc017001a01c4002853100322d8401180251695006600b80050a62003407182d701b2427200bc00d00a2005c00c803f85ba127421580970e3e0d940f789151e2d00660068019007e01c40634019838e003400c800500ee0b5c00b8321007e3e3c5f24019838e014400b8023007e0034659807705ba10ac04b801900bf0d940f7827c802f00fc045800d09520014059805100be0b5c413801b002d017e0068051004600fc0e38cb311f232ba028c03f001a001402f82d700a1017e02f8004807f3444061800d000a00fc169803b00ee022c254807102623c5c00d80a88187344406640938126030a066c1c7001a00fc01d82d3000a01dc0728f1701160c84254801b1f2a2f82058c1271425006e01d82d31cde02c419c8dfb098e0824189856121560334479801b20d50396688803f001a001429884d301b201dc76680e4807f003403b803e81173444045413f800a003416b803b05a612a429880d900ee02dc78b4131801a001416b80710a620364073c1cb160d022e002808b001a00ec16982d7095214c403b81cd01ce3c5c05b906717e5039e06c81cb18a902de01d82d31cde02c419c8dfb098e082418983070e8a158485580cd016e23cc2588203029613fc304823d08520fac2e640e583962f32071c0b31d9a0062045c023038e073464a406b86d209a2012c2d701b10016035800d00e2001407280b30032008c09f400580d6001400680b3004600940a1800d00d601c4023808b02622dca045c00d000a0c4c035802901c602cc011802501ce40cc16e82b106de12a40ae803b0412123c41380b906ca058c61c8453011622740a48bbe82c701ac05981cb06423e545ea415d800a0034014831305ba0ac41b78365206601ac00c89df091e114c060808b113a2eb40a4c125023608ec48d4025801a001403580b3004601c4269802501d2006409fcecd1699038e01180b300d60014006813f01c6050e47c80e91aad038e03581430582038a0a1c06b02860724648414380d60b0209fc0b300d6008c006800509a600940748d59039a33c2074c3132156398c413849701a10096269806b001a001406c802481cf03646ab40e186263fdc7ba851680d7038403580e5801a001418980db9cc6124c8558ef700ee209c068c2d30052036c068909701620814266831a81a300ec76982c71d620bfc06840e181c201ae48c806a81c30034002831300520b4c01d90ab1cc601dc48c80e1001a23e4846800d11f22172070c0d91e2e036c0558ee70325036e82b8f57031d02ae06d82ff066e12c40c7906b0155036e01d82c720ae41ac84b40d98626398c4248373127d022e65090a70115025e24e8e46800b02cc0028d11042e097a044c023073d01ae0598018800b00340598089000a01ac6148eb9212901ae002809701b2003475c80db00d50366002800d00e2025c1bd80b3011204fa002c097001a02cc044800501b2003403880e1123a3ae41b28cff19a6070464340e1821a0b4c5b98d8b19fe0d9485582f10e49001604b80b301c20014006891d06ca3ae47e08bcf03822f8a002c0e1001a01c404b837b0166022457b8c2f06aa0d3437c800517cd03860068071012e0dec7c740d998723ae41f2409781b202cc04b40d99a2200340598089068e4272068c205015502ce03b800c811302240598f2101b6071c6634089811202cc1bd8f8f207e10cc0e38be2818700ec169853c8167025c79a80b30396025c3bd40b38166140c04b885e81670c7c7c74097801a0b4c01d8337058e0e2c6fd80d11e2e024c23a849d12661332049c2d300760cdc1638389041200a481b84ab01b10226038800c80d30c4c1c78167012501161e581f4801b00340118097008a057403480890166191c217825106ca14c404b80451106379a059c097008a008c51980c3049d)) (q (ReplayFast.packedGroup 6 0x191c12880af157a05ac436870103da240208ac07d022a0174030411582aa01740098d2501d7071c07540ff80fa0124129815500ba004c03b804901fe0b9c08a836707a20cb41ba81eb03b6044408b885683b708140f384f5054104560aa805d002601dc02480ff06ce0a9c36f8e0b05a2045402d404982aa01740098077009106ce1f781b280d7112403540bb8ac602ea0eac2cf069d053e109814e83a70f341b1406f8b2601ba0d9c3f30365066e1b888f28177156c05d41698056076a08ec515057d03fe03e804900c2427c0f3816d013b377c16e404980fa098c19682c3004307440e7401380fa00340158021002601dc02488cb03223aec0188ec30315012608e816900620cb41b48111018a058476d8da10812197c33181df1b3e196433d8eaf1cda012407f809d0336074c0ea821d04b105a603b829100ee061208ec11d038e0a34687827c823b075c68781e280270404006801300ee04740f58eb307a20d94251832d0402079c0e884f502220bac2a182e102d2169c2238323040a0e8408b846710b50c8e1dd83db0e161eac34a42eb83ce0b760e282d0823b047419680c50cd607440f1822f048d0476171824702d9004e0108101001a01dc00982eb03d60612009c077065a0b7403b801302fa07341688185038e031411781bd11f6027c11280f1824a03c2009c0a502fa018c22e83bf066e37f4189802b023a004c6f5836f0bca0f1a052c1c703ad0086080800d004214fc03b80a506460cd4148432380ee0cd40c240a580ee0cb405282dd85220a240fec1d10585029603b8039014a06140fbc0c510e2071c0de4185838e079a052c0a502fb071c0f140a5893a00ac189900706de11741968063023a00440cb88eb1bd602940be80bd0be60e346d04063839a0b42010c2b9001a0614006807700420a6c0e381ba80430ae4172810100560cb482486e70dd61c6433a82dd00c6008414882871dbe0e0419183b50862146c206402180720cb4279802103f9018e031808b0521018e82486eb0cea1ba424d84b700720cb4279855d0a3e07dc136840b00c507de15c85190ac20c4c7898483092e07dc0e685a30a9a0e4c16842dd85720b94015840305ba07f4175c1eb052107f682486e9093612dc15c832d0a3213cc231855d039a075428f83b90d4e221c2a686170c061b2c0fe42dda0921bac32e803905ba153c0b642dd896e0ae4172802b0a320c4c789845d0562120c82781f711260dcc1ce86a3112106be4e18354800f395c385870f000e133a040c3cb035e36e2003c67b000e0272006c0810582003403d82dd072a07040f58a4485bb01ec5e681eb14850b0e062866a858301f4040c081030f0e140a54081810200340c3853f0715061e269832d02860b04161811106d201dc0a68031018a016c204865f0cc6367c32c867b1cda012404e81d303aa087404186868307050c0f5814c8103003416e82eb072e0db40f5836d010207040888e27039d02060e08081068e079a040c1c103ae0da40888299007241240c381c90dc61bac16886790382060c0408085037a36e411243798b4e13721b6c1c103c50bae16e82eb03d601dc1b642eb839609f216ec14303d601dc0a642578012095a137c29b050e25b410f400d801a152413742738382079a137c00d0a7e03b61c580ec82f3070414440ed86320a3a075c28905d6073a006c379001a03ac1cd839681d70e642a2839906f20034080838502f200c481781c11b6a031432b867903920b440e780a3823a17d413981ef04de03b405e80a301360d9404282dd01d505e628c817905ce0724168811d0bea377c2a1860d04e609940b48ef91d3d05e6171851906f604742fa80eb1bbe150c306827304de3174132816901da18042d3817887330de41cc439b80fa144a1ccc00d071601f48474397838206ea1c5c1c10713072c144436d83960a42006c32d0a320db452180c5001a19aa1b6c32d00fa0534062836d0cd50de61bc807700f60e160e081a686f70724168437980ee01ec0a543779f86088a1b9c4b703ee224c1d4883286db07440a4435d94b6262c5304355805600741679027071224f471e43518b4e0eba1a7c32f05921a5c0059026869b3ccc46640dd88aa037210ac32f059e38f4015801d204e125c1ad838f042a133441c434b8b8a381a1a4c4610c9507de72a8fa12091001600281f6868b00146be4321800a1c7218fc00519390c760028e3e863300148414309800a2362183c005117d0c0600288da85f700144f942f7800a35ca179c0051ae10b8e00288dc85bb001449542d7800a27d2168c0050e8d0b2e0028c20858700144b142c1800a259a156c00514010a9600289fa853b0014482429b800a35ba148c00515690a3e0028c76851b00146a14289800a3302143c0051ad10a0e0028d7484ff001460f427d800a358a13cc0051ac109de0028d6684db00146af4269800a306a132c0051561098e0028a9684c3001468b425f800a347a12ec0051a41096e0028d2884af00146914255800a3002127c0051669093600289c884930014693423d800a35aa11dc005156d08e60028d64846f00145d94233800a308a118c005183108be0028986844f00145d34225800a2e5a111c00515b9087e0028bb4843300145db4217800a2e32108c005176108160028a34840700145d54201800a2aca0ffc0051839) (ReplayFast.packedGroup 6 0x6e74a810100063c6c01282f705ae0bec69280c1006e05fc144801704fa23e42b0801b05360a34303832700720a1c026828308aa169c01d8f0506fe083c10f403b857a1b9c37983ae802f0414060844906d23b6c7df84090cbe198c33282e91b3e19ec3488db720ba04240af816507be000400b82ba806f05e41474025827a0c6478d8101006e009401d80a51e0a014e0e382248077000c032809302fa006e413801b016d00de18c8f1b0202014c0018df30cbe367c01d8037038e073411781d705a203c47a64037800600dc11c403b80b20b4c01d820900ca024c0be856106260f1402f409381d208e2032c8f90a6608e202fc2d300760ce416390ab06b63d1a029c319004b05fc0868449018237cc1b484090cca1a446db816502be00947a283df043611e40968dca808b063c0e181d6806f367c01b818b067a0f2c110403f84323c140cc4027800600660e3819e801b0cc4022400380063a5400c803f001a009c53981c70a8a2a7a009c1051be604bc0838664801b00fc2a280130032000c013803f001a014c0658a7f06be03cc55482cf0a961c5c5684053807e009c00c80030026071c06580c101fe11542a58a828093112406580c101fd0036013800d003200fc4e18a7d038e1514565403f8032004c78d400d801a009e80e80028043115422482768033011c006807b00ba0064029803f0042134c29f80da8043014c00c803f01550066029802700060cb470780211db6197c3318d9f0cf60062013c0530026009c02481bb031a41147a0402787a212a4013851905a6209c049849701a224ec1588eb105e237ea024c0650006014c024828d1ec6017c75940498092014a032c053004e000c28c81c7037608bc0608edb06d2058432f8409037a1b840f79049131a21fc0eb814f0635014e029806509a6017429f80db00a60194055c4d300ba002409e40659dee23e40be827c80a701740878257021e000c009805d0292036402981e303a2150c14a846f04ee11542d3887c80a7014c3aa81050005014e0ab806500ba052406c800300260cb428c802102b20b442a1825b0b4e041412d8455052a009c060816b044e094408d882500a602aa0b5c1271e0602c20acc1c5039d019602e814901b2000c196826100ca075a0abc05d0292036401380030a320ae425b90490c0e414c16f86a701e621ac37186e90dd606f40108e410dae22e437a8675122e016c15485cf1e9a06a40ac815709b618c20a4c05d0a06018409ec1c7039d043e087827903f206ec0dc81c70535043e08781e303a2414c0c58eb9038e09f2087c0130a3203a4087813d03a2414c1468171037104f611781b90511043e052800319f2412206dc0091a4903660308d24806f062c7b2826c801b00dc2a48037001a01e403d81c114f900de0068037013e036c02e81cb02f23bdc00480d881b7052402e800901b23bdc0e3828e806f0e5c03c400d800600dc00680db00f6043c70789b481b7000c06c8e0f06da050a006c037001a151406d410f932e297a06dc00301b22104001832d029201960e881c505a217d445c866d00ca000450240d982ba02560e081ce806f00dc2a2800c806f003404a8036813f09cc0a640958026017428c807f01230c5406d40378026017403f80370122019c001904901e61b8c7208f8d03c502460c7814300932314824403780520c54080805d0a3200dc048847d0e8a0dbc0248059012a05c47ba813d1e5607241a185e105a206d45e04095896e412407986e90c9a150c1bc81a8812300dc0248067020203cc1bd85f504a208bc15580e080930124033c1c103ad012600188f701e6089201bc18f01e60522006c05d00c2003401b807b04ce297a01bcd2503960572006c4d30006004c28c8101001a012414f832f059e007406580c100ce00dc005816b0591019e269854b021e11542d381af1069012600684d300f6025404880f3039629fa006c4d3002614640338029001a036416980491bf6209c49d8eb1013d012617882ff10910036269800d01e60e24024416b8a32152c08784550b4e05aa01bc2cf061a409c01b82b2835f36f462e8fea82d7242441a410f95a2072c5374095812a2aa204fc4cd103e0ad2033c29103960532006c18f03960a32001c09f0a8a0034009832d04aa069c1b584f503a239d436e86d50dbe1a946cf8e0b00063b6c11840039baa019c03280f7017a0494001892f1235027e04f800d0026017403081df17b5027e006805d0026018412a807b14910036087854500ba0034087816b0026027c0f581ae813f0174006810f138605ac0098f870026011c065805d001a270c186851903be076c062832f059e085404f8e3d0eba014422c8125092e0d2a0efc32d03f9076e0458bdc835f270c28c80af184e022c60841a5985e03144388c12821f043c0b5c16b0a8a05ac009807b034905ae009816302d6017400680131dee3ae40ff81a701e60a4a0b5c013068904560e381a6821f004c018832d0a9e19546cf806503a2069a07fc357193d02be4e181af04290246535835d00f101261478149131601e2009c04900fa0cb407f8091015e004c14b836700ee079c08884f51e4d004e0aa805d002601dc13140af80ee0992024d09f0091024603e80770092024484f816c812301240aa805d0582004c08a831706d6375407b80bd021e0f1416885f50122)))) (q (q (ReplayFast.packedGroup 6 0x4441b381310a060174122853f01c636fc73a83b5076e0ee44c48bf10e0a123436a86db0002020c2bc86e10de6023c2ed8ddb0e9a1c0c1c3405d85a207140d0404d803e03341ba80770222093c1b380b30012029c26982e710ae045c44282d08077007c06682230206389c127401f809a08e400f87830315007e038816d04720104062801f00e6032c11880331d2a09f412f81e3045a08c4234805f0382050c759853f04f2150c13b8c5d0075007e11c805d003e09f202ec07102da02f406280730242032c118854308de0084411405585ee0604146404d80e6013402a803900863e343318659033a0664019828c80ab015402e40198066006202ec073009a0d1202cc071052200cc11d404d80e6013402180bf007101360268055818204342248cdd1f190136039807102c60da408880c5034e389c204825503de3d8c0e0814a808701c402140479f1a198c7c58046808708ec0c0819080730b2c0c08292806309a411e86ed0325009e2248da4804b0b9c417401b8112065a006c5311a49000e01c80250006003411c801b03d608ea006c027004a000c0188249003608ec0628a53054a0034123813f03920b4429f80a305e619f432d82808063006c01840278072000c01282f7004a009a018c04d004b14c4006807d00620034012827d03d60162012c03105ae010c19e8025001a1174043805500b301dc14840478416080a018c05d006207ec02183cb067a003409d8dff00ba016402380250396060c031806b82760404040405980ba0034012804300620cf41df845d1bfa021c0fd4043807214cc04c806b050e010c4bd828c808702640358025008607ac13e404386720a6c143832b07d20b5c0068313011a0a3c0d8826f1fb601641e281190086005c09283e1026a0ffc27e80ef03a617cc67a81b2811b0cac04688fb043d02362b0831306720fa416b800d00b20f1408c801701763d1c27e8093018a0d8404681ac813300e4035801b0521024e2b081750ad9024626181d4810f0794021406f98ba36f47a4403f86b200fa035c00d00fa01bc035800d00ee07ac132406f82c201ae006807d02fa009402e803103f6040403581f7014901ae03581c7045d01ae19c800d0086003408c83c500b20c4c19c8e6107c213c44d885cf0062153c32b83190e5e142c7ee405d80360612021c31300b21c1c00b84fd033500fe21d8daa804b009401cc07d0019009602e80611a4a03ac006401b80ee0036001800d003600e452b801b001a000c01281eb185500e6001800d003600e2012c00d004a000c1658545049500e603d82ca803714e400d40258a6200e40128e5d025500e6012803f067a00e41df810100b2006c22c8dfd128605bc07b8e5e804b003401281e0807f0404012803f0086015601881fa808700e4189800d00360ccc00b84f7008606940e38be312f62f72021c3130666005c27b84fd00b20b3c494819b204e00ac42f403f801a078201cc531001a01740308f76804b01ec00dc00d0a620d1200bc059078a07d2006c00d00d6006c0128545002d009600182191c1208ea00dc07b0036003403580170006024401f401b80d6003403d8003004a0922009c45501fd003600b85451e36005c009806b001a010c03d8ef7000602841528a5305e608e402a8199021a11240608edb1f7e00e400d865f0cc60ee41db8383025a1b843788401016a12e425a806e801b005c009831500b2010c04388990a1a0032043c06b0006005c0098043054a021c049837b037204fa049ca53054a191c2fa825108360dbc0d18f2b01c1021e52982a5078a01642ee8f751d660c8202ac3150131010e009806b00f6005c001823d0c0e02440cc401380d6000c00980431d2a34bc2398aa08087000c0358013002e010c188805900aa003422c8647020a1d540f8852c80ab000c74a8d331cd22a82021c0170006092411d8e651e1a42dc11c8657021622e42fa82d0802701ac009807b0006092470782388027004c035807b048a000c124831d0ea9004e035801700860bf40018055065e0cc40098d331652354a02ac3170006092459480130332257c11e404380d6005c0018087008611643238e9519cd010e03580870006017400980431a66046c0828cfd00aa354a043c0031d2a0922035c531002d0196187834880bf10f4224826c80ab0b5450680870ce63cc4077404d8006427c11d403b8b4e210a01ccff51e5e01aa00dcf1f1e99005e02e8061003601ec00b8039003600ec29c8003159e3564064899f1e1a266c6c5403b802e00e401d901d153d00ee00d8039059e032c1af854b0a72000c5678d9308aa267c41884591b15005e00d807b002e049c01c80ab0076006c01c82cf01f60354065835f0242208201dc04d089200ea026cabf1a960c9c780403b9e0a00ec5544017803601ec05880390036013419980ab00ca024c0bf80b700aa017c1e580cb06be005c0ce86550e9610bc07f40b7805605fc026902706be0d9400b8f0d08e6196c6bf86f30a6a03746c24017957e239c00b8a7e8163006c03d80390036024c4e180ab9a5a11cc54f40938072427401c84731b85019651e84731771017e6a584731551015602a86071af211cc56240559a962aa402a8d50809b000c56784731b0500ee07d80c9201202c201cc03900f6006a01cc0390006407407e40398a72006a012cfc30431) (q (ReplayFast.packedGroup 6 0x1e0038077016202ac0b682470099017e2a18006804b013405480c500ee02c4003831700fe017c759815706d6002445384d3028600940b98706809b01340664007800e029a035cebf021d012603d805e8087038c0778e8701a1004e009809d003a039c0088043021e012479481348093007404e8043021e00ec00984d3009205bc0308081016a0b3c2a58e3d024e36f403540498252010e02180490076004c07380110112027403c8f2902d502262a2803a8087012401d809d008601e62a28158808700ec009804900860b3c2a281228087116426985450a96010c44680ba80930124080801301ce00ec0088089011601e2044c01300761164269809d059e152c0218089038e040a044c88d038e036a03cc1cb09e60cc422c83bf1bfa027407080bf019204146f98667060a198a024cee50051004e009803b813a01fa009c011013a152406880c90196004c059401d82c2007401d81c701e100ee05b807902c20274024803b02120cc40088109003a3b94096830d0056039c269850307a202bc065837d018a0da407080351b9e12dc1d9876702a620ea024c3d100060274024407987a2000c0598161003a039c04480e500fa03cc7c6810d038e01e2044c0e7003a071c0638f8d021a01e633386650e6236dc64d8f4506ca120c1e88ee500060224069886100f10226044813105b227e2063c09d020502de0e5801c8167152c2a480d48113022409d403b81660274061401d825e004407380a70226031c05b80e9013a05647c6865f0cc61b84378811900760184177816502d600742a5837f0176111c06483508233046405340b7814e02dc08cc9c3024502de1da8403014e00ec0308165042a05ac09c80b68227044c0b080e88227004404e81591f1a198c32c811319d600ea089c549014d039e00880e7022e032408980cb0a96004c08c40e780fa044a06cc105104501ae22a85a700d5004600880d902ea01d414840d9838e079c03a80d8802304f40738545002104f603e80730153017c054412f87a204a62a28002813b01f404e412380c2059204ec073013a01de03b83d1000614c4091409d80e6027403e80b0813b01f40398129014e01cc04e8076825301cc0034123838e029a083cf7b1bc9028608083370a4a0b1470b407f814201fa04cc1290131039e0b18075025d027e19d88bb12a50256121828500d9023621e845501cd022608389c300ed01ae1ab83591129010e62e907f170900a60e3813a80370714014401783360c4c27e801680230284044809f015214c40aa80430676006c168808d0bea015c171830100223acc7ba827480230554008401b82aa006c17c80048037028400d853105220914349405982d20d042b0805706de066c15583030469006e03580a1029a00ac04685610152015c171830102aa010c02c833b032a128c00d4093917605c2035c0a100d5021e02b81e880d706fc0f340119d2a00160068249012a0574002815700ae09340808093039e07140e382d11a4a0604130833b0a7e021c035812304521644250801082470d6c485409380e2055a002c15700e6001412a400d827a0032002c005027a3492002c1cf05ba055c0aa8531049206041308041014214fc04383170bea0944113800504b6024c12e83bf07ee0b9c715841906a500160ab81550a6209240c0826101422484173825d087a403419481228007000c0024179800609ea0bac003145105be0018b6082db000c14e416b80062d2a0b2c003167905660018af682af000c127414f80062d320a4c00315b5050e00182228277000c589413580062d12098c003160104be0018a16825b000c575412b80062d7a093c00316c904860018b6a8233000c5bb411780062be2089c003026104460018b26821f000c57841098006044a083c0031639040e0018ae881fb000c5a340f380062bca078c0031635039600180e481df000c5b340eb80062d72074c00316d1039e0018b6c81c7000c5a440e180062bb206ec003169d036e0018b2281b3000c50d40d580062dc2069c003167503460018af4819b000c06940c780062c32061c00315cd02fe0018b028177000c5ba40b780062c7a05ac003166d02ce0018b088163000c06640ab8006031a054c0030165029e00180a8812f000c04b40a3989a122a050c07100bd02663458d0680ef000c0d0405f8006001c05480770a620a7400281b900bd01de001807700bd024e300832908861042026c003009901de001824f000e02a42988093000a08ac001809901c6001c05480930a6201dc4e880110a8606840d58dcd038a2134168811b06ed026600180070a7e02a2003c003000d024e0828077800601dc08940279f1a19943488026806700cc0cc408f84d200cc11e408d800600142988089830a0a42043c0030a620012041c003010601c403d80cc8107000c0b680751445020600180e680d7159c2aa84951925017679f83b51d2d00ee0018b6e80530b440e68288800b007c00280a9000f071c0d04005803e033402e8113089200ec003802902620c541a38ef701860df407184b703420704069854308de001414a88aa80bb01dc003c01f00fe007c05980c500ba0334088836900760a74098820b04460134069806b01ca001c0d0405f83420704069405d803e0172026c1c1034100ee00f824f00c2007c01d804d022603040668449049e) (ReplayFast.packedGroup 6 0x9fc07d8071002201046ca8125004e09f41898101117601444a1828903820a3c2b080a08037001c00b80710022006c007810105ae34941468287013a09fc0118f2504fa08d401b401b800e01c4008800f051a3a1c039827e802f004c00780f9043d0056003813f0302063a009c007002e003c00a82d10036004c298804b000a0124085805b0cca1a4400e8125028a3b941418241050d0076003800f002a0b4400985310096005c0028049021601c4008805b0cc6196470c8d948027001c039800700e2004400b800f002a0b44002831d002600e402d8da719f6072473f86630906063c000867b13fa41c2009c00f002e00140218007001e005c002801b00e2004400f801304ee26641194013803e007400f80130055007e0038e2b000e002400f83c50676003c0148015063a005c00282d1024a051408e81c5034e06f412088b90d19007e0078017000a006c01f401d800e003c00a82d1026e0c24092801f005e00740e281e2805f001c0078145002a0b440e281bc8057001c7158007001e006c00a806105a200ec0ec8030802f001c0398016803f07140cf4017800e006c007810100e2007c00b803d005e00cc026802b0559013611a8006805700f4007801505a20134003800f007a01c400f8017005e0c4c0158107000e01c400b8055001e007c01e802f1e26006c155801308da032c060902a805f003c02b802f04fd015e003800f00e2015a01ec007002e007c007801500e23aec18f40178012001c00f83c5001e00540808017013e3acc18f4017800e0024020805d045a003c08088bb067600f400f8017078a005402a801b00e211b40658e23147241fc7f0405d80aa006c007854c803f001c007805d0a62007a030c007085e077434e81450699017602e800f002a018a02ec00f002a0b741444015800e01cc00a405780ba004200ac00700ae0054007853100e200441a2805d99f602941464057800e00540078531003601c400880411c5608b4092805700c2001c007801b08d601c4065805d068901860ee80f700b619943488db700c209f4834827e80c307746d2823304d226941184057802a046c0038009078a010411688bb001e14c41a0801b020201c423680cb00ba015c0028313002e0fe202ec01b001e017414181c703510176060845501b1005602a801b001e1534003800f002a04dc030801300360a2a019c007001e00e4038801119f600ca00ac00700c2005419d80730026006c007846d0c8e017200ac00700c2046c2fe801500d90186007800280bf056c0e081bc80ab001c039853300aa14fc02ec007001e00e40388011002600c4743803280ab001c534800700ba006c007801308da14fc7158141071e3ab42ab856300be17e408d806900a9017e00d800f002611b44e7805f0626001202fc01b001e004c23689cf062e010a014c029000d017600785330005006e007801b0a6e000a00dc543001e012c00d80558086001200dc543000e003c038805d0182012c18985370026004402a8e87020a00cc00d8c6d1c560d94092830b1c5900ce003803300450176007804b0a860d1202bc53100910156003808f050d01360e6827e809701cc00340499dca09fa01ec007040e084c0a087708077001c11c8181031500be0a581c3034d00a604981810549008e02a8006803b175c194805d1c19004e0038071003a004c020800f003e008c29982e48047001c00e8013007a010404e800f0796007c01183910ace155c6e8833f028a14c400a8e9901ee03d4017800b1bfe083401d853708de1a743998771000e007c29b85ad00e2004404e805b0052198c002865905620ad40259099017207cc702403b800e00740078533003d00a67728dd506ce09f200ec00700ea001c004803b00e20cfc1e581451bfe083404e806d1c560054005801d05ca3a6407a8087005208fc15982b108ee250c09985008037006c168403b800e00ec11640439dca3a5413f403f9d2a08ca01dc007001e0f2c0a2809d002a002c020803d1d3203d400e80290a660024003833f047e021c08d83cb028a381434e842d07da0e4415b856709321402014c0f70eaa001200ec007002a3a6408d8145079603d470283f105e9004e1168006801f01d4003400980ae001e0048013001e001c74a807d00d5004e0078007002603ac05a801d010625ec09a80af02f100760038029001e004c075801d12f604d200ec00f0026001c05a80eb012204ac00382cf0a6a049c037803e8027004c024801c805301ec0084025806a07ea007c00f002714e4003400f8026001c004800f015a00940658029002203242a58007011a03fa014c013000e00240078025005215240684029800e134c10a80c3039601e2007c0250012012400780f300520382007c049002200ec0128009001e03240658f29000e03f421e80fe801f012400880250012010c024801119f6012401280cb0022032401d80130012041400389c3017e03f416c8011009a141c4fc800f06ca19dc0e481490222260c08d80650d6e3cec06e404d800e270c05f8499039605aa01dc0250026002400380e7022e048405680cf05b6053c4528381087a041444783ed10b1009603e80068027004c0308024805325ec008402580520594009c545000d0026003807b0a72004a003c03b00be025c012836501ca02a4062843b000e055c004883d1ce9))) (q (q (ReplayFast.packedGroup 4 0x6ea010c007002e00342988071002206c40108325033100860038071002203140278066803f004c00d82170382089200ec00700e20a8c173801b001a14c4016891f01f2001c0068531002601c40088219046e085c26f82028037001c009800f003a089c74a801a803b003c00cc00700e603e400240178026084400b80f904b9005e02f800f8012001c006853100060c5c08080711d763acc0ca84a30ac201040a3809e801b001c039800f002e04540068007001e006400b400d800e003c03880171dca003400f809302020074010818b046a0112010c007001e01c40088013008d0076003807100220324007801d01f6016c33286911c5604940af80230a6e0082011c007002e00747158125001e3b94006801f0126008c00780ec8047001c07d801700e2004402d86650d2203240af842f0cc6196432f8d9d0cce1cc4007810100b219fc00080df05da3b2a00fc00700e200440098024803b004c0078053002d006e03986bc802f001c03a800700e6004c10f827f01f6021400b83651dfa388200bc0090036005c692801d00060c4c13f801f050e01440138023031200da013c3bf0026116c0514023803a153200fc0070026087c07d807104e2004200ec0070026087c039827f01f6007404c8286803b002400380171a4a004c10f801b00e6) (ReplayFast.packedGroup 3 0x5e002800f060d001600a809d0026001400c8e950d790056006853f000e0024006853100060c5c0808013003a00540258005002e006c04f801f023e17d41fb854308d9007e0038009002a00342988003020200740258005002e006c04f833b1dc20c5c1ff85e90915006e00381671c55005e0048007003a012c002800d0a62000c00a88bb00820cec18b8101059a006c77083c30782005c79583e30a2d006e003800d0a62004c0bd8150802f001c00a833b00820b34038804b01960034298854308da242438d4015800e006c0068531002e01cc00a4017800e005c00f8071002200840c68085053200d44e286e302ee)) (q (ReplayFast.packedGroup 2 0x143415740018012001c0388011001a14c40628003062e005419f80d70026002c04a809d005204040028133077e005c16885f507ee10bc29f80bd05ca38ac135812503de3694346868f0cf21964000809a801700240038005001a14c4001853f002a0274014833f020204cc038800b008206da000c0010a9d) (ReplayFast.packedGroup 1 0x1c03a8005001e005404e80030002061a001c0070012005404e8005001a14c40018029067e04040998317010e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24883 : (runProg 6 (evenMask 217) (s24883,get4 s24883 0) p24883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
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
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h22 h24 h36 h38 h44 h72 h74 h85 h88 h108 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u6 (R u1 Z40 1) 6) 10)
  have u70 := (R u6 Z247 6)
  have u86 := (R u22 Z1095 22)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s24883 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4652,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1378 91),Z6628,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2381,Z7445,Z2381,Z2381⟩,Z3219⟩,⟨⟨Z406,(R Z5667 u36 36),Z406,Z406⟩,⟨(R u27 Z1570 27),(R Z6816 u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2537,Z7555,Z2537,Z2537⟩,Z3443⟩,⟨⟨(R u6 Z679 6),Z6137,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u101 Z1898 101),Z7085,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2748 u85 85),Z7718,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3696⟩,⟨⟨(R u22 Z884 22),(R Z6417 u85 85),(R u22 Z884 22),(R u22 Z884 22)⟩,⟨(R u44 Z2175 44),Z7298,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2974 121),Z7838,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4164⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4911 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z1399 27),Z6740,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2427,Z7466,Z2427,Z2427⟩,Z3271⟩,⟨⟨(R u10 (R Z484 u2 2) 10),(R Z5787 u36 36),(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6846,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2585,(R Z7587 u85 85),Z2585,Z2585⟩,Z3519⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z6250,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u37 Z1962 37),(R Z7105 u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2829 u56 56),Z7743,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3775⟩,⟨⟨(R u27 Z938 27),Z6497,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u44 Z2233 44),Z7350,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4304 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5033,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1496,Z6778,Z1496,Z1496⟩,⟨Z2444,(R Z7491 u85 85),Z2444,Z2444⟩,(R u120 Z3304 120)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z5960,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1797,Z6872,Z1797,Z1797⟩,⟨Z2623,(R Z7609 u85 85),Z2623,Z2623⟩,Z3591⟩,⟨⟨Z761,Z6316,Z761,Z761⟩,⟨(R u101 Z2000 101),Z7136,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2899 120),Z7772,(R u120 Z2899 120),(R u120 Z2899 120)⟩,Z3861⟩,⟨⟨(R u22 (R u6 Z1101 6) 22),Z6529,(R u22 (R u6 Z1101 6) 22),(R u22 (R u6 Z1101 6) 22)⟩,⟨(R u101 Z2307 101),Z7397,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3137 121),Z4468⟩⟩,⟨⟨⟨Z318,Z5184,Z318,Z318⟩,⟨(R u22 Z1518 22),Z6797,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2475,Z7525,Z2475,Z2475⟩,Z3373⟩,⟨⟨(R Z642 u5 5),Z6009,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1866 u108 108),Z7064,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2673 u36 36) u56 56),Z7692,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3642⟩,⟨⟨(R Z801 u8 8),Z6364,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u121 Z2106 121),Z7160,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2938 121),Z7804,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4088⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z6598,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2356,(R Z7417 u85 85),Z2356,Z2356⟩,Z3192,(R Z4556 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4668,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u91 Z1382 91),Z6681,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2392,Z7450,Z2392,Z2392⟩,Z3251⟩,⟨⟨(R u65 Z450 65),(R (R Z5714 u36 36) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1598 91),Z6833,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2557,Z7560,Z2557,Z2557⟩,Z3465⟩,⟨⟨(R u10 Z684 10),Z6146,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u101 Z1903 101),Z7090,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u22 Z2771 22),Z7723,(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3729⟩,⟨⟨(R u22 Z896 22),(R Z6425 u85 85),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z2207,Z7305,Z2207,Z2207⟩,⟨(R u121 Z2978 121),Z7844,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4939 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1423 91),Z6745,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2432,Z7476,Z2432,Z2432⟩,Z3280⟩,⟨⟨(R u27 Z531 27),Z5820,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),Z6853,(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨Z2589,(R Z7595 u85 85),Z2589,Z2589⟩,Z3538⟩,⟨⟨Z728,Z6262,Z728,Z728⟩,⟨(R u37 Z1972 37),Z7120,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2837 120),Z7747,(R u120 Z2837 120),(R u120 Z2837 120)⟩,Z3789⟩,⟨⟨(R u27 Z954 27),Z6510,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u44 Z2242 44),Z7356,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u44 Z3072 44),(R Z4400 u87 87)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z5070,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u22 Z1502 22),Z6783,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u44 Z2448 44),(R Z7497 u85 85),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3319⟩,⟨⟨(R u44 Z583 44),Z5972,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1814,Z6877,Z1814,Z1814⟩,⟨Z2639,(R Z7619 u85 85),Z2639,Z2639⟩,Z3613⟩,⟨⟨Z770,Z6334,Z770,Z770⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7141,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u120 (R u88 Z2904 88) 120),Z7782,(R u120 (R u88 Z2904 88) 120),(R u120 (R u88 Z2904 88) 120)⟩,Z3874⟩,⟨⟨(R u22 (R u6 Z1112 6) 22),Z6540,(R u22 (R u6 Z1112 6) 22),(R u22 (R u6 Z1112 6) 22)⟩,⟨(R u101 Z2316 101),Z7402,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3149 121),Z4504⟩⟩,⟨⟨⟨(R u72 Z331 72),(R (R Z5376 u36 36) u84 84),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R (R Z1547 u86 86) u96 96),Z6802,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R Z2483 u108 108),Z7534,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3380⟩,⟨⟨Z647,Z6020,Z647,Z647⟩,⟨(R u37 Z1879 37),(R Z7069 u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2684 120),Z7696,(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3649⟩,⟨⟨Z810,Z6378,Z810,Z810⟩,⟨(R u44 (R u10 Z2130 10) 44),Z7164,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2943 121),Z7809,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4112⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z6613,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2366,(R Z7421 u85 85),Z2366,Z2366⟩,Z3198,(R Z4572 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4692,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z1387 91),Z6695,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2406,Z7455,Z2406,Z2406⟩,Z3260⟩,⟨⟨(R u10 Z466 10),(R Z5763 u36 36),(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1629,Z6837,Z1629,Z1629⟩,⟨Z2571,Z7564,Z2571,Z2571⟩,Z3472⟩,⟨⟨(R u10 (R u6 Z689 6) 10),Z6161,(R u10 (R u6 Z689 6) 10),(R u10 (R u6 Z689 6) 10)⟩,⟨(R u101 Z1934 101),(R Z7096 u85 85),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u120 Z2790 120),Z7729,(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3746⟩,⟨⟨Z918,(R Z6434 u85 85),Z918,Z918⟩,⟨(R Z2220 u108 108),Z7317,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2982 121),Z7851,(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4220⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5014 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1447,Z6768,Z1447,Z1447⟩,⟨(R u44 Z2436 44),Z7481,(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R Z3290 u56 56)⟩,⟨⟨(R u91 Z548 91),Z5874,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1760,Z6858,Z1760,Z1760⟩,⟨Z2593,(R Z7600 u85 85),Z2593,Z2593⟩,Z3563⟩,⟨⟨Z739,Z6285,Z739,Z739⟩,⟨(R u101 Z1986 101),Z7125,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u120 (R u88 Z2889 88) 120),Z7759,(R u120 (R u88 Z2889 88) 120),(R u120 (R u88 Z2889 88) 120)⟩,Z3816⟩,⟨⟨Z1005,Z6516,Z1005,Z1005⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7372,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R Z3101 u108 108),Z4424⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),(R Z5085 u84 84),(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z1507,Z6788,Z1507,Z1507⟩,⟨(R u44 Z2452 44),Z7513,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3339⟩,⟨⟨(R Z616 u108 108),(R Z5980 u85 85),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1847,Z6882,Z1847,Z1847⟩,⟨Z2646,(R Z7624 u85 85),Z2646,Z2646⟩,Z3619⟩,⟨⟨Z774,Z6341,Z774,Z774⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z7146,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2930 121),Z7788,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3881⟩,⟨⟨Z1164,Z6561,Z1164,Z1164⟩,⟨Z2329,Z7407,Z2329,Z2329⟩,Z3160,(R Z4520 u96 96)⟩⟩,⟨⟨⟨(R u88 (R u72 Z385 72) 88),(R Z5416 u84 84),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R Z1551 u86 86),(R Z6807 u85 85),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u57 Z2490 57),Z7540,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3386⟩,⟨⟨Z668,Z6028,Z668,Z668⟩,⟨(R u101 Z1889 101),Z7076,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2700,Z7703,Z2700,Z2700⟩,Z3665⟩,⟨⟨(R u72 Z818 72),Z6392,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z2160,Z7169,Z2160,Z2160⟩,⟨(R u57 Z2948 57),Z7813,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4128 u84 84)⟩,⟨⟨Z1329,Z6618,Z1329,Z1329⟩,⟨Z2370,Z7436,Z2370,Z2370⟩,Z3202,Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4724,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z1393 91),Z6734,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2415,Z7462,Z2415,Z2415⟩,Z3265⟩,⟨⟨(R u10 Z478 10),(R Z5774 u36 36),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6842,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2579,(R Z7583 u85 85),Z2579,Z2579⟩,Z3508⟩,⟨⟨Z701,Z6237,Z701,Z701⟩,⟨Z1958,(R Z7101 u85 85),Z1958,Z1958⟩,⟨Z2806,Z7737,Z2806,Z2806⟩,Z3754⟩,⟨⟨(R Z933 u84 84),(R Z6441 u85 85),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u44 Z2226 44),(R Z7330 u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4272 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5022,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1476,Z6774,Z1476,Z1476⟩,⟨(R u44 Z2440 44),Z7486,(R u44 Z2440 44),(R u44 Z2440 44)⟩,(R u120 Z3295 120)⟩,⟨⟨Z565,Z5922,Z565,Z565⟩,⟨Z1765,Z6862,Z1765,Z1765⟩,⟨Z2604,(R Z7604 u85 85),Z2604,Z2604⟩,Z3574⟩,⟨⟨Z753,(R Z6298 u85 85),Z753,Z753⟩,⟨(R u101 Z1996 101),Z7132,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 (R u88 Z2895 88) 120),Z7767,(R u120 (R u88 Z2895 88) 120),(R u120 (R u88 Z2895 88) 120)⟩,Z3835⟩,⟨⟨(R u22 Z1044 22),Z6523,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u37 Z2284 37),Z7385,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 Z3112 57),Z4444⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5149 u36 36),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1513,Z6792,Z1513,Z1513⟩,⟨Z2463,Z7518,Z2463,Z2463⟩,Z3353⟩,⟨⟨Z621,Z5997,Z621,Z621⟩,⟨Z1856,Z7058,Z1856,Z1856⟩,⟨Z2656,(R Z7631 u85 85),Z2656,Z2656⟩,Z3635⟩,⟨⟨Z781,(R Z6350 u85 85),Z781,Z781⟩,⟨(R u120 (R u72 Z2057 72) 120),Z7150,(R u120 (R u72 Z2057 72) 120),(R u120 (R u72 Z2057 72) 120)⟩,⟨(R u121 Z2934 121),Z7794,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4072⟩,⟨⟨(R Z1170 u24 24),Z6570,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z2350 u38 38),(R Z7412 u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3178,(R Z4536 u96 96)⟩⟩,⟨⟨⟨(R u72 Z397 72),(R (R Z5548 u36 36) u87 87),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u27 Z1559 27),(R Z6812 u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2523 121),Z7544,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3413⟩,⟨⟨(R u10 Z672 10),(R Z6117 u85 85),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u101 Z1894 101),Z7080,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2732 101),Z7708,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3689⟩,⟨⟨Z852,(R Z6405 u85 85),Z852,Z852⟩,⟨(R (R Z2167 u74 74) u108 108),Z7293,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R u57 Z2953 57),Z7834,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4150 u36 36)⟩,⟨⟨(R Z1356 u74 74),Z6622,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2377,Z7441,Z2377,Z2377⟩,Z3206,Z4620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4656,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1379 91),Z6654,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2382,Z7447,Z2382,Z2382⟩,Z3234⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z5669 u36 36),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u27 Z1572 27),(R Z6817 u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2541,Z7557,Z2541,Z2541⟩,Z3446⟩,⟨⟨(R u6 Z680 6),Z6138,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u101 Z1899 101),Z7086,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2753,Z7719,Z2753,Z2753⟩,Z3719⟩,⟨⟨(R u22 Z888 22),(R Z6418 u85 85),(R u22 Z888 22),(R u22 Z888 22)⟩,⟨(R u44 Z2179 44),Z7299,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2975 121),Z7840,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4914,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z1401 27),Z6742,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2429,Z7467,Z2429,Z2429⟩,Z3274⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z5789,(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨Z1712,Z6847,Z1712,Z1712⟩,⟨Z2586,(R Z7589 u85 85),Z2586,Z2586⟩,Z3521⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z6254,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u37 Z1969 37),(R Z7106 u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2830 u56 56),Z7744,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3776⟩,⟨⟨(R u27 Z941 27),Z6502,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u44 Z2235 44),Z7351,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3052,(R Z4308 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5039,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1499 u85 85),Z6779,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2445,(R Z7492 u85 85),Z2445,Z2445⟩,(R u120 Z3307 120)⟩,⟨⟨(R u10 Z579 10),Z5965,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1799,Z6873,Z1799,Z1799⟩,⟨Z2626,(R Z7610 u85 85),Z2626,Z2626⟩,Z3593⟩,⟨⟨Z764,Z6317,Z764,Z764⟩,⟨Z2009,Z7137,Z2009,Z2009⟩,⟨(R u120 (R u88 Z2900 88) 120),Z7773,(R u120 (R u88 Z2900 88) 120),(R u120 (R u88 Z2900 88) 120)⟩,Z3864⟩,⟨⟨(R u22 Z1102 22),Z6530,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u101 Z2310 101),(R Z7398 u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3138 121),(R Z4472 u96 96)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z5191,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1532,Z6798,Z1532,Z1532⟩,⟨Z2476,Z7527,Z2476,Z2476⟩,Z3375⟩,⟨⟨(R Z643 u5 5),Z6012,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1867,Z7065,Z1867,Z1867⟩,⟨(R u120 Z2674 120),Z7693,(R u120 Z2674 120),(R u120 Z2674 120)⟩,Z3644⟩,⟨⟨(R Z802 u8 8),Z6369,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z2112,Z7161,Z2112,Z2112⟩,⟨(R u121 Z2940 121),Z7805,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4092⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),Z6600,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2361,(R Z7418 u85 85),Z2361,Z2361⟩,Z3193,(R Z4560 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4672,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z1383 91),Z6689,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2398,Z7451,Z2398,Z2398⟩,Z3257⟩,⟨⟨(R Z455 u74 74),(R Z5737 u96 96),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1622,Z6834,Z1622,Z1622⟩,⟨Z2560,Z7561,Z2560,Z2560⟩,Z3469⟩,⟨⟨(R u6 Z685 6),Z6150,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨(R u101 Z1904 101),Z7091,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7724,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3742⟩,⟨⟨Z898,(R Z6426 u85 85),Z898,Z898⟩,⟨Z2214,Z7309,Z2214,Z2214⟩,⟨(R u121 Z2979 121),Z7846,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4942 u36 36) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1424 91),Z6746,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2433,Z7477,Z2433,Z2433⟩,Z3283⟩,⟨⟨(R u91 Z541 91),Z5844,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1752,Z6854,Z1752,Z1752⟩,⟨Z2590,(R Z7596 u85 85),Z2590,Z2590⟩,Z3539⟩,⟨⟨Z729,Z6264,Z729,Z729⟩,⟨(R u37 Z1973 37),Z7122,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2840 120),Z7755,(R u120 Z2840 120),(R u120 Z2840 120)⟩,Z3792⟩,⟨⟨(R u91 Z977 91),Z6513,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7362,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3074,(R Z4411 u87 87)⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z5071,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z1503,Z6784,Z1503,Z1503⟩,⟨Z2449,(R Z7498 u85 85),Z2449,Z2449⟩,Z3321⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5974,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1815,Z6878,Z1815,Z1815⟩,⟨Z2641,(R Z7620 u85 85),Z2641,Z2641⟩,Z3614⟩,⟨⟨Z771,Z6335,Z771,Z771⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z7142,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u120 (R u88 Z2905 88) 120),Z7784,(R u120 (R u88 Z2905 88) 120),(R u120 (R u88 Z2905 88) 120)⟩,Z3875⟩,⟨⟨(R u22 (R u6 Z1114 6) 22),Z6546,(R u22 (R u6 Z1114 6) 22),(R u22 (R u6 Z1114 6) 22)⟩,⟨(R u101 Z2317 101),Z7403,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3150 121),Z4508⟩⟩,⟨⟨⟨(R u72 Z335 72),(R (R Z5377 u36 36) u84 84),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R Z1548 u86 86) u96 96),Z6803,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2485,Z7535,Z2485,Z2485⟩,Z3382⟩,⟨⟨Z656,Z6021,Z656,Z656⟩,⟨(R u37 Z1880 37),Z7072,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2685 120),Z7697,(R u120 Z2685 120),(R u120 Z2685 120)⟩,Z3651⟩,⟨⟨(R u72 Z812 72),Z6386,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u44 (R u10 Z2132 10) 44),Z7165,(R u44 (R u10 Z2132 10) 44),(R u44 (R u10 Z2132 10) 44)⟩,⟨(R u121 Z2944 121),Z7810,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4116⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),Z6614,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2367,(R Z7422 u85 85),Z2367,Z2367⟩,Z3199,(R Z4580 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4700,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z1388 91),Z6701,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2407,Z7458,Z2407,Z2407⟩,Z3262⟩,⟨⟨(R u10 Z471 10),(R Z5769 u36 36),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1630 u24 24),Z6838,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2573,(R Z7578 u85 85),Z2573,Z2573⟩,Z3475⟩,⟨⟨(R u10 Z690 10),Z6166,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u101 Z1936 101),(R Z7097 u85 85),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u120 Z2791 120),Z7731,(R u120 Z2791 120),(R u120 Z2791 120)⟩,Z3749⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R Z6435 u85 85),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R Z2221 u108 108),Z7318,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7852,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4244⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5016 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1455,Z6770,Z1455,Z1455⟩,⟨Z2437,Z7482,Z2437,Z2437⟩,Z3291⟩,⟨⟨(R u91 Z550 91),Z5898,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1761,Z6859,Z1761,Z1761⟩,⟨Z2594,(R Z7601 u85 85),Z2594,Z2594⟩,Z3564⟩,⟨⟨Z747,Z6289,Z747,Z747⟩,⟨(R u101 Z1987 101),Z7127,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u120 (R u88 Z2892 88) 120),Z7761,(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩,Z3823⟩,⟨⟨(R Z1011 u24 24),Z6517,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2276,Z7373,Z2276,Z2276⟩,(R Z3103 u108 108),(R Z4428 u96 96)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z5103 u87 87),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u22 Z1509 22),Z6789,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u44 Z2453 44),Z7514,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3341⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5985,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1848,Z6883,Z1848,Z1848⟩,⟨Z2647,(R Z7625 u85 85),Z2647,Z2647⟩,Z3620⟩,⟨⟨Z775,Z6342,Z775,Z775⟩,⟨(R u72 Z2046 72),Z7147,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R u121 Z2931 121),Z7789,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3886⟩,⟨⟨Z1167,Z6564,Z1167,Z1167⟩,⟨Z2336,Z7408,Z2336,Z2336⟩,Z3172,(R Z4524 u96 96)⟩⟩,⟨⟨⟨(R u88 (R u72 Z387 72) 88),(R Z5529 u87 87),(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z6808 u85 85),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u57 Z2497 57),Z7541,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3388⟩,⟨⟨Z669,Z6106,Z669,Z669⟩,⟨(R u101 Z1890 101),Z7077,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2703 37),Z7704,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3666⟩,⟨⟨(R u72 Z821 72),Z6393,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R Z2164 u108 108),Z7170,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2950 57),Z7815,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4140⟩,⟨⟨Z1344,Z6619,Z1344,Z1344⟩,⟨Z2371,Z7438,Z2371,Z2371⟩,Z3203,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4728,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 Z1395 27),(R Z6735 u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2416,Z7463,Z2416,Z2416⟩,Z3267⟩,⟨⟨(R u10 (R Z480 u2 2) 10),(R Z5776 u36 36),(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6843,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2581,(R Z7584 u85 85),Z2581,Z2581⟩,Z3509⟩,⟨⟨Z707,(R Z6241 u85 85),Z707,Z707⟩,⟨(R u37 Z1959 37),(R Z7102 u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2821,Z7739,Z2821,Z2821⟩,Z3756⟩,⟨⟨(R Z934 u86 86),(R Z6442 u85 85),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u44 Z2227 44),Z7343,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4276 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5024,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1483,Z6775,Z1483,Z1483⟩,⟨(R u44 Z2441 44),Z7487,(R u44 Z2441 44),(R u44 Z2441 44)⟩,(R u120 Z3298 120)⟩,⟨⟨(R u10 Z567 10),Z5930,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R Z1786 u36 36),Z6869,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2616,(R Z7606 u85 85),Z2616,Z2616⟩,Z3575⟩,⟨⟨Z754,Z6305,Z754,Z754⟩,⟨(R u101 Z1997 101),Z7133,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2896 120),Z7768,(R u120 Z2896 120),(R u120 Z2896 120)⟩,Z3854⟩,⟨⟨(R u22 Z1046 22),Z6524,(R u22 Z1046 22),(R u22 Z1046 22)⟩,⟨(R u37 Z2285 37),Z7388,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3118 57),Z4448⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),Z5175,(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R u22 Z1514 22),(R Z6793 u85 85),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2464,Z7520,Z2464,Z2464⟩,Z3355⟩,⟨⟨Z622,Z5998,Z622,Z622⟩,⟨Z1857,Z7059,Z1857,Z1857⟩,⟨Z2662,Z7688,Z2662,Z2662⟩,Z3637⟩,⟨⟨Z787,(R Z6352 u85 85),Z787,Z787⟩,⟨(R u121 Z2093 121),Z7151,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2935 121),Z7795,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4080 u96 96)⟩,⟨⟨(R Z1173 u24 24),Z6572,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2351 u38 38),(R Z7413 u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3180,(R Z4544 u96 96)⟩⟩,⟨⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z5550 u36 36) u87 87),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u27 Z1560 27),(R Z6813 u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2525 121),Z7552,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3415⟩,⟨⟨(R u6 Z673 6),(R Z6118 u85 85),(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u101 Z1895 101),Z7081,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2734 101),Z7709,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3690⟩,⟨⟨(R u65 Z859 65),(R Z6406 u85 85),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z2168 u74 74),(R Z7294 u85 85),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u57 Z2954 57),Z7835,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4152 u36 36)⟩,⟨⟨(R Z1357 u74 74),Z6624,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2378,Z7442,Z2378,Z2378⟩,Z3208,Z4624⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4662,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z1380 91),Z6659,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2388,Z7448,Z2388,Z2388⟩,Z3245⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z5708 u36 36) u96 96),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1591 91),Z6829,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2553,Z7558,Z2553,Z2553⟩,Z3449⟩,⟨⟨(R u10 (R u6 Z682 6) 10),Z6140,(R u10 (R u6 Z682 6) 10),(R u10 (R u6 Z682 6) 10)⟩,⟨(R u101 Z1901 101),Z7087,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u22 Z2760 22),Z7720,(R u22 Z2760 22),(R u22 Z2760 22)⟩,Z3726⟩,⟨⟨(R u22 Z890 22),(R Z6419 u85 85),(R u22 Z890 22),(R u22 Z890 22)⟩,⟨Z2181,Z7301,Z2181,Z2181⟩,⟨(R u121 Z2976 121),Z7841,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4180⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4918,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u27 Z1402 27),Z6743,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2430,Z7474,Z2430,Z2430⟩,Z3276⟩,⟨⟨Z512,Z5793,Z512,Z512⟩,⟨(R (R Z1733 u36 36) u38 38),Z6848,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2587,(R Z7591 u85 85),Z2587,Z2587⟩,Z3524⟩,⟨⟨Z724,Z6256,Z724,Z724⟩,⟨(R u37 Z1970 37),Z7118,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2833 120),Z7745,(R u120 Z2833 120),(R u120 Z2833 120)⟩,Z3784⟩,⟨⟨(R u27 Z945 27),Z6504,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u44 Z2236 44),Z7352,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u44 Z3066 44),(R (R Z4380 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5055,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1500,(R Z6780 u85 85),Z1500,Z1500⟩,⟨(R u44 Z2446 44),(R Z7493 u85 85),(R u44 Z2446 44),(R u44 Z2446 44)⟩,(R Z3313 u96 96)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z5967,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1812,Z6875,Z1812,Z1812⟩,⟨Z2630,(R Z7611 u85 85),Z2630,Z2630⟩,Z3594⟩,⟨⟨Z765,Z6325,Z765,Z765⟩,⟨Z2011,Z7139,Z2011,Z2011⟩,⟨(R u120 (R u88 Z2901 88) 120),Z7774,(R u120 (R u88 Z2901 88) 120),(R u120 (R u88 Z2901 88) 120)⟩,Z3866⟩,⟨⟨(R u22 (R u6 Z1103 6) 22),Z6532,(R u22 (R u6 Z1103 6) 22),(R u22 (R u6 Z1103 6) 22)⟩,⟨(R u101 Z2311 101),Z7400,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3142 121),Z4480⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z5353 u36 36) u84 84),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1533,Z6800,Z1533,Z1533⟩,⟨Z2477,Z7528,Z2477,Z2477⟩,Z3376⟩,⟨⟨(R Z644 u5 5),Z6018,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1869 u108 108),Z7066,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2678 120),Z7694,(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3645⟩,⟨⟨(R Z803 u8 8),Z6370,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z2117,Z7162,Z2117,Z2117⟩,⟨(R u121 Z2941 121),Z7806,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4096⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),Z6605,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2362,(R Z7419 u85 85),Z2362,Z2362⟩,Z3194,(R Z4564 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4684,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z1384 91),Z6691,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2403,Z7452,Z2403,Z2403⟩,Z3258⟩,⟨⟨(R u10 Z460 10),(R Z5751 u96 96),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R Z1627 u24 24),Z6835,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2563,Z7562,Z2563,Z2563⟩,Z3470⟩,⟨⟨(R u6 Z686 6),Z6158,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R u101 Z1932 101),Z7092,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u120 Z2780 120),Z7725,(R u120 Z2780 120),(R u120 Z2780 120)⟩,Z3743⟩,⟨⟨(R u22 Z901 22),(R Z6429 u85 85),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R Z2217 u108 108),Z7312,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2980 121),Z7848,(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R Z4212 u96 96)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),(R Z4946 u84 84),(R (R Z87 u70 70) u74 74),(R (R Z87 u70 70) u74 74)⟩,⟨(R u91 Z1430 91),Z6747,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2434,Z7478,Z2434,Z2434⟩,(R Z3285 u56 56)⟩,⟨⟨(R u91 Z544 91),Z5851,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1754,Z6855,Z1754,Z1754⟩,⟨Z2591,(R Z7597 u85 85),Z2591,Z2591⟩,Z3540⟩,⟨⟨Z732,Z6270,Z732,Z732⟩,⟨(R u37 Z1974 37),Z7123,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2886 120),Z7756,(R u120 Z2886 120),(R u120 Z2886 120)⟩,Z3799⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z6514,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u44 Z2246 44),Z7368,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R Z3099 u108 108),(R Z4412 u87 87)⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),(R Z5082 u84 84),(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1504,Z6785,Z1504,Z1504⟩,⟨Z2450,(R Z7499 u85 85),Z2450,Z2450⟩,Z3326⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z5977 u85 85),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1817,Z6879,Z1817,Z1817⟩,⟨Z2642,(R Z7621 u85 85),Z2642,Z2642⟩,Z3615⟩,⟨⟨Z772,Z6336,Z772,Z772⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7143,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u120 Z2906 120),Z7785,(R u120 Z2906 120),(R u120 Z2906 120)⟩,Z3876⟩,⟨⟨(R u22 (R u6 Z1115 6) 22),Z6556,(R u22 (R u6 Z1115 6) 22),(R u22 (R u6 Z1115 6) 22)⟩,⟨(R u101 Z2320 101),Z7405,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3155,Z4512⟩⟩,⟨⟨⟨(R Z352 u87 87),(R (R Z5379 u36 36) u84 84),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1549 u96 96),Z6804,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R Z2486 u108 108),Z7536,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3384⟩,⟨⟨Z660,Z6022,Z660,Z660⟩,⟨(R u37 Z1885 37),Z7073,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2690 120),Z7700,(R u120 Z2690 120),(R u120 Z2690 120)⟩,Z3661⟩,⟨⟨(R u72 Z814 72),Z6388,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u10 Z2135 10),Z7166,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2945 121),Z7811,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4120⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z6616,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2368,Z7434,Z2368,Z2368⟩,Z3200,(R Z4584 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4704,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1390 91),Z6709,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2411,Z7459,Z2411,Z2411⟩,Z3263⟩,⟨⟨(R u10 Z472 10),(R Z5771 u36 36),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1632 u24 24),Z6839,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨Z2574,(R Z7579 u85 85),Z2574,Z2574⟩,Z3477⟩,⟨⟨(R u6 Z691 6),Z6234,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R u101 Z1937 101),(R Z7098 u85 85),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u120 Z2793 120),Z7732,(R u120 Z2793 120),(R u120 Z2793 120)⟩,Z3750⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z6438 u85 85),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z2222,(R Z7321 u85 85),Z2222,Z2222⟩,(R u57 (R u27 Z3012 27) 57),Z4248⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5018 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1469,Z6771,Z1469,Z1469⟩,⟨Z2438,Z7483,Z2438,Z2438⟩,(R u120 Z3292 120)⟩,⟨⟨(R u91 Z554 91),(R Z5902 u85 85),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1762,Z6860,Z1762,Z1762⟩,⟨Z2597,(R Z7602 u85 85),Z2597,Z2597⟩,Z3568⟩,⟨⟨Z751,Z6294,Z751,Z751⟩,⟨(R u101 Z1988 101),Z7129,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u120 Z2893 120),Z7765,(R u120 Z2893 120),(R u120 Z2893 120)⟩,Z3824⟩,⟨⟨Z1013,Z6521,Z1013,Z1013⟩,⟨(R u37 Z2278 37),Z7374,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3105,(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5137,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1510,Z6790,Z1510,Z1510⟩,⟨(R u44 Z2454 44),Z7516,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3351⟩,⟨⟨Z618,Z5986,Z618,Z618⟩,⟨Z1851,Z7054,Z1851,Z1851⟩,⟨Z2649,(R Z7627 u85 85),Z2649,Z2649⟩,Z3632⟩,⟨⟨Z777,Z6344,Z777,Z777⟩,⟨(R u120 Z2054 120),Z7148,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u121 Z2932 121),Z7790,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3891⟩,⟨⟨Z1168,Z6566,Z1168,Z1168⟩,⟨Z2345,Z7409,Z2345,Z2345⟩,Z3173,(R Z4528 u96 96)⟩⟩,⟨⟨⟨(R u88 (R u72 Z389 72) 88),(R (R (R Z5532 u36 36) u87 87) u96 96),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u27 Z1554 27),(R Z6809 u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2516 121),Z7542,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3390⟩,⟨⟨Z670,Z6112,Z670,Z670⟩,⟨(R u101 Z1891 101),Z7078,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2716 37),Z7706,(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3668⟩,⟨⟨(R Z826 u96 96),Z6394,(R Z826 u96 96),(R Z826 u96 96)⟩,⟨(R (R Z2165 u74 74) u108 108),Z7171,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R u57 Z2951 57),Z7816,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4144⟩,⟨⟨Z1351,Z6620,Z1351,Z1351⟩,⟨Z2374,Z7439,Z2374,Z2374⟩,Z3204,Z4612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4732,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z1396 27),Z6737,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2418,Z7464,Z2418,Z2418⟩,Z3268⟩,⟨⟨(R u10 (R Z481 u2 2) 10),(R Z5780 u36 36),(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6844,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2583,(R Z7585 u85 85),Z2583,Z2583⟩,Z3512⟩,⟨⟨Z713,(R Z6242 u85 85),Z713,Z713⟩,⟨(R u37 Z1960 37),(R Z7103 u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2826,Z7740,Z2826,Z2826⟩,Z3757⟩,⟨⟨(R (R Z935 u84 84) u86 86),(R Z6445 u85 85),(R (R Z935 u84 84) u86 86),(R (R Z935 u84 84) u86 86)⟩,⟨(R u44 Z2229 44),Z7345,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4288 u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5026,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1494 u85 85),Z6776,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u44 Z2442 44),Z7488,(R u44 Z2442 44),(R u44 Z2442 44)⟩,(R u120 Z3301 120)⟩,⟨⟨(R u44 (R u10 Z569 10) 44),Z5938,(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R Z1787 u36 36),Z6870,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2618,(R Z7607 u85 85),Z2618,Z2618⟩,Z3577⟩,⟨⟨Z759,Z6310,Z759,Z759⟩,⟨(R u101 Z1998 101),Z7134,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 Z2897 120),Z7770,(R u120 Z2897 120),(R u120 Z2897 120)⟩,Z3859⟩,⟨⟨(R Z1068 u5 5),Z6525,(R Z1068 u5 5),(R Z1068 u5 5)⟩,⟨(R u37 Z2291 37),Z7390,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3132 121),Z4460⟩⟩,⟨⟨⟨Z300,Z5178,Z300,Z300⟩,⟨(R u22 Z1515 22),Z6795,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2465,Z7521,Z2465,Z2465⟩,Z3359⟩,⟨⟨(R Z639 u5 5),Z6000,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1860,Z7060,Z1860,Z1860⟩,⟨(R (R Z2668 u36 36) u56 56),Z7689,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3639⟩,⟨⟨Z796,Z6357,Z796,Z796⟩,⟨(R u121 Z2100 121),Z7158,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2936 121),Z7796,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4082 u36 36)⟩,⟨⟨Z1254,Z6593,Z1254,Z1254⟩,⟨(R Z2353 u38 38),(R Z7414 u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3181,(R Z4548 u96 96)⟩⟩,⟨⟨⟨(R u88 (R u72 Z399 72) 88),(R Z5569 u87 87),(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨(R u27 Z1564 27),(R Z6814 u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2529 121),Z7553,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3417⟩,⟨⟨(R u10 (R u6 Z676 6) 10),(R Z6120 u85 85),(R u10 (R u6 Z676 6) 10),(R u10 (R u6 Z676 6) 10)⟩,⟨(R u101 Z1896 101),(R Z7082 u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2738 101),Z7710,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3691⟩,⟨⟨(R u65 Z866 65),(R Z6410 u85 85),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z2169 u74 74) u108 108),Z7296,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨(R u57 Z2955 57),Z7836,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4156⟩,⟨⟨(R u27 Z1363 27),Z6625,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2379,Z7443,Z2379,Z2379⟩,Z3210,Z4640⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4664,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z1381 91),Z6665,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2389,Z7449,Z2389,Z2389⟩,Z3247⟩,⟨⟨(R u65 Z443 65),(R (R Z5712 u36 36) u96 96),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1592 91),Z6831,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2554,Z7559,Z2554,Z2554⟩,Z3463⟩,⟨⟨(R u10 Z683 10),Z6145,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u101 Z1902 101),Z7089,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u22 Z2762 22),Z7722,(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3727⟩,⟨⟨(R u22 Z894 22),(R Z6420 u85 85),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z2196,Z7304,Z2196,Z2196⟩,⟨(R u121 Z2977 121),Z7843,(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4920,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z1403 27),Z6744,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2431,Z7475,Z2431,Z2431⟩,Z3277⟩,⟨⟨(R u27 Z518 27),Z5799,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z6850,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨Z2588,(R Z7594 u85 85),Z2588,Z2588⟩,Z3536⟩,⟨⟨Z726,Z6261,Z726,Z726⟩,⟨(R u37 Z1971 37),Z7119,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2834 120),Z7746,(R u120 Z2834 120),(R u120 Z2834 120)⟩,Z3786⟩,⟨⟨(R u27 Z947 27),Z6509,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u44 Z2239 44),Z7354,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u44 Z3069 44),(R (R Z4384 u36 36) u87 87)⟩⟩,⟨⟨⟨Z141,(R Z5063 u36 36),Z141,Z141⟩,⟨Z1501,Z6782,Z1501,Z1501⟩,⟨(R u44 Z2447 44),(R Z7495 u85 85),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3317⟩,⟨⟨(R u44 (R u10 Z581 10) 44),Z5970,(R u44 (R u10 Z581 10) 44),(R u44 (R u10 Z581 10) 44)⟩,⟨Z1813,Z6876,Z1813,Z1813⟩,⟨Z2632,(R Z7618 u85 85),Z2632,Z2632⟩,Z3595⟩,⟨⟨Z768,Z6333,Z768,Z768⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z7140,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u120 (R u88 Z2903 88) 120),Z7775,(R u120 (R u88 Z2903 88) 120),(R u120 (R u88 Z2903 88) 120)⟩,Z3868⟩,⟨⟨(R u22 (R u6 Z1105 6) 22),Z6536,(R u22 (R u6 Z1105 6) 22),(R u22 (R u6 Z1105 6) 22)⟩,⟨(R u101 Z2313 101),Z7401,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3144 121),Z4502⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R Z5360 u84 84),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1545,Z6801,Z1545,Z1545⟩,⟨(R Z2482 u108 108),Z7531,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3378⟩,⟨⟨Z645,Z6019,Z645,Z645⟩,⟨(R Z1870 u108 108),Z7068,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2679 120),Z7695,(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z3647⟩,⟨⟨Z807,Z6371,Z807,Z807⟩,⟨(R u44 Z2128 44),Z7163,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2942 121),Z7807,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4102⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z6609,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2365,(R Z7420 u85 85),Z2365,Z2365⟩,Z3197,(R Z4568 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4688,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z1385 91),Z6694,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2404,Z7453,Z2404,Z2404⟩,Z3259⟩,⟨⟨(R u10 Z463 10),(R Z5761 u36 36),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R Z1628 u24 24),Z6836,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2570,Z7563,Z2570,Z2570⟩,Z3471⟩,⟨⟨(R u10 (R u6 Z688 6) 10),Z6160,(R u10 (R u6 Z688 6) 10),(R u10 (R u6 Z688 6) 10)⟩,⟨(R u101 Z1933 101),Z7093,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u120 Z2781 120),Z7726,(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3745⟩,⟨⟨(R Z907 u2 2),(R Z6433 u85 85),(R Z907 u2 2),(R Z907 u2 2)⟩,⟨(R Z2219 u108 108),Z7316,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2981 121),Z7850,(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4216 u36 36)⟩⟩,⟨⟨⟨Z88,(R Z5012 u36 36),Z88,Z88⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z6766 u85 85),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨Z2435,Z7480,Z2435,Z2435⟩,(R Z3289 u56 56)⟩,⟨⟨(R u91 Z546 91),Z5852,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1759,Z6857,Z1759,Z1759⟩,⟨Z2592,(R Z7599 u85 85),Z2592,Z2592⟩,Z3542⟩,⟨⟨Z733,Z6273,Z733,Z733⟩,⟨(R u101 Z1985 101),Z7124,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u120 Z2888 120),Z7757,(R u120 Z2888 120),(R u120 Z2888 120)⟩,Z3811⟩,⟨⟨Z1004,Z6515,Z1004,Z1004⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7371,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3100,(R Z4416 u87 87)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),(R Z5083 u84 84),(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨(R u22 Z1505 22),Z6787,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2451,Z7512,Z2451,Z2451⟩,Z3327⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z5978 u85 85),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1845,Z6881,Z1845,Z1845⟩,⟨Z2645,(R Z7623 u85 85),Z2645,Z2645⟩,Z3616⟩,⟨⟨Z773,Z6338,Z773,Z773⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z7144,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R u57 Z2929 57),Z7786,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3880⟩,⟨⟨Z1160,Z6558,Z1160,Z1160⟩,⟨(R u101 Z2322 101),Z7406,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3158,(R (R Z4516 u36 36) u96 96)⟩⟩,⟨⟨⟨(R u72 Z384 72),(R Z5402 u84 84),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R (R Z1550 u86 86) u96 96),Z6805,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R Z2487 u108 108),Z7537,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3385⟩,⟨⟨Z666,Z6024,Z666,Z666⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7074,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2697 u84 84),Z7702,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3663⟩,⟨⟨Z816,Z6390,Z816,Z816⟩,⟨Z2148,Z7167,Z2148,Z2148⟩,⟨(R u57 Z2947 57),Z7812,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4124⟩,⟨⟨Z1307,Z6617,Z1307,Z1307⟩,⟨Z2369,Z7435,Z2369,Z2369⟩,Z3201,(R Z4588 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z1391 91),Z6733,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2414,Z7460,Z2414,Z2414⟩,Z3264⟩,⟨⟨(R u10 Z475 10),(R Z5773 u36 36),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6840,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2577,(R Z7580 u85 85),Z2577,Z2577⟩,Z3495⟩,⟨⟨Z700,Z6236,Z700,Z700⟩,⟨(R u101 Z1939 101),(R Z7099 u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2804 u86 86),Z7733,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3752⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z6440 u85 85),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u44 Z2224 44),(R Z7324 u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4264 u84 84)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5021,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1470,Z6773,Z1470,Z1470⟩,⟨Z2439,Z7484,Z2439,Z2439⟩,Z3293⟩,⟨⟨(R u91 Z557 91),Z5918,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1763,Z6861,Z1763,Z1763⟩,⟨Z2600,(R Z7603 u85 85),Z2600,Z2600⟩,Z3572⟩,⟨⟨Z752,(R Z6297 u85 85),Z752,Z752⟩,⟨(R u101 Z1995 101),Z7131,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 (R u88 Z2894 88) 120),Z7766,(R u120 (R u88 Z2894 88) 120),(R u120 (R u88 Z2894 88) 120)⟩,Z3830⟩,⟨⟨(R u22 Z1043 22),Z6522,(R u22 Z1043 22),(R u22 Z1043 22)⟩,⟨(R u37 Z2281 37),Z7375,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 Z3106 57),Z4436⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z5148 u36 36),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u22 Z1511 22),Z6791,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2455,Z7517,Z2455,Z2455⟩,Z3352⟩,⟨⟨Z619,Z5992,Z619,Z619⟩,⟨Z1854,(R Z7055 u85 85),Z1854,Z1854⟩,⟨Z2651,(R Z7629 u85 85),Z2651,Z2651⟩,Z3633⟩,⟨⟨Z780,(R Z6349 u85 85),Z780,Z780⟩,⟨(R u120 (R u72 Z2056 72) 120),Z7149,(R u120 (R u72 Z2056 72) 120),(R u120 (R u72 Z2056 72) 120)⟩,⟨(R u121 Z2933 121),Z7792,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4052⟩,⟨⟨(R Z1169 u24 24),Z6569,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2348,Z7410,Z2348,Z2348⟩,Z3174,(R Z4532 u96 96)⟩⟩,⟨⟨⟨(R u88 (R u72 Z396 72) 88),(R (R Z5544 u36 36) u87 87),(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨(R u27 Z1558 27),(R Z6810 u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2519 121),Z7543,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3412⟩,⟨⟨Z671,Z6114,Z671,Z671⟩,⟨(R u101 Z1892 101),Z7079,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2729 101),Z7707,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3670⟩,⟨⟨(R u1 Z836 1),Z6398,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R (R Z2166 u74 74) u108 108),Z7172,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u57 Z2952 57),Z7817,(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4148 u96 96)⟩,⟨⟨Z1355,Z6621,Z1355,Z1355⟩,⟨Z2376,Z7440,Z2376,Z2376⟩,Z3205,Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4904,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z1398 27),Z6738,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2421,Z7465,Z2421,Z2421⟩,Z3270⟩,⟨⟨(R u10 (R Z483 u2 2) 10),(R Z5782 u36 36),(R u10 (R Z483 u2 2) 10),(R u10 (R Z483 u2 2) 10)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6845,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2584,(R Z7586 u85 85),Z2584,Z2584⟩,Z3515⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z6249,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨(R u37 Z1961 37),(R Z7104 u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2827 u56 56),Z7742,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3763⟩,⟨⟨Z936,Z6494,Z936,Z936⟩,⟨(R u44 Z2230 44),Z7348,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4292 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5029,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1495 u85 85),Z6777,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2443,(R Z7490 u85 85),Z2443,Z2443⟩,Z3302⟩,⟨⟨(R u10 Z576 10),Z5946,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R Z1788 u36 36),Z6871,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2621,(R Z7608 u85 85),Z2621,Z2621⟩,Z3589⟩,⟨⟨Z760,Z6314,Z760,Z760⟩,⟨(R u101 Z1999 101),Z7135,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 (R u88 Z2898 88) 120),Z7771,(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩,Z3860⟩,⟨⟨(R u22 Z1100 22),Z6526,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u101 Z2304 101),Z7395,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3136 121),Z4464⟩⟩,⟨⟨⟨Z317,Z5180,Z317,Z317⟩,⟨Z1516,Z6796,Z1516,Z1516⟩,⟨Z2471,Z7523,Z2471,Z2471⟩,Z3372⟩,⟨⟨(R Z640 u5 5),Z6005,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1865 u108 108),Z7062,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2672 u36 36) u56 56),Z7691,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3641⟩,⟨⟨(R Z799 u8 8),Z6358,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u121 Z2102 121),Z7159,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2937 121),Z7803,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4084 u36 36)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z6596,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2355 u38 38),(R Z7415 u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3188,(R Z4552 u96 96)⟩⟩,⟨⟨⟨(R u72 (R Z401 u70 70) 72),(R Z5585 u87 87),(R u72 (R Z401 u70 70) 72),(R u72 (R Z401 u70 70) 72)⟩,⟨(R u27 Z1565 27),(R Z6815 u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2532 121),Z7554,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3441⟩,⟨⟨(R u10 Z678 10),Z6125,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u101 Z1897 101),Z7084,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2740 101),Z7711,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3694⟩,⟨⟨Z883,(R Z6413 u85 85),Z883,Z883⟩,⟨Z2170,Z7297,Z2170,Z2170⟩,⟨(R u121 Z2973 121),Z7837,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4160⟩,⟨⟨(R u27 Z1377 27),Z6626,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2380,Z7444,Z2380,Z2380⟩,Z3211,Z4644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24883 ok24883)
