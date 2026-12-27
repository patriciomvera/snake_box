import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s33284 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457383) (lf 9445777921807710224476) (lf 57349)) (node (lf 59926672416781) (lf 9150368772665060474908) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040714383) (lf 891811141905858572) (lf 16040714383) (lf 16040714383)) (node (lf 9372026984762366017742) (lf 1062927584633323534) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1225005489071439884) (lf 131954482839580) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 1080969475564880040) (lf 1135039058096914462) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 105181121531399715324264476) (lf 1112485875990003748) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2089207) (lf 14764703812) (lf 2089207) (lf 2089207))) (node (node (lf 86441664369572614550798358) (lf 954870335466537012) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389091373) (lf 9298185929530488422446) (lf 8389091373) (lf 8389091373)) (node (lf 140752589668572) (lf 9445372553860781031436) (lf 140752589668572) (lf 140752589668572)) (node (lf 70927023841345) (lf 999887084515262496) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 95119098552483) (lf 131956696973323) (lf 95119098552483) (lf 95119098552483)) (node (lf 97926681115943859833552900) (lf 1026943873765376096) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136904835915977) (lf 1062926485121794060) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522857) (lf 8560181059691454447664) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 1080969474154692636) (lf 1433647) (lf 1433647)) (node (lf 134155184283858) (lf 792711603165724686) (lf 134155184283858) (lf 134155184283858)) (node (lf 1153054011731837160) (lf 8707854072781503954958) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14429708439) (lf 131954482855966) (lf 14429708439) (lf 14429708439)) (node (lf 93696104730989123072213014) (lf 8265105207707556298792) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332690001951) (lf 98418102501424) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114833147) (lf 122060555403356) (lf 17114833147) (lf 17114833147))) (node (node (lf 122608365592719) (lf 131954483085370) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592303) (lf 1080989266974900276) (lf 4362592303) (lf 4362592303)) (node (lf 64328745918533) (lf 693631312992616460) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304358969585) (lf 8707863089876363362336) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 3154452519) (lf 7822122132363240767512) (lf 3154452519) (lf 3154452519)) (node (lf 647235) (lf 9150548947436481200212) (lf 647235) (lf 647235)) (node (lf 7449976939) (lf 87970459942926) (lf 7449976939) (lf 7449976939)) (node (lf 3277117) (lf 108857020432452) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13423149190) (lf 3277185) (lf 13423149190) (lf 13423149190)) (node (lf 131403519221903) (lf 9150548916650155622428) (lf 131403519221903) (lf 131403519221903)) (node (lf 6510272537) (lf 16577331248) (lf 6510272537) (lf 6510272537)) (node (lf 2056419) (lf 129752707727386) (lf 2056419) (lf 2056419))) (node (node (lf 102814874558611) (lf 1116999921246863400) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515577) (lf 9297996777246626889772) (lf 1515577) (lf 1515577)) (node (lf 140202699579551) (lf 130853897093188) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224768237) (lf 8117306067439661121562) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 6509830169) (lf 123158725681248) (lf 6509830169) (lf 6509830169)) (node (lf 12819226783) (lf 8486511182484352008250) (lf 12819226783) (lf 12819226783)) (node (lf 1099008066820260004) (lf 738667309266403340) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 9482770506747171700960) (lf 90165322743844) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 10920940896786848227366) (lf 900806797361922076) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1053962173398220994) (lf 1080990368768245846) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 110016824868412175078228012) (lf 6493974567954688507918) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3293511) (lf 1044957166320730180) (lf 3293511) (lf 3293511)))) (node (node (node (lf 81605370723245044522893318) (lf 1116999920173121560) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4362477613) (lf 1144046257217454108) (lf 4362477613) (lf 4362477613)) (node (lf 14967070931) (lf 806241101060374560) (lf 14967070931) (lf 14967070931)) (node (lf 16980582645) (lf 122056797306916) (lf 16980582645) (lf 16980582645))) (node (node (lf 6241394717) (lf 1135014320024813612) (lf 6241394717) (lf 6241394717)) (node (lf 12416524441) (lf 1080987067414741036) (lf 12416524441) (lf 12416524441)) (node (lf 53332689952801) (lf 1112511168515915868) (lf 53332689952801) (lf 53332689952801)) (node (lf 115457138711704186634616894) (lf 6493992592248802672672) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1008911880453079192) (lf 1008923977362178134) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197630113) (lf 9298185939426093072448) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870068535266164902) (lf 8781442889593360089100) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211535) (lf 8781641061171104284708) (lf 3211535) (lf 3211535))) (node (node (lf 8560118009301034123428) (lf 9297915703657241051164) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1695823) (lf 1144046262183510118) (lf 1695823) (lf 1695823)) (node (lf 9298226494919463764140) (lf 8707601871202370748430) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3277149) (lf 1062970465587003472) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 155655) (lf 3178861) (lf 155655) (lf 155655)) (node (lf 7315234829) (lf 7822230220953321111580) (lf 7315234829) (lf 7315234829)) (node (lf 5839167571) (lf 1112510063635562508) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762097385646) (lf 8117459183229922230286) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 945853788618670227) (lf 1135014318951071772) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1482931) (lf 7822257249148155150376) (lf 1482931) (lf 1482931)) (node (lf 123709890928797) (lf 1112497970618089508) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658034793) (lf 15972810820) (lf 8658034793) (lf 8658034793))) (node (node (lf 88521357615247) (lf 1035935128759353396) (lf 88521357615247) (lf 88521357615247)) (node (lf 8389140533) (lf 7084387492795500675124) (lf 8389140533) (lf 8389140533)) (node (lf 140752589668512) (lf 96766418878476) (lf 140752589668512) (lf 140752589668512)) (node (lf 70926889590881) (lf 1153009474127560736) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 125905692565667) (lf 1135032463510175844) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027664488512300269574) (lf 1035953272043389028) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132506789388489) (lf 8560280119092047478796) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506479) (lf 1044931877553176624) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1237127) (lf 3473785) (lf 1237127) (lf 1237127)) (node (lf 11142328850567662002214) (lf 131954818383900) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6376054855) (lf 135799216046094) (lf 6376054855) (lf 6376054855)) (node (lf 1153054011597586608) (lf 8707863079980758712334) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1261038684137005078) (lf 878296496611885096) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1515671) (lf 1080989266169593896) (lf 1515671) (lf 1515671)) (node (lf 69825364418591) (lf 1112511165563125808) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816747) (lf 140752253354076) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140627843104910) (lf 109964250579008) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341791) (lf 8265006138411358617658) (lf 4228341791) (lf 4228341791)) (node (lf 107598382910851810972958756) (lf 8559982881516640485388) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 141304358904001) (lf 8781695102167609573408) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 15503532199) (lf 1144024266716463128) (lf 15503532199) (lf 15503532199)) (node (lf 876635) (lf 9298167936022699835476) (lf 876635) (lf 876635)) (node (lf 16040943843) (lf 108861181181966) (lf 16040943843) (lf 16040943843)) (node (lf 3522881) (lf 1071965570347876420) (lf 3522881) (lf 3522881)))) (node (node (node (lf 122891) (lf 878288798956634136) (lf 122891) (lf 122891)) (node (lf 16040583343) (lf 1080987066340999196) (lf 16040583343) (lf 16040583343)) (node (lf 8120868889) (lf 2023504) (lf 8120868889) (lf 8120868889)) (node (lf 1728691) (lf 10737975328) (lf 1728691) (lf 1728691))) (node (node (lf 981871590655615122) (lf 878300894926897196) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362543145) (lf 9371810775139363586092) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918371161129118) (lf 135802974240838) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224719069) (lf 7305703371390492999706) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 123705863954589) (lf 136352865214584) (lf 123705863954589) (lf 123705863954589)) (node (lf 8657575999) (lf 9371954898024021098554) (lf 8657575999) (lf 8657575999)) (node (lf 108203214782563847118798886) (lf 8191093036038052151308) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 9482770504547611443392) (lf 1071946878650187812) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 11879653543) (lf 8412426952121298173980) (lf 11879653543) (lf 11879653543)) (node (lf 7315529805) (lf 9298194964217533874272) (lf 7315529805) (lf 7315529805)) (node (lf 139104396091621) (lf 8191075022739054264334) (lf 139104396091621) (lf 139104396091621)) (node (lf 3260747) (lf 1071984262045827140) (lf 3260747) (lf 3260747)))) (node (node (node (lf 113261375897743) (lf 878294296783290396) (lf 113261375897743) (lf 113261375897743)) (node (lf 106114751783085) (lf 8264916051025648255006) (lf 106114751783085) (lf 106114751783085)) (node (lf 16846119067) (lf 1112497970349654048) (lf 16846119067) (lf 16846119067)) (node (lf 16980549861) (lf 140748495257636) (lf 16980549861) (lf 16980549861))) (node (node (lf 121506572230797) (lf 109964250431534) (lf 121506572230797) (lf 121506572230797)) (node (lf 11585104751532957909018) (lf 9298185928430976794668) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321697) (lf 78074720927756) (lf 6510321697) (lf 6510321697)) (node (lf 141304358887615) (lf 8560027928508030550048) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1351843) (lf 1117010368419266646) (lf 1351843) (lf 1351843)) (node (lf 1153027620231053472) (lf 1144046259633373248) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 57731273498665) (lf 999876089398984716) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195163) (lf 9445777891021384646692) (lf 3195163) (lf 3195163))) (node (node (lf 15772000419) (lf 7084324429206577840156) (lf 15772000419) (lf 15772000419)) (node (lf 5436465167) (lf 639588116323221516) (lf 5436465167) (lf 5436465167)) (node (lf 69826438291503) (lf 7305703364793423233038) (lf 69826438291503) (lf 69826438291503)) (node (lf 3211615) (lf 1062971565098647632) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (node (lf 11611185293) (lf 8264979100320919928860) (lf 11611185293) (lf 11611185293)) (node (lf 14698569875) (lf 1071955127001006092) (lf 14698569875) (lf 14698569875)) (node (lf 132507192107185) (lf 990869989521752078) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5838725143) (lf 878300893987373086) (lf 5838725143) (lf 5838725143)) (node (lf 1482805) (lf 8486367057400671240232) (lf 1482805) (lf 1482805)) (node (lf 8265136760400524181660) (lf 1071955128611618852) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 9445854497302812360888) (lf 122059079008326) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122606352326807) (lf 1144021519816441908) (lf 122606352326807) (lf 122606352326807)) (node (lf 3557138461) (lf 8265006135112823734324) (lf 3557138461) (lf 3557138461)) (node (lf 15772459235) (lf 120955675049996) (lf 15772459235) (lf 15772459235)) (node (lf 14167680482238421467232) (lf 999887084515360800) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 125906229469349) (lf 1135033563021803622) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486430125394151096454) (lf 1144040762612105318) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474212521) (lf 8560289126291302236172) (lf 128108474212521) (lf 128108474212521)) (node (lf 3473717) (lf 8560280138883256778800) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 11879702695) (lf 7896161312436369653788) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568553951382) (lf 135799216144398) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056437) (lf 8781713106670514438158) (lf 2056437) (lf 2056437))) (node (node (lf 1269787) (lf 878307491728326696) (lf 1269787) (lf 1269787)) (node (lf 1466519) (lf 900815594528817196) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424395685918) (lf 108863664209988) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9372081034554964132026) (lf 130857453863016) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2214846493) (lf 1026927930309902400) (lf 2214846493) (lf 2214846493)) (node (lf 8523341855) (lf 8265096210403906191418) (lf 8523341855) (lf 8523341855)) (node (lf 130307497681061) (lf 720652911562194956) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224751809) (lf 7305703376888051138596) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 15503581351) (lf 9150539907251877609496) (lf 15503581351) (lf 15503581351)) (node (lf 1794253) (lf 9298194957620464107604) (lf 1794253) (lf 1794253)) (node (lf 2056427) (lf 127552879132686) (lf 2056427) (lf 2056427)) (node (lf 3227973) (lf 129749620490308) (lf 3227973) (lf 3227973)))) (node (node (node (lf 81000834017453136196747268) (lf 878304192119652376) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8781505959783715618958) (lf 8486529180390187106332) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1794139) (lf 15839158380) (lf 1794139) (lf 1794139)) (node (lf 8121131109) (lf 122056528871456) (lf 8121131109) (lf 8121131109))) (node (node (lf 1286173) (lf 954870334929666092) (lf 1286173) (lf 1286173)) (node (lf 8120639513) (lf 1117002670294368300) (lf 8120639513) (lf 8120639513)) (node (lf 6510338141) (lf 127555362160720) (lf 6510338141) (lf 6510338141)) (node (lf 1153060609606975724) (lf 84667764604954) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 106113677893785) (lf 1008922877850550356) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862469153) (lf 9298276008120105762874) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407277777063) (lf 9445471633052583362572) (lf 131407277777063) (lf 131407277777063)) (node (lf 3383707) (lf 990882084149657636) (lf 3383707) (lf 3383707))) (node (node (lf 11879653541) (lf 6420223628153316507676) (lf 11879653541) (lf 11879653541)) (node (lf 5167947789) (lf 9298276029010826690656) (lf 5167947789) (lf 5167947789)) (node (lf 132507057627309) (lf 9445453619753585475598) (lf 132507057627309) (lf 132507057627309)) (node (lf 3211601) (lf 1062958370958999622) (lf 3211601) (lf 3211601)))) (node (node (node (lf 5435940877) (lf 878304192388087836) (lf 5435940877) (lf 5435940877)) (node (lf 132504104607919) (lf 8264979101420431556638) (lf 132504104607919) (lf 132504104607919)) (node (lf 68725987057749) (lf 1112516662047604768) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443547829) (lf 120958090969136) (lf 16443547829) (lf 16443547829))) (node (node (lf 120956816408716) (lf 1035935128356700206) (lf 120956816408716) (lf 120956816408716)) (node (lf 4362559541) (lf 9372062976718496792620) (lf 4362559541) (lf 4362559541)) (node (lf 8657838161) (lf 639588117464072204) (lf 8657838161) (lf 8657838161)) (node (lf 9445881521099734106334) (lf 792721500716531744) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1351717) (lf 1035951072684589152) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 1117009269243183188) (lf 565315) (lf 565315)) (node (lf 1621361843598295080) (lf 1152998479011282956) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3473695) (lf 990888681219326000) (lf 3473695) (lf 3473695))) (node (node (lf 128655344107682) (lf 1080958479038251036) (lf 128655344107682) (lf 128655344107682)) (node (lf 7449862223) (lf 16577036300) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538181550126) (lf 8560081961807954444302) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3514795) (lf 1071984262045827152) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (node (lf 130304007577765) (lf 9297996768450533867548) (lf 130304007577765) (lf 130304007577765)) (node (lf 6241820741) (lf 16577052686) (lf 6241820741) (lf 6241820741)) (node (lf 141303419347177) (lf 1071934784022380558) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14429659287) (lf 963877533244899358) (lf 14429659287) (lf 14429659287)) (node (lf 1098979476296319140) (lf 7896161319033439420456) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9298167940976408625308) (lf 98418102403120) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2056315) (lf 15570108496) (lf 2056315) (lf 2056315))) (node (node (lf 87421577519247) (lf 963877535123947578) (lf 87421577519247) (lf 87421577519247)) (node (lf 11658900736126495326236) (lf 1144024268595511348) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 59930162520133) (lf 130851279847436) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304359002361) (lf 1153009474127659040) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1026919682362613922) (lf 139654084452478) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 15570903238) (lf 1144050658216755320) (lf 15570903238) (lf 15570903238)) (node (lf 136904835670185) (lf 8781695091172493295628) (lf 136904835670185) (lf 136904835670185)) (node (lf 3424567) (lf 8781650074967428808752) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13490135175) (lf 3408255) (lf 13490135175) (lf 13490135175)) (node (lf 97318524477583) (lf 9150539909450900865052) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510272597) (lf 1071955127135223822) (lf 6510272597) (lf 6510272597)) (node (lf 2056439) (lf 96767358402586) (lf 2056439) (lf 2056439))) (node (node (lf 85232590957988797898440714) (lf 1008913530189774888) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1368215) (lf 9297969755648862617644) (lf 1368215) (lf 1368215)) (node (lf 123710025162911) (lf 135804584968260) (lf 123710025162911) (lf 123710025162911)) (node (lf 8658067565) (lf 720660608143589402) (lf 8658067565) (lf 8658067565))) (node (node (lf 2214830105) (lf 1135014321366990912) (lf 2214830105) (lf 2214830105)) (node (lf 17114341567) (lf 9371900854828492554298) (lf 17114341567) (lf 17114341567)) (node (lf 134706081079461) (lf 8707583855704349605900) (lf 134706081079461) (lf 134706081079461)) (node (lf 141303956250849) (lf 8560081973902582349860) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 57727649128485) (lf 1080989265095852056) (lf 57727649128485) (lf 57727649128485)) (node (lf 1925327) (lf 1080987070233313366) (lf 1925327) (lf 1925327)) (node (lf 13429788191944845590604) (lf 6493947546356924235790) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3162439) (lf 1044956066809086020) (lf 3162439) (lf 3162439)))) (node (node (node (lf 112161730035853) (lf 963877532842246168) (lf 112161730035853) (lf 112161730035853)) (node (lf 35737416622121) (lf 1080990364875931676) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967087323) (lf 17181892736) (lf 14967087323) (lf 14967087323)) (node (lf 8389566549) (lf 96768029491236) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129237069837) (lf 1035935128222482476) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622837) (lf 9298113870836938735660) (lf 16711622837) (lf 16711622837)) (node (lf 6510338129) (lf 130853897093200) (lf 6510338129) (lf 6510338129)) (node (lf 1153060609204256988) (lf 990876586591518746) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 864779649745649816) (lf 131955624009812) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197744801) (lf 1080987068756918336) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407143297191) (lf 8117360102938608271372) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260685) (lf 1071946878650286116) (lf 3260685) (lf 3260685))) (node (node (lf 12416589993) (lf 8412471988117571960860) (lf 12416589993) (lf 12416589993)) (node (lf 15906611405) (lf 1117024664285020260) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368016167116) (lf 738668409583337486) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3227993) (lf 8781650087062056714310) (lf 3227993) (lf 3227993)))) (node (node (node (lf 3288604685) (lf 963877533110681628) (lf 3288604685) (lf 3288604685)) (node (lf 132504104607913) (lf 8486511167091189219358) (lf 132504104607913) (lf 132504104607913)) (node (lf 105181121531399715726983244) (lf 1112519960582537248) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1040503) (lf 130853695766576) (lf 1040503) (lf 1040503))) (node (node (lf 52229017165851) (lf 1144021519413788718) (lf 52229017165851) (lf 52229017165851)) (node (lf 3959857197) (lf 1144024268192858158) (lf 3959857197) (lf 3959857197)) (node (lf 141302345490653) (lf 8190993956846249820172) (lf 141302345490653) (lf 141302345490653)) (node (lf 9408965512754617893054) (lf 8707655924293503942688) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 55528894341157) (lf 1117015865977405536) (lf 55528894341157) (lf 55528894341157)) (node (lf 1859779) (lf 1035945575461994582) (lf 1859779) (lf 1859779)) (node (lf 128108608659625) (lf 9445624755439914237964) (lf 128108608659625) (lf 128108608659625)) (node (lf 3408169) (lf 1071953475719954480) (lf 3408169) (lf 3408169))) (node (node (lf 26941055082509) (lf 7822203199355556839452) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 806241099718197260) (lf 16040714439) (lf 16040714439)) (node (lf 132507192058031) (lf 78070694838286) (lf 132507192058031) (lf 132507192058031)) (node (lf 3539301) (lf 1153052355081388112) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 90117) (lf 3539303) (lf 9445804943405474496604) (lf 90117)) (node (lf 3020201997) (lf 9297942725255005323292) (lf 3020201997) (lf 3020201997)) (node (lf 1071978770998018190) (lf 1112497969007476748) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9372026984762366017710) (lf 1071934784022282254) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1204243) (lf 1116999920441557020) (lf 1204243) (lf 1204243)) (node (lf 1080969475564863656) (lf 1144046257351671838) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 139103322218715) (lf 98417297096740) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023655) (lf 14898937924) (lf 2023655) (lf 2023655))) (node (node (lf 86441664369572614550798350) (lf 963877534721294388) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8389091357) (lf 1117024660661141550) (lf 8389091357) (lf 8389091357)) (node (lf 123709958095008) (lf 84671790792716) (lf 123709958095008) (lf 123709958095008)) (node (lf 70927023808609) (lf 1044923081460056096) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 99517145063587) (lf 131956696973379) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630279) (lf 131956429357152) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 1071933684510752780) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359023) (lf 8707755012281399296048) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 61026184060967) (lf 954873082634993692) (lf 61026184060967) (lf 61026184060967)) (node (lf 16376365269) (lf 806241099852414990) (lf 16376365269) (lf 16376365269)) (node (lf 1085498367919587504) (lf 8781641049076476379150) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14429642887) (lf 1116999920575774750) (lf 14429642887) (lf 14429642887)) (node (lf 1515699) (lf 9150548923247225389096) (lf 1515699) (lf 1515699)) (node (lf 69825498701903) (lf 135801497845808) (lf 69825498701903) (lf 69825498701903)) (node (lf 16980599019) (lf 127558113624156) (lf 16980599019) (lf 16980599019))) (node (node (lf 7010483411371519295630) (lf 1116999922454822970) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592287) (lf 9298185932829023305780) (lf 4362592287) (lf 4362592287)) (node (lf 59930162274341) (lf 693631313797922828) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304358969569) (lf 8781650066171335786528) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 6912548903) (lf 963880281621315608) (lf 6912548903) (lf 6912548903)) (node (lf 745551) (lf 8412724220483030745172) (lf 745551) (lf 745551)) (node (lf 16040960235) (lf 90169483231246) (lf 16040960235) (lf 16040960235)) (node (lf 3326269) (lf 990900775847247940) (lf 3326269) (lf 3326269)))) (node (node (node (lf 109962438312070) (lf 3309953) (lf 109962438312070) (lf 109962438312070)) (node (lf 11745419407) (lf 9298122869240100470812) (lf 11745419407) (lf 11745419407)) (node (lf 8120885273) (lf 1466436) (lf 8120885273) (lf 8120885273)) (node (lf 2056403) (lf 130852219371546) (lf 2056403) (lf 2056403))) (node (node (lf 102815008776339) (lf 1135014319756378152) (lf 102815008776339) (lf 102815008776339)) (node (lf 3825639465) (lf 8412580083304722071596) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918371161194702) (lf 135805658841156) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224768221) (lf 8191093043734633545754) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6510092321) (lf 125357748936804) (lf 6510092321) (lf 6510092321)) (node (lf 17114325167) (lf 1080987068354265146) (lf 17114325167) (lf 17114325167)) (node (lf 1099008067021611172) (lf 7305649320498383061004) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 9482770506747171700928) (lf 990882084149559332) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 10920940896786848227364) (lf 7822131141761518780444) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1679437) (lf 1144046261109768278) (lf 1679437) (lf 1679437)) (node (lf 13429788191944442740780) (lf 720654010268516366) (lf 13429788191944442740780) (lf 13429788191944442740780)) (node (lf 3162443) (lf 1062971565098647620) (lf 3162443) (lf 3162443)))) (node (node (node (lf 95668115988614) (lf 1135014318682636312) (lf 95668115988614) (lf 95668115988614)) (node (lf 4362477609) (lf 9298275991627431346204) (lf 4362477609) (lf 4362477609)) (node (lf 16846151899) (lf 1112485875721568288) (lf 16846151899) (lf 16846151899)) (node (lf 16712114405) (lf 127554355527716) (lf 16712114405) (lf 16712114405))) (node (node (lf 6241361933) (lf 1144021519279570988) (lf 6241361933) (lf 6241361933)) (node (lf 16711622825) (lf 9298167914032467279916) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329633) (lf 1071977669606621276) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304358985967) (lf 738678304382681120) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1008911880453062808) (lf 1026938375871692886) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 869299194036617376) (lf 9298194946625347829824) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9076870067985174806694) (lf 891789696731480076) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490065) (lf 8707863092075386617892) (lf 3490065) (lf 3490065))) (node (node (lf 11745468579) (lf 6420241642551826022428) (lf 11745468579) (lf 11745468579)) (node (lf 5436465223) (lf 1135043461646352504) (lf 5436465223) (lf 5436465223)) (node (lf 9298240007367613317292) (lf 8781388847497343172622) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3293533) (lf 1071977664975962192) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 286727) (lf 3195245) (lf 286727) (lf 286727)) (node (lf 11879686309) (lf 9297969746852769595420) (lf 11879686309) (lf 11879686309)) (node (lf 14430150867) (lf 999897532962947084) (lf 14430150867) (lf 14430150867)) (node (lf 9372022478413690945710) (lf 8191246159524894654478) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1237015) (lf 1144021518205829148) (lf 1237015) (lf 1237015)) (node (lf 1532083) (lf 8264979106917989695528) (lf 1532083) (lf 1532083)) (node (lf 139103322218653) (lf 98417297195044) (lf 139103322218653) (lf 139103322218653)) (node (lf 113643749955258445950943288) (lf 17180917828) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 105014166282395) (lf 131954483036212) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362444829) (lf 8264979113515059462196) (lf 4362444829) (lf 4362444829)) (node (lf 140752589652128) (lf 9395798028) (lf 140752589652128) (lf 140752589652128)) (node (lf 70926889590849) (lf 891800692518862880) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 125906229436579) (lf 1144039662764933220) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027736546106338197510) (lf 131956697792612) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132506789388457) (lf 8707854071681992327180) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309873) (lf 1062946276331094064) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3539321) (lf 1368199) (lf 1368199)) (node (lf 11142328850567662002190) (lf 1117002669220626460) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 122609976631495) (lf 891811142040076302) (lf 122609976631495) (lf 122609976631495)) (node (lf 958563) (lf 8781650056275731136526) (lf 958563) (lf 958563))) (node (node (lf 10805780631) (lf 878297596123529256) (lf 10805780631) (lf 10805780631)) (node (lf 2023609) (lf 1080990365681238056) (lf 2023609) (lf 2023609)) (node (lf 105785658228184424664186958) (lf 1112516663121346608) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114816731) (lf 129757271130206) (lf 17114816731) (lf 17114816731))) (node (node (lf 8191210140627843072142) (lf 954870336271843392) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341883) (lf 1080969476167958586) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304034852) (lf 6051252709085342334988) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 141304358772929) (lf 8781713116566119088160) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 11745419427) (lf 7896161310237346398232) (lf 11745419427) (lf 11745419427)) (node (lf 99740291233317385855844362) (lf 9371954912317672259668) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 16846282987) (lf 9530114062) (lf 16846282987) (lf 16846282987)) (node (lf 3547567) (lf 120952453726276) (lf 3547567) (lf 3547567)))) (node (node (node (lf 221195) (lf 878294296514854936) (lf 221195) (lf 221195)) (node (lf 16040452239) (lf 9150593952646429409308) (lf 16040452239) (lf 16040452239)) (node (lf 8120967193) (lf 14765416540) (lf 8120967193) (lf 8120967193)) (node (lf 9224480056518695862450) (lf 108862389141536) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 981886983952629915) (lf 878304193461829676) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120705081) (lf 1026930677746794540) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918370892693662) (lf 120958292295760) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224653533) (lf 792718202181648410) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 106113677910169) (lf 138551888470140) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362477601) (lf 1117024661466447930) (lf 4362477601) (lf 4362477601)) (node (lf 108203214755541699262988326) (lf 8560027917512914272268) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 9482761497348356702400) (lf 891802891542118436) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 128104984289447) (lf 1080950782456741916) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436448781) (lf 1117024664016584800) (lf 5436448781) (lf 5436448781)) (node (lf 132507057823949) (lf 8560009904213916385294) (lf 132507057823949) (lf 132507057823949)) (node (lf 3293515) (lf 1153049056546455620) (lf 3293515) (lf 3293515)))) (node (node (node (lf 927837191354310790) (lf 878296495806578716) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 132503030849709) (lf 9371720695450234617886) (lf 132503030849709) (lf 132503030849709)) (node (lf 1810525) (lf 98417028759584) (lf 1810525) (lf 1810525)) (node (lf 16980549845) (lf 11811717168) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506840682637) (lf 954870335063883822) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325083) (lf 1135039059036438572) (lf 12819325083) (lf 12819325083)) (node (lf 70925010313297) (lf 5903597691702104670220) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358756543) (lf 8707601881097975398432) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 15235063971) (lf 1135024766928781398) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933327044768) (lf 963886881912307796) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66527500754985) (lf 1044912086343778316) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326235) (lf 8781713118765142343716) (lf 3326235) (lf 3326235))) (node (node (lf 102266259734690) (lf 7822194192156302082076) (lf 102266259734690) (lf 102266259734690)) (node (lf 6375989319) (lf 806222408020246540) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538450182222) (lf 792711605111881742) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3277151) (lf 1071978764487606352) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 15906218149) (lf 8412553052910864777244) (lf 15906218149) (lf 15906218149)) (node (lf 8043744303020015894674) (lf 1153019920293822476) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419363561) (lf 999877188910710798) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10268893331) (lf 878307491057238046) (lf 10268893331) (lf 10268893331)) (node (lf 11363716797751741530148) (lf 9150449844055423057960) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9298167940976811344028) (lf 1112519960850972708) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1153058410315284664) (lf 130855172161606) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 105014166282383) (lf 878307492936286266) (lf 105014166282383) (lf 105014166282383)) (node (lf 8389042221) (lf 8412580087702768582708) (lf 8389042221) (lf 8389042221)) (node (lf 15504007331) (lf 122055186694156) (lf 15504007331) (lf 15504007331)) (node (lf 14167680482238421270592) (lf 1044923081460154400) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 125906229502117) (lf 1144040762276560998) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 136355549610104) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803273) (lf 8781650055176219508748) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522869) (lf 8707854091473201627184) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 12819243183) (lf 8265096193911231774748) (lf 12819243183) (lf 12819243183)) (node (lf 1108003719927611542) (lf 990890333842407438) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007267) (lf 9445804900524521013262) (lf 2007267) (lf 2007267))) (node (node (lf 32437673631771) (lf 109964250382376) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564839) (lf 6862999537914772619308) (lf 1564839) (lf 1564839)) (node (lf 123710025195735) (lf 135802974158916) (lf 123710025195735) (lf 123710025195735)) (node (lf 2072701) (lf 130857722298476) (lf 2072701) (lf 2072701))) (node (node (lf 35736342749209) (lf 1035935129564659776) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575611) (lf 1080980471284400186) (lf 12953575611) (lf 12953575611)) (node (lf 134706081112293) (lf 8117288045344570212364) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304224686305) (lf 792723699739787300) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 15503515783) (lf 8265105198911463276568) (lf 15503515783) (lf 15503515783)) (node (lf 1925325) (lf 1135039061720793172) (lf 1925325) (lf 1925325)) (node (lf 1941613) (lf 129751902421006) (lf 1941613) (lf 1941613)) (node (lf 3260741) (lf 130849266335812) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11544002701) (lf 878307490654584856) (lf 11544002701) (lf 11544002701)) (node (lf 1450033) (lf 9150611967044938924060) (lf 1450033) (lf 1450033)) (node (lf 6376104027) (lf 16577822828) (lf 6376104027) (lf 6376104027)) (node (lf 8121131093) (lf 127554087092256) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214830107) (lf 963877534184423468) (lf 2214830107) (lf 2214830107)) (node (lf 12953526453) (lf 1144024268058640428) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051153) (lf 135805256138832) (lf 53332690051153) (lf 53332690051153)) (node (lf 1153060609606975708) (lf 990876586591420442) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 123705863938201) (lf 1026937276360065108) (lf 123705863938201) (lf 123705863938201)) (node (lf 96718788228421268019740704) (lf 1144024269400817728) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 128108608413863) (lf 792710504794947596) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178765) (lf 999889283538616356) (lf 3178765) (lf 3178765))) (node (node (lf 128104984289445) (lf 900812294920142876) (lf 128104984289445) (lf 128104984289445)) (node (lf 7315628109) (lf 9372063005305799114848) (lf 7315628109) (lf 7315628109)) (node (lf 139104127590605) (lf 6493992582353198022670) (lf 139104127590605) (lf 139104127590605)) (node (lf 3244369) (lf 1071965570347958342) (lf 3244369) (lf 3244369)))) (node (node (node (lf 3288604687) (lf 878307490923020316) (lf 3288604687) (lf 3288604687)) (node (lf 106114751766697) (lf 131954818400286) (lf 106114751766697) (lf 106114751766697)) (node (lf 53332555767837) (lf 1062947929088426016) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443416757) (lf 122057602613296) (lf 16443416757) (lf 16443416757))) (node (node (lf 120957017759884) (lf 131954482987054) (lf 120957017759884) (lf 120957017759884)) (node (lf 4362559533) (lf 9372080991117006307372) (lf 4362559533) (lf 4362559533)) (node (lf 6510223393) (lf 7305550241306580729868) (lf 6510223393) (lf 6510223393)) (node (lf 9445881521099734106302) (lf 8117360113933724549152) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 29140078370853) (lf 131956428505099) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 1135023667752697940) (lf 581699) (lf 581699)) (node (lf 132506789404901) (lf 891789697402585100) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490079) (lf 999895880608284720) (lf 3490079) (lf 3490079))) (node (node (lf 128655344124066) (lf 9150359765465805717532) (lf 128655344124066) (lf 128655344124066)) (node (lf 6375989263) (lf 806232303625043980) (lf 6375989263) (lf 6375989263)) (node (lf 132507192090855) (lf 8707655914397899292686) (lf 132507192090855) (lf 132507192090855)) (node (lf 3375461) (lf 1153049056546455632) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 106663500726406) (lf 3391859) (lf 106663500726406) (lf 106663500726406)) (node (lf 130304007577741) (lf 7822284264148849655836) (lf 130304007577741) (lf 130304007577741)) (node (lf 134155184283858) (lf 806232303759261710) (lf 134155184283858) (lf 134155184283858)) (node (lf 132507057856689) (lf 1152999578523009038) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671546515) (lf 1008913529518686238) (lf 10671546515) (lf 10671546515)) (node (lf 134152566751396) (lf 8265096200508301541416) (lf 134152566751396) (lf 134152566751396)) (node (lf 1826911) (lf 135801497747504) (lf 1826911) (lf 1826911)) (node (lf 8523849851) (lf 15838576720) (lf 8523849851) (lf 8523849851))) (node (node (lf 105014032031887) (lf 1008913531397734458) (lf 105014032031887) (lf 105014032031887)) (node (lf 11658900736126092673052) (lf 8412670159695316156468) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 59930430971973) (lf 140746884644876) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304359002353) (lf 8191345248612301635616) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1026919682631049378) (lf 1135043458626453624) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 647245) (lf 1144052857240010876) (lf 647245) (lf 647245)) (node (lf 9150666052579048063144) (lf 9445777877827245113356) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473719) (lf 8707908134668730171440) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13490266265) (lf 3441023) (lf 13490266265) (lf 13490266265)) (node (lf 131403519221927) (lf 9298113862040845713436) (lf 131403519221927) (lf 131403519221927)) (node (lf 8120885333) (lf 1112519959374577678) (lf 8120885333) (lf 8120885333)) (node (lf 2023651) (lf 10335322138) (lf 2023651) (lf 2023651))) (node (node (lf 87421711769747) (lf 1026927928699289640) (lf 87421711769747) (lf 87421711769747)) (node (lf 2023591) (lf 9371756731943835041836) (lf 2023591) (lf 2023591)) (node (lf 140202833862815) (lf 127555362160708) (lf 140202833862815) (lf 140202833862815)) (node (lf 8658067549) (lf 8117288053041151606810) (lf 8658067549) (lf 8658067549))) (node (node (lf 4362346525) (lf 1144021520621748288) (lf 4362346525) (lf 4362346525)) (node (lf 12819325103) (lf 8265105217603160948794) (lf 12819325103) (lf 12819325103)) (node (lf 1099008067021611234) (lf 8781370831999322030092) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141303956250817) (lf 8707655926492527198244) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 89464347826477860678582308) (lf 1135039057694261272) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1794243) (lf 9150593984532266614870) (lf 1794243) (lf 1794243)) (node (lf 13429788191944845590572) (lf 693632412504244238) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3211591) (lf 1062970465587003460) (lf 3211591) (lf 3211591)))) (node (node (node (lf 112161730035853) (lf 1008913529116033048) (lf 112161730035853) (lf 112161730035853)) (node (lf 3288719401) (lf 9150620974244193681436) (lf 3288719401) (lf 3288719401)) (node (lf 14832853203) (lf 806241100657721370) (lf 14832853203) (lf 14832853203)) (node (lf 8389566517) (lf 11006410788) (lf 8389566517) (lf 8389566517))) (node (node (lf 6241361947) (lf 131952938606636) (lf 6241361947) (lf 6241361947)) (node (lf 12953526441) (lf 8265105209906579554348) (lf 12953526441) (lf 12953526441)) (node (lf 8657838175) (lf 135805658841168) (lf 8657838175) (lf 8657838175)) (node (lf 2089087) (lf 999883785980477466) (lf 2089087) (lf 2089087))) (node (node (lf 1008894837821505688) (lf 1117009268907638868) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115288670369) (lf 9150593972437638709312) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870068535266394310) (lf 8191147079233580695564) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293453) (lf 1153011673150914596) (lf 3293453) (lf 3293453))) (node (node (lf 128105521225897) (lf 8486258964412544385052) (lf 128105521225897) (lf 128105521225897)) (node (lf 14832738445) (lf 1135039062794535012) (lf 14832738445) (lf 14832738445)) (node (lf 9298240007368016167084) (lf 8117306060842591354894) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3178845) (lf 8781713137456840015942) (lf 3178845) (lf 3178845)))) (node (node (node (lf 5436088333) (lf 1008913529384468508) (lf 5436088333) (lf 5436088333)) (node (lf 864788446912544936) (lf 1080987066475216926) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 105180088500219139439820828) (lf 792723697793630244) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 974951) (lf 140749300564016) (lf 974951) (lf 974951))) (node (node (lf 52229017165839) (lf 878304193998700596) (lf 52229017165839) (lf 52229017165839)) (node (lf 3959857181) (lf 1080980470479093806) (lf 3959857181) (lf 3959857181)) (node (lf 123710025212065) (lf 8559928838321111941132) (lf 123710025212065) (lf 123710025212065)) (node (lf 2105473) (lf 8781442900588476366880) (lf 2105473) (lf 2105473))) (node (node (lf 88255274378863047984037892) (lf 1135030264486920288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940565911115702338) (lf 131955758268502) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 136905372803303) (lf 990868890010124300) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424553) (lf 891809488611885104) (lf 3424553) (lf 3424553))) (node (node (lf 59926672416805) (lf 8264925057125391384604) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893165199) (lf 1112485874379390988) (lf 13893165199) (lf 13893165199)) (node (lf 140203907735759) (lf 990869989521653774) (lf 140203907735759) (lf 140203907735759)) (node (lf 3359079) (lf 8781650099156684619868) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 8781713150650979549278) (lf 155653)) (node (lf 7315234853) (lf 6862999529118679597084) (lf 7315234853) (lf 7315234853)) (node (lf 1513262256791076940) (lf 98415686582284) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 8855513644349823500462) (lf 1152999578522910734) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403111059) (lf 1134992876326060043) (lf 10403111059) (lf 10403111059)) (node (lf 434227) (lf 9298275992726942973982) (lf 434227) (lf 434227)) (node (lf 139103053766813) (lf 135800692441124) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023639) (lf 15570108484) (lf 2023639) (lf 2023639))) (node (node (lf 86441664369572614550765582) (lf 1008913530995081268) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362510381) (lf 1135039059170656302) (lf 4362510381) (lf 4362510381)) (node (lf 1153045214564941984) (lf 87970325725196) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023808577) (lf 1062937480237973536) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 125905424130211) (lf 131956697751652) (lf 125905424130211) (lf 125905424130211)) (node (lf 56630687948871) (lf 1117015866312949856) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608430249) (lf 1152998479011381260) (lf 128108608430249) (lf 128108608430249)) (node (lf 3440943) (lf 990888681219424304) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4764852231) (lf 3424633) (lf 4764852231) (lf 4764852231)) (node (lf 61027123601455) (lf 1008916278163537948) (lf 61027123601455) (lf 61027123601455)) (node (lf 1761367) (lf 1112485874513608718) (lf 1761367) (lf 1761367)) (node (lf 1153054011731837104) (lf 9445723835731228196878) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7895918115861830975622) (lf 1135014319085289502) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564857) (lf 9150593959243499175976) (lf 1564857) (lf 1564857)) (node (lf 69825498701855) (lf 990890336124108848) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980599003) (lf 129757136912476) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191075032088930599054) (lf 1135014320964337722) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523358271) (lf 1135039059573309492) (lf 8523358271) (lf 8523358271)) (node (lf 107598678076773038304280644) (lf 8117261023746805940236) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304358969537) (lf 9445732852826087604256) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 6912598055) (lf 1008916277895102488) (lf 6912598055) (lf 6912598055)) (node (lf 876623) (lf 1080987070099095636) (lf 876623) (lf 876623)) (node (lf 15906726115) (lf 96766553096206) (lf 15906726115) (lf 15906726115)) (node (lf 3350935) (lf 999907975236206660) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13423149208) (lf 107214463729675) (lf 13423149208) (lf 13423149208)) (node (lf 16040452263) (lf 9371909845535072895004) (lf 16040452263) (lf 16040452263)) (node (lf 8120967253) (lf 2023492) (lf 8120967253) (lf 8120967253)) (node (lf 2056371) (lf 90170691190816) (lf 2056371) (lf 2056371))) (node (node (lf 120409073901723) (lf 1144021519011135528) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825639449) (lf 9150449846254446313516) (lf 3825639449) (lf 3825639449)) (node (lf 8265145767599913156766) (lf 140749501890628) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139105067180253) (lf 8707601877799440515098) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88521357631641) (lf 126457260564582) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325151) (lf 9150593969139103825978) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 738667310071709708) (lf 1892455) (lf 1892455)) (node (lf 9482770506747171569856) (lf 999889283538518052) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 97318121824421) (lf 7895918118056491204636) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436448837) (lf 1080989269927690336) (lf 5436448837) (lf 5436448837)) (node (lf 132507057873125) (lf 720654011073822734) (lf 132507057873125) (lf 132507057873125)) (node (lf 3195211) (lf 1071978764487606340) (lf 3195211) (lf 3195211)))) (node (node (node (lf 113260302033030) (lf 1144021517937393688) (lf 113260302033030) (lf 113260302033030)) (node (lf 11215908654132681343016) (lf 9372062967922403770396) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967070875) (lf 98417028661280) (lf 14967070875) (lf 14967070875)) (node (lf 16712114389) (lf 129753378816036) (lf 16712114389) (lf 16712114389))) (node (node (lf 88521223397517) (lf 878300895061114926) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622809) (lf 9371954890327439704108) (lf 16711622809) (lf 16711622809)) (node (lf 6510321745) (lf 1112519965414375528) (lf 6510321745) (lf 6510321745)) (node (lf 141304358985951) (lf 738678305187987488) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1335331) (lf 1035945575126450262) (lf 1335331) (lf 1335331)) (node (lf 1153027620231119024) (lf 1117024661869101120) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1908841) (lf 76971183210508) (lf 1908841) (lf 1908841)) (node (lf 3375385) (lf 8781650068370359042084) (lf 3375385) (lf 3375385))) (node (node (lf 12550791341) (lf 6641602571436743295004) (lf 12550791341) (lf 12550791341)) (node (lf 6376005711) (lf 1144050660901109880) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 9445471634152094990350) (lf 1957999) (lf 1957999)) (node (lf 3342685) (lf 1153042459476590672) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 548871) (lf 3244397) (lf 548871) (lf 548871)) (node (lf 11879686285) (lf 7084387479601361141788) (lf 11879686285) (lf 11879686285)) (node (lf 14698602707) (lf 1112511163147206668) (lf 14698602707) (lf 14698602707)) (node (lf 132507192107241) (lf 8707754993589701623822) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080579607) (lf 878294296917508126) (lf 2080579607) (lf 2080579607)) (node (lf 1466531) (lf 9150422822457658785832) (lf 1466531) (lf 1466531)) (node (lf 139103053717661) (lf 135800692539428) (lf 139103053717661) (lf 139103053717661)) (node (lf 141303956283625) (lf 13288210502) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 122606352326811) (lf 1116999922052169780) (lf 122606352326811) (lf 122606352326811)) (node (lf 8389140525) (lf 1080966177230372916) (lf 8389140525) (lf 8389140525)) (node (lf 6913040483) (lf 108861046964236) (lf 6913040483) (lf 6913040483)) (node (lf 70926889394241) (lf 8781541979780278698016) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 99517413531813) (lf 131956831969382) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 1135032463845720164) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899593) (lf 8781641047976964751372) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375413) (lf 1071953475720052784) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 91277957943850287122137102) (lf 1135017067730141212) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609976533143) (lf 1112497969141694478) (lf 122609976533143) (lf 122609976533143)) (node (lf 111830139851395718072385586) (lf 9445732842930482954254) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416458905) (lf 878300894658461736) (lf 12416458905) (lf 12416458905)) (node (lf 1564851) (lf 1117024660258488360) (lf 1564851) (lf 1564851)) (node (lf 105784551419033653416149022) (lf 1112518862144634928) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114816699) (lf 130856782774366) (lf 17114816699) (lf 17114816699))) (node (node (lf 8191210140077751713934) (lf 963877535526600768) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 9298023806540972556346) (lf 4228243487) (lf 4228243487)) (node (lf 130307766132963) (lf 6493974566855176880140) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304224751857) (lf 9445804910420125663264) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 15503515811) (lf 8265096191712208519192) (lf 15503515811) (lf 15503515811)) (node (lf 1695949) (lf 1080989269122383956) (lf 1695949) (lf 1695949)) (node (lf 1958123) (lf 120955809267726) (lf 1958123) (lf 1958123)) (node (lf 3178821) (lf 122052099571780) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1155085) (lf 878296495538143256) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 9298167905236374257692) (lf 131403384938639) (lf 131403384938639)) (node (lf 1549291054145634328) (lf 16577691740) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2007157) (lf 10738073632) (lf 2007157) (lf 2007157))) (node (node (lf 981886983818403986) (lf 878307491996762156) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825541145) (lf 1035937877001551916) (lf 3825541145) (lf 3825541145)) (node (lf 9371950412022486253726) (lf 135804450734160) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139104664527069) (lf 8117360110635189665818) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 123705863954585) (lf 139651400097918) (lf 123705863954585) (lf 123705863954585)) (node (lf 8657575985) (lf 1135039059975962682) (lf 8657575985) (lf 8657575985)) (node (lf 131407277777123) (lf 8707601870102859120652) (lf 131407277777123) (lf 131407277777123)) (node (lf 3318163) (lf 8117459195324550135844) (lf 3318163) (lf 3318163))) (node (node (lf 15637749927) (lf 9150296715071022415900) (lf 15637749927) (lf 15637749927)) (node (lf 6241755205) (lf 1135039062526099552) (lf 6241755205) (lf 6241755205)) (node (lf 132507057823917) (lf 8707583856803861233678) (lf 132507057823917) (lf 132507057823917)) (node (lf 3342667) (lf 990900775847329862) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2214715405) (lf 878297595318222876) (lf 2214715405) (lf 2214715405)) (node (lf 106114751783081) (lf 8264952079822667284510) (lf 106114751783081) (lf 106114751783081)) (node (lf 68725987057755) (lf 135800424103968) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549813) (lf 108863462883376) (lf 16980549813) (lf 16980549813))) (node (node (lf 87971467575436) (lf 963877534318641198) (lf 87971467575436) (lf 87971467575436)) (node (lf 16845856923) (lf 1144046258291195948) (lf 16845856923) (lf 16845856923)) (node (lf 53332555735073) (lf 6051171644292049518604) (lf 53332555735073) (lf 53332555735073)) (node (lf 140204578824383) (lf 792721499911225376) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1368227) (lf 1144031966183538774) (lf 1368227) (lf 1368227)) (node (lf 1153027619828400288) (lf 1008922878186094676) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 66527500738601) (lf 1062926485121695756) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359007) (lf 891809487940780080) (lf 3359007) (lf 3359007))) (node (node (lf 128654538801314) (lf 8264916049926136627228) (lf 128654538801314) (lf 128654538801314)) (node (lf 7449731143) (lf 1112467182681440268) (lf 7449731143) (lf 7449731143)) (node (lf 13503516619794991923246) (lf 8117360104038119899150) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3318163) (lf 1153043558988234832) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (node (lf 15906218125) (lf 1080966175619760156) (lf 15906218125) (lf 15906218125)) (node (lf 1744981) (lf 1153057303689166860) (lf 1744981) (lf 1744981)) (node (lf 132507192074417) (lf 1044913185855504398) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10671562903) (lf 109964250300446) (lf 10671562903) (lf 10671562903)) (node (lf 101167217918116) (lf 131954818482216) (lf 101167217918116) (lf 101167217918116)) (node (lf 9298167940976811278492) (lf 1153019921904435236) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1121531563521933496) (lf 14764703824) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122606352326799) (lf 109964250529850) (lf 122606352326799) (lf 122606352326799)) (node (lf 8389042205) (lf 1080969475765305396) (lf 8389042205) (lf 8389042205)) (node (lf 8634112179769926238370) (lf 127552744914956) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 14167680482238152835136) (lf 1062937480238071840) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 810742502202319010) (lf 136355549569144) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8486466157489704943750) (lf 138554572865660) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803241) (lf 9445732841830971326476) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359031) (lf 8781641067768174051376) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (node (lf 11879702671) (lf 8412670146501176623132) (lf 11879702671) (lf 11879702671)) (node (lf 1108007568553853078) (lf 1112510063769780238) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007251) (lf 87971265249306) (lf 2007251) (lf 2007251))) (node (node (lf 85232590831888008332066826) (lf 954870334661230632) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564823) (lf 7084360466799689891884) (lf 1564823) (lf 1564823)) (node (lf 123710025195679) (lf 12013142084) (lf 123710025195679) (lf 123710025195679)) (node (lf 8389615725) (lf 140753461313646) (lf 8389615725) (lf 8389615725))) (node (node (lf 4362346527) (lf 131954483134528) (lf 4362346527) (lf 4362346527)) (node (lf 12953575599) (lf 9150539925943575281722) (lf 12953575599) (lf 12953575599)) (node (lf 130307766132901) (lf 8191075021639542636556) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304224686273) (lf 8117360116132747804708) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 8486285992611741450374) (lf 9150548914451132366872) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695939) (lf 9298276022413756923988) (lf 1695939) (lf 1695939)) (node (lf 68726792478821) (lf 130851414065166) (lf 68726792478821) (lf 68726792478821)) (node (lf 3293509) (lf 140746078945348) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13691486349) (lf 109964250251288) (lf 13691486349) (lf 13691486349)) (node (lf 26941189365801) (lf 9298185919634883772444) (lf 26941189365801) (lf 26941189365801)) (node (lf 6241869851) (lf 15972810803) (lf 6241869851) (lf 6241869851)) (node (lf 8121131061) (lf 129753110380576) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129505521691) (lf 1008913530458210348) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416622761) (lf 8412670155297269645356) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329693) (lf 129754385449040) (lf 70925010329693) (lf 70925010329693)) (node (lf 1153060609606910172) (lf 999883785980379162) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 123708011454621) (lf 1035944475614822484) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691323553) (lf 8412670166292385923136) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526599) (lf 7305703363693911605260) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195149) (lf 1044925280483409956) (lf 3195149) (lf 3195149))) (node (node (lf 12416524453) (lf 7822176177757792567324) (lf 12416524453) (lf 12416524453)) (node (lf 6241755149) (lf 9372081019704308629600) (lf 6241755149) (lf 6241755149)) (node (lf 139104127590573) (lf 738668408778031118) (lf 139104127590573) (lf 139104127590573)) (node (lf 3260753) (lf 1153030364848586822) (lf 3260753) (lf 3260753)))) (node (node (node (lf 5436088335) (lf 109964250284060) (lf 5436088335) (lf 5436088335)) (node (lf 132503030833321) (lf 1144024267119116318) (lf 132503030833321) (lf 132503030833321)) (node (lf 68725987057693) (lf 1112518861070893088) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298276040562678857908) (lf 127555160834096) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1302559) (lf 1116999921649516590) (lf 1302559) (lf 1302559)) (node (lf 4362559517) (lf 8264979110216524578862) (lf 4362559517) (lf 4362559517)) (node (lf 70925010214945) (lf 639588118269378572) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445881521099733975230) (lf 8191147090228696973344) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 55528357437477) (lf 131956428505155) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630403) (lf 1144030867007455316) (lf 1630403) (lf 1630403)) (node (lf 136904835916005) (lf 8117459182130410602508) (lf 136904835916005) (lf 136904835916005)) (node (lf 3309861) (lf 1044931877553078320) (lf 3309861) (lf 3309861))) (node (node (lf 1417261) (lf 9297933718055750565916) (lf 1417261) (lf 1417261)) (node (lf 7449731087) (lf 1112477078286237708) (lf 7449731087) (lf 7449731087)) (node (lf 140203907735787) (lf 8781442890692871716878) (lf 140203907735787) (lf 140203907735787)) (node (lf 3391845) (lf 1071986461069115472) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 2483134469) (lf 3539315) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 7896071240443822080028) (lf 130303739076749) (lf 130303739076749)) (node (lf 14765695186) (lf 1112477078420455438) (lf 14765695186) (lf 14765695186)) (node (lf 141303419347121) (lf 8191345238716696985614) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14429642899) (lf 1026927928028200990) (lf 14429642899) (lf 14429642899)) (node (lf 466983) (lf 9150539916047970631720) (lf 466983) (lf 466983)) (node (lf 69825498701915) (lf 891811144321777712) (lf 69825498701915) (lf 69825498701915)) (node (lf 8389615675) (lf 15972810832) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606218076303) (lf 1026927929907249210) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564735) (lf 8486511179185817124916) (lf 1564735) (lf 1564735)) (node (lf 59930430971941) (lf 5903651734897633214476) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304359002337) (lf 8781641058972081029152) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1026919682631073957) (lf 1144050657881211000) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 745549) (lf 8265105231896812109908) (lf 745549) (lf 745549)) (node (lf 9150666052578913616040) (lf 9445804899425009385484) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3522871) (lf 8781695110963702595632) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11275534470) (lf 3506559) (lf 11275534470) (lf 11275534470)) (node (lf 105015240155279) (lf 9371900838335818137628) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167513) (lf 12013748250) (lf 5839167513) (lf 5839167513)) (node (lf 2023635) (lf 10335420442) (lf 2023635) (lf 2023635))) (node (node (lf 102815008792731) (lf 1035935127954047016) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023575) (lf 7084387488397454164012) (lf 2023575) (lf 2023575)) (node (lf 140202699612375) (lf 135805256138820) (lf 140202699612375) (lf 140202699612375)) (node (lf 8389501021) (lf 8560009910810986151962) (lf 8389501021) (lf 8389501021))) (node (node (lf 6509830173) (lf 116561655914580) (lf 6509830173) (lf 6509830173)) (node (lf 12819325087) (lf 9150548933142830039098) (lf 12819325087) (lf 12819325087)) (node (lf 1062977070778040484) (lf 9445453618654073847820) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 141303956119745) (lf 8781442902787499622436) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 10920940892388331929636) (lf 1144046256949018648) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1925315) (lf 1080989269256601686) (lf 1925315) (lf 1925315)) (node (lf 13429720636300764741676) (lf 693632413309550606) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3227975) (lf 1071977664975962180) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1171471) (lf 1035935126880305176) (lf 1171471) (lf 1171471)) (node (lf 4362477615) (lf 1117024659453181980) (lf 4362477615) (lf 4362477615)) (node (lf 16846135515) (lf 806234503990509600) (lf 16846135515) (lf 16846135515)) (node (lf 7852564533) (lf 11006509092) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214830093) (lf 131954482970668) (lf 2214830093) (lf 2214830093)) (node (lf 12953526425) (lf 9371909854331165917228) (lf 12953526425) (lf 12953526425)) (node (lf 6510338081) (lf 140749501890640) (lf 6510338081) (lf 6510338081)) (node (lf 70927023726687) (lf 1153006175592775706) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8265006124671624773784) (lf 1135023667417153620) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197695665) (lf 9298167925027583557696) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266394278) (lf 8560081960708442816524) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326221) (lf 8191345250811324891172) (lf 3326221) (lf 3326221))) (node (node (lf 15637815465) (lf 1080956280014962716) (lf 15637815465) (lf 15637815465)) (node (lf 15906480269) (lf 9372081021903331885156) (lf 15906480269) (lf 15906480269)) (node (lf 8855504637150434525356) (lf 8191093037137563779086) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3195229) (lf 999920069864292432) (lf 3195229) (lf 3195229)))) (node (node (node (lf 5436219405) (lf 1026927927893983260) (lf 5436219405) (lf 5436219405)) (node (lf 1080961229026328744) (lf 9298185920734395400222) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 105181121531399715726917660) (lf 806241101328810020) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 974935) (lf 13288128580) (lf 974935) (lf 974935))) (node (node (lf 52228882915351) (lf 878307492533633076) (lf 52228882915351) (lf 52228882915351)) (node (lf 8389091381) (lf 1080987067548958766) (lf 8389091381) (lf 8389091381)) (node (lf 141302345490593) (lf 8707502790911056789516) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023841401) (lf 87966299488288) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88255274414894044026257412) (lf 1144037463741677664) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953868503918561476612) (lf 1117010368754810966) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 132506789404873) (lf 999876089399083020) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457321) (lf 8117459201921619902512) (lf 3457321) (lf 3457321))) (node (node (lf 3288702989) (lf 8412499009715336232988) (lf 3288702989) (lf 3288702989)) (node (lf 16040845519) (lf 98415686483980) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735727) (lf 999877188910612494) (lf 140203907735727) (lf 140203907735727)) (node (lf 3408231) (lf 9445732885811436437596) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 90119) (lf 3342697) (lf 90119) (lf 90119)) (node (lf 59926403915789) (lf 7084360458003596869660) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 135799081926668) (lf 1728595) (lf 1728595)) (node (lf 9372026984762365821102) (lf 891790796914212878) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14161240211) (lf 1134992876326379548) (lf 14161240211) (lf 14161240211)) (node (lf 483379) (lf 9297969753449839362088) (lf 483379) (lf 483379)) (node (lf 139103322218709) (lf 891811143516471332) (lf 139103322218709) (lf 139103322218709)) (node (lf 2039929) (lf 15838576708) (lf 2039929) (lf 2039929))) (node (node (lf 88521357615255) (lf 1026927929504596020) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362510365) (lf 1144046258425413678) (lf 4362510365) (lf 4362510365)) (node (lf 1153045214564941984) (lf 90169349013516) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023611969) (lf 1071944679626932256) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 99517413499043) (lf 1117018065000661092) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736550504854511682) (lf 1144037464077221984) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136905372803301) (lf 8191345237617185357836) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457327) (lf 999895880608383024) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1171591) (lf 3449251) (lf 1171591) (lf 1171591)) (node (lf 11142112670088899641358) (lf 1026930676673052700) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5839151175) (lf 98415820701710) (lf 5839151175) (lf 5839151175)) (node (lf 1153054011731804336) (lf 8560289127390813863950) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1253401) (lf 1144021518340046878) (lf 1253401) (lf 1253401)) (node (lf 1515687) (lf 9298167911833444024360) (lf 1515687) (lf 1515687)) (node (lf 52232909938719) (lf 999897535378866224) (lf 52232909938719) (lf 52232909938719)) (node (lf 16980598971) (lf 130856648556636) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140627843104918) (lf 1144021520219095098) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341807) (lf 1144046258828066868) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280612) (lf 8191048000041778364428) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358904033) (lf 8707908125872637149216) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 11745435815) (lf 1117002668952191000) (lf 11745435815) (lf 11745435815)) (node (lf 647179) (lf 9150593983432754987092) (lf 647179) (lf 647179)) (node (lf 1941739) (lf 9530015758) (lf 1941739) (lf 1941739)) (node (lf 3440961) (lf 1044943972181000260) (lf 3440961) (lf 3440961)))) (node (node (node (lf 106507) (lf 878287699444989976) (lf 106507) (lf 106507)) (node (lf 12819226767) (lf 8412724189696705167388) (lf 12819226767) (lf 12819226767)) (node (lf 6510256153) (lf 1466448) (lf 6510256153) (lf 6510256153)) (node (lf 1859763) (lf 96767761055776) (lf 1859763) (lf 1859763))) (node (node (lf 837756402579759250) (lf 878297596391964716) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120639541) (lf 9298023798844391161900) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918371161194654) (lf 108863664291910) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224719085) (lf 792718201376342042) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 106113677910173) (lf 16107765955) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 9298167921729048674362) (lf 1581121) (lf 1581121)) (node (lf 61029942616135) (lf 8117306059743079727116) (lf 61029942616135) (lf 61029942616135)) (node (lf 9482770506746634698944) (lf 1062939679261229092) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 11342766245) (lf 8264852999531353325596) (lf 11342766245) (lf 11342766245)) (node (lf 6241787981) (lf 9298185957018279116896) (lf 6241787981) (lf 6241787981)) (node (lf 139104396091627) (lf 8117288046444081840142) (lf 139104396091627) (lf 139104396091627)) (node (lf 3244363) (lf 1062977062656868420) (lf 3244363) (lf 3244363)))) (node (node (node (lf 113261375774854) (lf 878288799225069596) (lf 113261375774854) (lf 113261375774854)) (node (lf 97318524526761) (lf 7895981169550786134046) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698569883) (lf 135800424005664) (lf 14698569883) (lf 14698569883)) (node (lf 16712114357) (lf 130852890460196) (lf 16712114357) (lf 16712114357))) (node (node (lf 121506840682651) (lf 878307492130979886) (lf 121506840682651) (lf 121506840682651)) (node (lf 1531963) (lf 1080989266438029356) (lf 1531963) (lf 1531963)) (node (lf 8657838173) (lf 1153057310265835630) (lf 8657838173) (lf 8657838173)) (node (lf 141304358887647) (lf 8117306070738196004896) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11208532131) (lf 131955758227542) (lf 11208532131) (lf 11208532131)) (node (lf 1153027620231119008) (lf 1135039060378615872) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66527500755045) (lf 990868890010025996) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162395) (lf 8781695104366632828964) (lf 3162395) (lf 3162395))) (node (node (lf 15772016813) (lf 6862963500321660567580) (lf 15772016813) (lf 15772016813)) (node (lf 7449747535) (lf 1144052859924365436) (lf 7449747535) (lf 7449747535)) (node (lf 69826438324327) (lf 792711604306575374) (lf 69826438324327) (lf 69826438324327)) (node (lf 3162463) (lf 1044957166320730192) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1204359) (lf 3260781) (lf 1204359) (lf 1204359)) (node (lf 15906250925) (lf 7822257242551085383708) (lf 15906250925) (lf 15906250925)) (node (lf 14430134419) (lf 1044933529236733964) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363565) (lf 9445624756539425865742) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5838675991) (lf 878297595452440606) (lf 5838675991) (lf 5838675991)) (node (lf 1466515) (lf 8412580081105698816040) (lf 1466515) (lf 1466515)) (node (lf 9298167940976811344076) (lf 1112516662316040228) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1153058410315284712) (lf 120959567364166) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88521357582479) (lf 1135014320561684532) (lf 88521357582479) (lf 88521357582479)) (node (lf 8389140509) (lf 9297996781644673400884) (lf 8389140509) (lf 8389140509)) (node (lf 15504023779) (lf 9395896332) (lf 15504023779) (lf 15504023779)) (node (lf 70926620958785) (lf 990879885126402080) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 125905692598437) (lf 1117019164512288870) (lf 125905692598437) (lf 125905692598437)) (node (lf 7896134315035445444742) (lf 1144039663100477540) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835899561) (lf 9445723834631716569100) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391797) (lf 8191345257408394657840) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134610055) (lf 3219847) (lf 10134610055) (lf 10134610055)) (node (lf 11142328850567594819598) (lf 1144024266984898588) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1108007568553951430) (lf 98415820800014) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023669) (lf 8707908115977032499214) (lf 2023669) (lf 2023669))) (node (node (lf 101165808427158) (lf 878304193193394216) (lf 101165808427158) (lf 101165808427158)) (node (lf 1466535) (lf 1135039058768003112) (lf 1466535) (lf 1466535)) (node (lf 105785658228184424664121374) (lf 1112519961656279088) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16846119099) (lf 140752387571806) (lf 16846119099) (lf 16846119099))) (node (node (lf 1318945) (lf 1008913531800387648) (lf 1318945) (lf 1318945)) (node (lf 8523341871) (lf 1144024268998164538) (lf 8523341871) (lf 8523341871)) (node (lf 128108474425509) (lf 720652910756888588) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304224751841) (lf 792723698934480932) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 11745419399) (lf 8412670144302153367576) (lf 11745419399) (lf 11745419399)) (node (lf 1679555) (lf 9298185950421209350228) (lf 1679555) (lf 1679555)) (node (lf 1925347) (lf 122055320911886) (lf 1925347) (lf 1925347)) (node (lf 3195205) (lf 127550328799300) (lf 3195205) (lf 3195205)))) (node (node (node (lf 3020136461) (lf 878297595049787416) (lf 3020136461) (lf 3020136461)) (node (lf 131404458745999) (lf 9371954881531346681884) (lf 131404458745999) (lf 131404458745999)) (node (lf 1549304248956256280) (lf 15570722920) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8389599349) (lf 120957017227296) (lf 8389599349) (lf 8389599349))) (node (node (lf 981886983952621714) (lf 109964250415148) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120639529) (lf 131954818514988) (lf 8120639529) (lf 8120639529)) (node (lf 1843297) (lf 135804584968272) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 8191147086930162090010) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 123708011454623) (lf 963886881576763476) (lf 123708011454623) (lf 123708011454623)) (node (lf 8657575969) (lf 1144046259230720058) (lf 8657575969) (lf 8657575969)) (node (lf 131407277777095) (lf 8781388846397831544844) (lf 131407277777095) (lf 131407277777095)) (node (lf 3547567) (lf 8707755005684329529380) (lf 3547567) (lf 3547567))) (node (node (lf 101716705222821) (lf 9371657643955939688476) (lf 101716705222821) (lf 101716705222821)) (node (lf 7315497029) (lf 1144046261780856928) (lf 7315497029) (lf 7315497029)) (node (lf 139104396091565) (lf 8781370833098833657870) (lf 139104396091565) (lf 139104396091565)) (node (lf 3178833) (lf 999907975236288582) (lf 3178833) (lf 3178833)))) (node (node (node (lf 3288457229) (lf 878300893853155356) (lf 3288457229) (lf 3288457229)) (node (lf 132503030849705) (lf 7822257243650597011486) (lf 132503030849705) (lf 132503030849705)) (node (lf 68725718605853) (lf 1112510064977739808) (lf 68725718605853) (lf 68725718605853)) (node (lf 16443547861) (lf 11811815472) (lf 16443547861) (lf 16443547861))) (node (node (lf 120957017759898) (lf 1008913530592428078) (lf 120957017759898) (lf 120957017759898)) (node (lf 1126004372998078618) (lf 9298276000423524368428) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010313249) (lf 6493893502061884063756) (lf 70925010313249) (lf 70925010313249)) (node (lf 140203773386943) (lf 7305703374689027883040) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1859747) (lf 1026943873429831776) (lf 1859747) (lf 1859747)) (node (lf 1597507) (lf 131955624050772) (lf 1597507) (lf 1597507)) (node (lf 1621353597059760168) (lf 1071933684510654476) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3440927) (lf 96762392510512) (lf 3440927) (lf 3440927))) (node (node (lf 128655344124076) (lf 8412490002516081475612) (lf 128655344124076) (lf 128655344124076)) (node (lf 5302181903) (lf 12013633548) (lf 5302181903) (lf 5302181903)) (node (lf 13503584176538449985582) (lf 8191147080333092323342) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3490145) (lf 1062977062656868432) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 9150422815860589019164) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933445) (lf 12013649934) (lf 5704933445) (lf 5704933445)) (node (lf 141303419363505) (lf 1062927584633421838) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268893319) (lf 954870333990141982) (lf 10268893319) (lf 10268893319)) (node (lf 134152768102578) (lf 1144024267790204968) (lf 134152768102578) (lf 134152768102578)) (node (lf 9298154428528259072156) (lf 1153057305299779620) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1153058410315186360) (lf 14898937936) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122608365609119) (lf 954870335869190202) (lf 122608365609119) (lf 122608365609119)) (node (lf 8388976669) (lf 9298023803242437673012) (lf 8388976669) (lf 8388976669)) (node (lf 1876069) (lf 129751768203276) (lf 1876069) (lf 1876069)) (node (lf 14167680481138641207360) (lf 1071944679627030560) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 1026915284316102818) (lf 138554572824700) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15638012103) (lf 139654084493438) (lf 15638012103) (lf 15638012103)) (node (lf 132506789159081) (lf 8707908114877520871436) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408183) (lf 8560289146082511536176) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11342651527) (lf 3383707) (lf 11342651527) (lf 11342651527)) (node (lf 16040468655) (lf 1080980469271134236) (lf 16040468655) (lf 16040468655)) (node (lf 9076798001593970114710) (lf 1062947927880466446) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007219) (lf 90170288537626) (lf 2007219) (lf 2007219))) (node (node (lf 85232590957989897477251082) (lf 963877533915988008) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 2023615) (lf 8412526040109193527340) (lf 2023615) (lf 2023615)) (node (lf 140202833862871) (lf 16576544836) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889492573) (lf 6493974574551758274586) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6509830175) (lf 1116999922857476160) (lf 6509830175) (lf 6509830175)) (node (lf 12953575583) (lf 9298113878533520130106) (lf 12953575583) (lf 12953575583)) (node (lf 134705812644005) (lf 8560009903114404757516) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304224555201) (lf 8191147092427720228900) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1384489) (lf 9150593950447406153752) (lf 1384489) (lf 1384489)) (node (lf 1794255) (lf 9372081013107238862932) (lf 1794255) (lf 1794255)) (node (lf 68726792429613) (lf 140747018862606) (lf 68726792429613) (lf 68726792429613)) (node (lf 3342661) (lf 999920069864292420) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13691617421) (lf 954870333587488792) (lf 13691617421) (lf 13691617421)) (node (lf 3288719405) (lf 9371972895929856196636) (lf 3288719405) (lf 3288719405)) (node (lf 6376087579) (lf 15973376110) (lf 6376087579) (lf 6376087579)) (node (lf 8389566565) (lf 130852622024736) (lf 8389566565) (lf 8389566565))) (node (node (lf 1946378253) (lf 1026927928967725100) (lf 1946378253) (lf 1946378253)) (node (lf 12416622745) (lf 1080980470344876076) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051105) (lf 135805524607056) (lf 53332690051105) (lf 53332690051105)) (node (lf 1139548161054703836) (lf 1071941381092048922) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 123708011454617) (lf 131955623100427) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744817) (lf 9298122889031309770816) (lf 141300197744817) (lf 141300197744817)) (node (lf 127008828350631) (lf 792710505600253964) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244301) (lf 1062939679261327396) (lf 3244301) (lf 3244301))) (node (node (lf 15637749925) (lf 8264898035527627112476) (lf 15637749925) (lf 15637749925)) (node (lf 7315496973) (lf 1080990369707769956) (lf 7315496973) (lf 7315496973)) (node (lf 130307497500845) (lf 7305649321597894688782) (lf 130307497500845) (lf 130307497500845)) (node (lf 3293521) (lf 8781641079862801956934) (lf 3293521) (lf 3293521)))) (node (node (node (lf 5436219407) (lf 954870333855924252) (lf 5436219407) (lf 5436219407)) (node (lf 132504104607917) (lf 9298113863140357341214) (lf 132504104607917) (lf 132504104607917)) (node (lf 68725718556701) (lf 1071955128343183392) (lf 68725718556701) (lf 68725718556701)) (node (lf 991351) (lf 129754184122416) (lf 991351) (lf 991351))) (node (node (lf 18144022454287) (lf 1135014320159031342) (lf 18144022454287) (lf 18144022454287)) (node (lf 8389140539) (lf 9150422825756193669166) (lf 8389140539) (lf 8389140539)) (node (lf 106390194929471084095471648) (lf 8117206980551277395980) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445881518900173848766) (lf 8560081971703559094304) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 55528894308389) (lf 131956429316192) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728707) (lf 1008923977697722454) (lf 1728707) (lf 1728707)) (node (lf 128108608659657) (lf 8560181039900245147660) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375401) (lf 1062946276330995760) (lf 3375401) (lf 3375401))) (node (node (lf 3288703013) (lf 6862972507520915324956) (lf 3288703013) (lf 3288703013)) (node (lf 14966972615) (lf 806234502648332300) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735783) (lf 891790796243107854) (lf 140203907735783) (lf 140203907735783)) (node (lf 3457381) (lf 1153051255569743952) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693858444) (lf 8486367050803601473564) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16376307922) (lf 806234502782550030) (lf 16376307922) (lf 16376307922)) (node (lf 141303419314353) (lf 8560280120191559106574) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10671546503) (lf 1035935127282958366) (lf 10671546503) (lf 10671546503)) (node (lf 516135) (lf 9298113868637915480104) (lf 516135) (lf 516135)) (node (lf 69825498701911) (lf 1112497971423395888) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523833403) (lf 17180917840) (lf 8523833403) (lf 8523833403))) (node (node (lf 122606218043535) (lf 1035935129162006586) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592315) (lf 9298167918430513791028) (lf 4362592315) (lf 4362592315)) (node (lf 57731139018789) (lf 6493947545257412608012) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304359002305) (lf 9445723845626832846880) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1368103) (lf 1144052856904466556) (lf 1368103) (lf 1368103)) (node (lf 876621) (lf 8412679184486756958292) (lf 876621) (lf 876621)) (node (lf 1925227) (lf 84671925010446) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 8781713125362212110384) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13423018118) (lf 3211649) (lf 13423018118) (lf 13423018118)) (node (lf 131404458762415) (lf 8265105201110486532124) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120967255) (lf 12013928496) (lf 8120967255) (lf 8120967255)) (node (lf 2023603) (lf 120956614574106) (lf 2023603) (lf 2023603))) (node (node (lf 120407194837147) (lf 131954482937896) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361316282518) (lf 8264979109117012951084) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699612319) (lf 135805524607044) (lf 140202699612319) (lf 140202699612319)) (node (lf 114852675792889672658419804) (lf 6493992588950267789338) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 4362346521) (lf 117661167542358) (lf 4362346521) (lf 4362346521)) (node (lf 17114325179) (lf 8412724206189379584058) (lf 17114325179) (lf 17114325179)) (node (lf 1099005867797004452) (lf 6493992581253686394892) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 141303419248833) (lf 891802890871013412) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10920940896786378440740) (lf 6198817663272125448220) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1925339) (lf 9298185951520720978006) (lf 1925339) (lf 1925339)) (node (lf 13429788191944845393964) (lf 6051252710184853962766) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3260743) (lf 1153042459476590660) (lf 3260743) (lf 3260743)))) (node (node (node (lf 3154370575) (lf 131954482806808) (lf 3154370575) (lf 3154370575)) (node (lf 3288703017) (lf 1135039057962696732) (lf 3288703017) (lf 3288703017)) (node (lf 14832853147) (lf 1112479278651703328) (lf 14832853147) (lf 14832853147)) (node (lf 7852433461) (lf 120957285662756) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129505521677) (lf 1116999921515298860) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711688377) (lf 8486511174787770613804) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329681) (lf 140754065293392) (lf 70925010329681) (lf 70925010329681)) (node (lf 115457138711704186634747966) (lf 8191345245313766752282) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1008911880453079196) (lf 1144030866671910996) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197695649) (lf 9371954901322555981888) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076843046387410583718) (lf 8707655913298387664908) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162383) (lf 8707854084876131860516) (lf 3162383) (lf 3162383))) (node (node (lf 15637881001) (lf 9150341751067296202780) (lf 15637881001) (lf 15637881001)) (node (lf 129757137707148) (lf 1117024664419237990) (lf 129757137707148) (lf 129757137707148)) (node (lf 9298240007368015970476) (lf 8560027918612425900046) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3244381) (lf 1044956066809086032) (lf 3244381) (lf 3244381)))) (node (node (node (lf 5436219425) (lf 1035935127148740636) (lf 5436219425) (lf 5436219425)) (node (lf 1080969475564880044) (lf 1080990365010149406) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 105181121517887267174711324) (lf 792723702357032996) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2040055) (lf 655428) (lf 2040055) (lf 2040055))) (node (node (lf 52228882915343) (lf 109964250480692) (lf 52228882915343) (lf 52228882915343)) (node (lf 3959791645) (lf 9150593962542034059310) (lf 3959791645) (lf 3959791645)) (node (lf 141302345474209) (lf 8781289767206029213708) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023841377) (lf 990879885126303776) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 88255274414894044227608580) (lf 1035953271707844708) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11953940561512599404548) (lf 1144031966519083094) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 132506789404841) (lf 1044912086343876620) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506473) (lf 8191246178216592326704) (lf 3506473) (lf 3506473))) (node (node (lf 7315267629) (lf 1080959578549895196) (lf 7315267629) (lf 7315267629)) (node (lf 14966972559) (lf 135799081828364) (lf 14966972559) (lf 14966972559)) (node (lf 140203773452463) (lf 1044913185855406094) (lf 140203773452463) (lf 140203773452463)) (node (lf 3424615) (lf 8781695135152958406748) (lf 3424615) (lf 3424615)))))))
set_option maxRecDepth 524288 in
private def p33284 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34c28d904510122034416881f0ece1ec405a800506fd1d6e0ff83ed07c6094c1f091592226093c08e861300f23bf475c8f1301ae1d6a8acc0791e2d093e373824ea2af13a423d50db812a436a8aac7dd0fa1454e405882f0fa1093e3a3874105be0d8c090824f09920efc3035145a226047c8a251518cea192a3adc3a7074a0e6c00f90450eb60142859c6852165453e34280a1086545360b48198a2970de42d783c0a1a311648685149804e01028a3d1130dce123c85984c2a28b116427c86e7091e130c858c6852161450e0f9801100d5450608a91049f9f3f647e983f11f9d3f661f383e51fb144fe6b9806f1c0d44f623280caa27705bc0f950ef89fa43ba377c6ef099144e605681d5008944de31986410dad44d63738606a267198436b51318422016a897c3790c9544b62d69128a25716b41e0512984224192893c1690329443e072910f00a9449601380669d233a44746512385ba0d8a890c4d508f944560089106a21f0ec406440b7a24202da786c16922291d763d2875c9d230fa46d4910f07ca3c3408a8e90a2430b9c12585ad03e600440334f0d87ce0f8403f8f0d223f009c88ec24b00cd1f7641787dca23716b40f98019078144664079117a08211f288ac2110329444e22c86e709f21322888c24b0b5a4192887c3e91b5244361f09104a21719ac368510981c211f2883c5ad03e544160138064a2071194064505d87b64172880c6850d02133287fc3b1075a43f63428681098543ee1d9824302da07b27b5c51b0a3e3daa87cc2af0c8e1572402c80506fd43de1208066a1eb05a410f50f38c2e181a878c16903e543be37384c8a1db05a40cb50eb8b7e43a626587e2a1cf0d641af82bea1cb0ebc871c28f051a006a870c75b0b7d437e2728d86a1bb1d2c2fe87448f171fb43c544e789ce437426c84e51ff943762738fe509a23fb2273c4db09e2139c7ee503b87b240ea86dc041007e0b8405750d9821e044c15f481183464022265c7ed1021131e26583b7098d435e04e8430a0f71a0419f907a8deb1a0437a50d58d4e1b42869c28905ae0a5a868c4fb09291f363e683aaa19f1ebc3e850cd86720d92349c67f0d2517d633f85f4a1971a246f850c98cfe164c55246978cfe1a5a863c2dd218b0b6c01e50c3905e202a819c67f206543061729032a173165485c50bf86721ca41b54835906e20d285eccef00f637aa85dc593008142e633f82e30d2142de22b80ff016942d60aa83688f5f20bc3d745f58b3217d2859c0a12163102c21950af8eba1e943db50ad8fce20b43e7479f906e1e7a855cda51cde01c468450a980e23bf2853c0d91c7542962bf90a38352157a850c52d0c9541de33f82e320ed427e33f858f0d21427633f9076a13719fc17186610b2a1a4284cc5951031425e1a18604a0470b6c19c827906c91e4e15090230eed1d3e3a78792a12b1a0435086f0a1270a24169866d052d424684481c08efb205c3be508f8b9e1b52846c7a7104b209c412429b85120a6a845c6a10da142263be88171051421e14482d3052d04a62e786d0824b049415a8128a10b19b436950838d421b4a3d4c74f0f514206287853a9003205c400507f8cfe198c83e82a70d21206633f866705b21a423a8c751103218b283ec50f0abd1e3e419878ea0f71ab437a47958ea21e5415050798f4e1dee413877a8ff720dc3fd50778cc21a4283ac645057d41ce350864aa0e3029415f506f85161a04356864a85330a2414c506d9eee1adc7b8506b8ff620dc3bb50698d421bca833c5a720cb05a40f6506382ce06d236cc45f01910a5614482948dab1b6431886d4a0c319fc33189b0a0bf19ac36b4a998cfe2a622a1c683035a144c2ae453d8a7a18cc2a1436d883236b21b4c36d054a0da25b2cb6517c61c045f2505d81d6015282dc66f0a75416639583390de9415e1ae8357057d20163da856f0e9b1d344025055843a0f7402b5053901a414640f87b0a09f0acc1b24aa585be1a5a116c22d0f0b0a843c288270f310e461ba8390954719fc2fac2e30d2d108e34285f50782103425e86ab08620ad437a441d883a18d42114aa18c62190c20d4a9d842e015a3c3c8170f0d26de147809b202d26d60d4856093630b8c34a49ad935a26c44da8439136d2a6e172869695330b9434a49b393662a8c5528439153926ce4d98aa108762a6a4d9c43f088a2a624d6c9ab136610ec4d649ab887e11144d5504d8cc61a3a825c0a109820d1421886430de941260328067008200fc050834105c2405a823c2370c0941161e7851b0b79410e16983668eb31d64820c8130fc140fe1b8852306fd40f61b883cf0a4600841bf503b8b4e0f0281cc5a3078140de3da87758fda1dd2230c4610c9540d623283c0a06719843495031804206e428f817aa05f08d4033502d83ba0102815c2e103c140a616e836aa04f20cc40d47b9905a1ee2812c01100811e36150878d204720dc3ca502183a2010280fc1d7008140661a286a120311d7e416875ea03b02ac15f501b905a1d9a3adc8110fda1d6a3f7c7f10fdd406634084bb0e3a1bd280bc68303520afa80ac33f0d5a0bba809c40100d540460c2801aa01f0b74806c151015d17fe34085ff17bf06c42b14aad97be15a45564b9f835215724d7c445089610fc4d78b9f2017026421841cb83b6072c15f50098a1a1522803c1810035) (ReplayFast.packedGroup 6 0x19ec408481d8ce6107a40bc44b1355204e33d90088a9719ec2a545498cf615221bec37106f90e061b8838086f70dc41bd437f86e20dfa174c28705d11a2e33b868a8dc319e437046df8cf21b7a05cc04b01710e1e1b9838687170dcc1c540b5809602d2149c28505250186024806087130dcc1c44051808e01423d5c7ab1f9d1fc6200910c8f570f8c7ec47a587fa444a3c0c7ab0f011e6641387988f471e943d1476b8f4a1daa3e2c82f0f891d8e3f887628fef205c3fb424f9066093a3fac83310611fb641987f48f0720dc3c1476d906e1db23f3c7ed10851f6640988408f97207c3ec47bd903e1ef23cdc82d0f351f2641687e68c5b207431643ab8f920eaa3e3c7c707551f163e283aa8f871f2c1d5479b8f860eaa150c79b05411e663cc82a0a1f30f3c8a150c18cfe4302864c73b2191428e34190a2a14b1a0c85250d7881e435a834c68120d1427e171909ea0ff15d483f507d8d0641f2811c729204541663409058a0971a04825504d8cfe4132552c67f154926c633f89b0936b1a0c4da439586ea0e52378c6810de11be634086f88de71a04379441386ee104a34ac67f0d291a4633f86908d1f19fc34746f78d021bda044c28f01110a5e14482968abf1a0c2af4bdf8d062f7a2b1c6830ac5156e341855a973f1a0c5cf455d8d0615722b0c6830ac10e4e1ba8392871f0dd41c7451586f21452805c685201510be342842e886f1a1421b44318d0a10c221ac68508690936200824c8c7f18fc87c509b8e5a426a833c21320cd41862c79060a2f708d40848069077241928bcc03307f640ba3f5c8130fd545de13a81eca2eb082c83251738d1215c28b8c1950ce2421a8b7c3f90781446e22e911aa2db05a400d516b815a076401e516988520eac1c487c5105e1eea8b3c3ad076e12428b2c23920c5458e11c82be902b1fb440a5161841608d40b481eb20ca0ee42d882ef00d1457e36e85eea1ef100487b515d86b645660149158a2b70d5411f8280a2b300ac15f51478b4217ba8a2c3fd08b213ec262514386fe450682985bca277077402251338b5a08dc0f650278d7a11f23cbc2a10c5a409c3cb424d80620934033511b88b6192a7e7cfcf07d60fb47f5511983be0afa3cec2a10f561e72888c74722661d223b4c82f0ed1443612583a6a02b084488850138b5e44ea3aac82f0ea93fa61bb83c09dbf36b406d8d9e9d770a2c80a4eb9925e24ec38189368fc31f8440987b29d233a446c380db1a4d3a4606b80e31dbd1aae35586f49c271af42df41e783ce0f02692c247057d0bbe145833d05dd2d8e5b180dd01a603846924d1d8496404a5b1cb6301c6036c68e4b639a66035c75d4773874a0e8c1cd86bd0ee52a6e33f8a9a96af0a2c17740b79d220fbc1f180b71b55287e108880b82d207c2219c68508651ffe41387fe816f02dc74883e1223e202a50ec15f02b6206e16e836490170fb41f583e307c245047f547a185ba00f23b9d1190b7d1d9e10f824b0b5a43c2127c81b0c5902de74883eb07c60e941d1839b049e02dc7ee8fe91e221af407081ff0ecd02de74883e3016e0fbc3d08e16874f16b430340b7849e3a441f783e3074a0e8c1cd81ff016e0e9c70886bd01c21d9a1d3c3a707c604743b980d301c23b623b9c3e1223e07fc1f683e3074a0e8c1cd87731fc50e9e0ff83ef07c60e941d1839b074e443470887738d7a1d9e2df880f10261f84274847c874f038474a43858022065a05bc1ff049e3a441f683ef07c60f841d383a507460e6c7878dc51e2e1af42df8809105a1d9c1c280f5023a3ae406d80b68eb7003c03245f3849616b48a143859d220f8c1f083ef1b8a0fb478b824b00d10c663f88772849f093c70985091d220c641f18e9a86333a441f783e31b563a441278e1322b2133c1f18319070a04748ad438581a207fc1a584591d220f8c1f083a50736440474f86b90b7e202c417883f0e261b6c266915b0db2021c042843286333a44127875b1c26094c1b49159069611641ed83ed07c60f8418c910509722d5c4398a21143a0f041c285f3143d2d5e1ed83e307c2122c74f86b916ce24e45ab83c1070a17cc5b14e139d22093c1f183eb09f23a5a18ccff90c4a1ae4510848b16cd093e748824f06320f8c1f78daa86330c641f583e31d2d0c6618c83e30f430fb47098ff4863311643ad83e307c20e941cd81ff22b245142df880f10261e84882811d22b60d2c1ed83e106320b9c88d83ed07c63a728a2c3ed07c60f8435c911f1ff11d6e1f783e30eb60e82127ce9107da0fbc1f583e307c2093c66a8fe91c2e3fd478a84592226048408e80791b020f6c8a286c305de446a127ce9107de0f8c12791471b560fac1f18e9707b60e6c1d281ff0b7e203c40987a107da0f8c1f0845922b20d2c74e9113023a456c18c82e72237092c88d515b81a638f28acc3e31c99451e74883ef07c60e84748875b8eb6384e1f0911e8eb70fb41f1875a8f6301e46c1424f9d220fb41f783eb07c60f84359824f07b61ec412786b31d220fb41f583e307c2384c88f8fea9c270f6c1f683e307c2451474e47b19862384c70c8459228d093e1278e908eb745646c1424f87de0f8c12783a199ea01e46e2424f8d660fac1f1824f1afa01e4788424f83fe0fb41f1825307c20e9c1d283a307420e6c3ad8d311b063594889824f01ea04743098d231afe)) (q (ReplayFast.packedGroup 6 0xf9c3cd50f38dce43ca979c0f5084a12c2978c45307ca1f1224cc38d0c150e2e012838a8927124c1d88498a5df0bac17686f2a5db027c04a803ea5d71a9c95452e9807e01040d3902aa5cf1b7425752e587b64952870c3d721c20142971c117022220ca970c0e70db14b7e21492dd804a0e2296dc26f03d94b662d381f08fcb1f8423f47a38f461f9296bc47b25ab41043ea8404a5a708d403152d186fa1f8423d51ef820e47ba967c10922094b361e2837ca59700540f852c9807e010404a8832a33f467c89246a585921a92963c1e30035086e1ee821aa58b100489252c3804e43da960c1a30ad206fa95fc195032e161c40c50798dee1bc415285e38c621a4a2edc5db0766178a82cc4b720b106ae00d90e303560afa352c1c120f20d4a351c6a30d4a0f0295ec5cb0b1214ea95dc32f0dbd4ae62b38812a56f00440cd454f872e00b42a752b587b603ac24849b18e921d1c33089b0a56716b48ba52b186662d5a957c15506cd47ce01991f2a55b1c6c1a185fd20d14aae3188635096e10c415a86f48c7b18bc31e841ea55302f417752a787ca101485684aaa54b168c2ef52a38d421bd2890c45322414a8622c83fd0781201e3b58806a53f09bc0cb529d89a610128b0c54722c126ae11a85ad080243dc4d583c1002204248d99106a2c315bc3a687c0905b20b48b0529b8d4e07c294cc20b02d20efc22f845d20ca07c41198b56a52f0d1437c529589d61012945c0e5251501662458058a5271e6c40485bea5231df43c841cb8c2a072a947c0e708be1242946c4f9236d4a2e086815aa36f0ff48db52898756410423c52878cfe166a942c3ff022a0192941c6cb09fe12541df85d88edb1db4080528186c20a0a93fc7cf080949f6202927b8f7a1f4a93cc4550f8949de1fb8390a1f30dc487c527588ca04aa81fc3cf207d49ce2d69034a4d3168c303520b8ce249a28c0c5ad24151f0e8c087c2a4e307ec9385031804240c2938c5a124da494a0bdd03702f516c610685b0a4df458c08fc11f00c916c611a805700ce0ecc00881ec88c7118c2d883c0a4db132c3e1526b8042148c1c0526983260a62933c5a30c1e1b9c3005265a20a0d04892412187fe048488245fb87f600b42fd526387b603a402a5261858e1a2a818d1e9206e40c287cc51b21f1497e1e7837ca4bb1254248866b0d46192a92dc6ad067e1bca92cc3ff023a441210dc21b00ad436e86d803ea4af10e41c45255841a015a8abc41922ad494e2919238a4a30f642ee524f814210d2926c027205d44660e69118a49718742ef519da0364672924c23523e1491e1f8879aa2c701948b18066a4334864028524582d2084c0cb5243804e450a692c2431a49458e1a09162a483009c810523f881e10ca0c5c18b003548f607c8457016945fe1f6917ea47700440cc522f86ea48ba91cc5a10b79460e0b49182a46f05bc28a523583da07c40d3833b04a1153e1fc854ea4670f7410e805aa4630f7410a8058a45f168c8b7522d848e018a915c231203948a6013803ea407199c901521b8852486a913c041244b004490a52238d4e0bba910c11507fe441290fc401049a4364882521d89fe125290dc3ed0a8e0e1a90cd0af06fd481e1ec9206a42f19cc14c5215832a065c29c8296a4271b2c2ef52118f7a1f7a907c4290711483610785dca417092c0f952098f8a1fa2903c5dd0bc21b2c31351cf87da473a902c46905da0332901c2d90d25480600a8196a3ff117422f8b56a3fb169c10781eca3f7119c32541cb935609041268113021e43640e5835b050147e61259066a3ef0f642ec8fe98d9a1b1488d8fe90c9547762d1821923b947d61ee821500ad17ee1c885fb071d47ce1fd8066a3e3083c0ee861b04f94476200911ca3df20cc01e51ed87b247ae36585d8a3d3147c1bf51d5843247528f3c2d5052d479619f86ad0df1428629990a0a3c71c6436951e1875a0ee42ee51df80ca00bc15f51dd8c2217728edc61b0a7d47662d1860d0bb9475e11a9066a3ab18440e8827d22b60a0c11d9049a0924076056901ca3a710b405251a588a646928e7c51f239d47463dc87aca39f0dfc2a387ad0f720e2a8e6c689174d472e1109066a3930cec5ab51c7895a47163f587bea38719ac36951c188b20fdc81d51bf842e014a8dec02d2377075c01e51b9842205a40eb8196a36f1b9c26151b58802447a8d9c6af05dd46c604d809f003546be1cb8040a35b107c24b51ab87a61adc2e151a9841a44ca81ac3fd2069469e5ab9012a34b134423d51a3805a006a8d0c3d30d6e16fa8cfc3ad00a946763ed847aa337456401e51998422014a8cbc20d00a546560688052a3270efc3005191846e0a027e7c16b1f9d463e1b08158a31b0d840b0518b83ba0a028c4c3610c2e0a028c3c55920c5209e2328826a30b1b9c3a351838416065a8c0c8150bd945fe2a3838aa2fb0e2c2f6917b902a1f028aec1d10505450e0e8803ca22705b40da510d86aa457287ac589050543be0ee803ca16f08c415f5049a2ba00f2804c3f9071d3f6620091049f9f14bc2a6851493570904200806890870fec019806a908315440da48378b5a441c87a81ee8a9f153c1c848338392076415f483187f600cc032482f805a0dd48b6480586e220122fdc0272091108e2fd8422905b082c8bd482787fa43ba377c3fd0ddd207e02590b69023) (ReplayFast.packedGroup 6 0x9c8cf814500c54ce61d981f0a66f162429e5335840601422d8c20d0b614cce008854307214cc60168390a65f143c2ad532d804e07640e490d900c5041e042810701914cae16a8294a653071c0b38194a64f14e4298864aa64b0fec3eb87cf102a1f2425784ab01ea10940358395044215142f8531f829220c298ec3e707ca3f12981c6bd0b4243823cec28706521e728ecc1a30a9714342a5480b8426202a10ec53507ba08748ec45b180ae0eb42d840b588aa035405a52f781c2135c22983d3204d4b761e89299803e0df21cdc3a50736081c2de516f82d207aa759c7db0fbe406c82880b5000a0df2758c37d0fc211e21f0c3e11d393a4e29a85da8827119421580870825390e08a883087c30f8473c83e31d260fa46da83e522de20c408a807f1cad0f861f48db52532390c68c83e31d260f948b78c570bf60e5c10d8eb11d120f84759529987d236d41f18e9307ca45bc1d1839b18ae07d47218d19106204547448e570bf60e5c10d805300ae3ac475980d107b6146c7539157083249de3ef905106f5462622c903a9c870fa46da83e522de488403d8e5687c30f841d283a30736146c8228809101a406c828837f06f6001400f802124ee0f9c1f48d191cce36d492c91051c8603d420c80b523123a9a93bc3e107463a746878e5d07ea36ac92c91051c7a03d420c80b51d2a462606883db226145be74b83e71d59453622c83f70985447e8a6821ea1bb0d3c1a68ef89abf0dd48b747978a1a1e5a560c03307f60e3a55ec2dd06cd2ae604c8432956b48ec01e4ab387de4b724f4c4bb068a1bda4d6c9ad1baa377c28d8de0935b26b428f85231c5d26b6700851d1bfd10c6219927708611e6633b82d1011a1e624d5c167077600ac00d49a586160c4417f8b088a9b153431e89e505e227a231ec54d05ea0bec55a45f3879e0f146c0454d93ce2acc1838abc890b4b1c6af4245935635520aec15d158e2ae41788ac082bb057455e82fd1569057617b83091565027e0ae89a5013e0efc1db82450e3e1cd497b931f0c0d091604f815d0d920914242815e848b117c22c91b3260617cc12580950259057682e911f0a9a269404f845d08be4a640ae860f23124bdc337931f135905762a6845f08ba4a640ae809f21ba0d6488f89a5106e091431e901ca23f124c075911ea5f73aec30545c3812e024c00d45bb8b760e7c2e1511f8a9a027c22e845f0926057494c815121bb1d2c86e860f106d3f3e7e78bed00ee301a7e7c06f00fa30c24d2c637051617cc125823720ba45b22bac53b042614fa2a6d11f013e417417286950c2619fc4d2845f077e0edc2a685750c0a180411b8ebb03e23f3c125916d22353f3e7e7852d043d45b698c931c8a9b0a5c4d283bf0a9a446c147828b0be607c411b916d043e462636592fa8a9b153491b511f813e116c22f83b70c6e1b24332868d0cce198c24992fb01d6447c8c493050cfe0efc055931f011245b410f81ed02ca42ac0ff930700de01f41eb8dd91bf240c470a531f848a092480e516da2da00dc8a65189813e1b24332849302a218dc33f83bf076e08dc30b91890e8e18140d486e9203945b61dd916ca637148c28e8d6aa5333aec958874482bb0d8430b874a813f027c07583b7223e4c6c0ae503f86be466a5d0c3cf263d057622f845d013e05741d883b7077e03ac88f8485253240fc0fa81ef046e4c845d09304a643183c9525299813e0edc075911f253242aa98fc51b06fd40fe1db83bf013e03ac88f848501a24c7c8558361046e185c8c486050e9606dc2c193211d3639fc72e8d0f079e008481f9323a15e0142990c237077e0edc302854501d64c841e4932300e236c46d18da70a3a007440253238792341c68a8d0b0a3a008440253219a2e01c46d9531f8762183c97d92a50a2e083c684931f1ba637ac6f3801d0796486298fc0711cdd4c766508c2300e22fe298cd31900de01f4617531ba6224c1a98ccc0500ee2faa98bcd6500ee33c281bc37f206e05fa98ac52d2235205e342867f102d2eee04e801a934b0a340b7911a8be72eec4d6415da5524ac40b0409f88ba117c1db809f04962eec2f9815d0d964bec8d989a513592eee1df83b702b71a0c340860a813f117c0ad91b3013e0efc0f78bbb046e4c4a5d0c20917414c4e984930d262301f4987c06f1b554c36737930b80e23692984cd09260f33a403b8d0ea60b4c146af8cfd00ee3602982d3051f1601c46f9530580fa01bc70b52c783fa080c79d4b8583ee353204fc45f02b646cc04f86c91709352e04d801a813f117c22c83bb260604b415e809f01364b1c4d64b8582c6117c22c83b107760d641b08055025a0af404f809b003605a40f1821f135a269497d4b7d9a96148c6cb4b7780ee35724d3c07d1be12696364866f0925268e4d18b77134a10fc4d34b77888611045c249a396ee268c2258b7ca6070adc1a089aca60300941f78060a5ff01bc6fc52fd87ca136420252fb877e0ec430785d8a4c319549304a598ad6296297cc3e91bd14bde1df83b720271a0c340860097770ec402d4ba1840a34fa5cec51b0a3a320a4d6d10720260a3488d4817935a205c5ce8441087a2e9a5cecba1088e2eea40bc449102e110c5ce4a95952a2e2c2b68b92935710a46ad45f388ba117c1d883bb076e092c4d5815d2366417441b415d82ba4ac42f952f58b42))) (q (q (ReplayFast.packedGroup 6 0x13b47c754338a362612a18d0e500ad50be0c6932aa2ff45fc72a540ba7460df29cbc7b9241d45fe03f8e769fb70f9c1f18fdaa1b70ebc02b4f9d85120a3431b86470a76066223dc0d108f53ca60ea81c7057d2606684807f1a0920be21484ac8f1716849f145fb812a0afa236c39921b509963dc917e8187019c1da83b907fe006c0f980630136030a0bfc3c5004e0dd41fd882f2816449487185fb072e05fc1328f3b1f363be4010851f09e60dfc82887d327ce092c7cf426587f64494013837521c617ec1cb817f00fe39520bfc53d078a0dc40bf82651dee3b8428d903d0f6a1eb482884cb0fa6092c3118efb1302168497a93e7208a16e4236939684cb0f1413284f31cb240f43da87b320a2132c82087d327ce10141d183a5208a07d4029805701a20f6c8ab824b1f29099679c84f3207a41443e983c5080a0f9c1258f9c82ff088403f8f290a36391481e802103f606e43da84cb0f161dd42dd8265061205fa794cee90042148c0fd91410b42092c794542da19e40f2a15c5a1228150a63e887af284f40f4683482f905e502a9cbd3971de5508686792fc905f20bca07d2590422466402b83db01dd20be1fd910524ca20bc8cc809b0176049aa05d40b1a1150361f284e10809502ea0694210fae0f14a05940f27ce13cc6825421a84250961cb942386ea50142fd5421a816132c1e294210a3601fc69d81ff2471508603f8d36a7f70fec9fd541f8996494c8da8cda9c2707fc709541d804e0dd487152938b424a4a938c37124e1506e3ed92f6a8334bd43e75417a7c61f3aa0ac4cb0b8112b607c8457095943ae97b86bd21d5504e22f80caa7c7012c9f154118a4607ec2de540f80fe34eaa06c07f1a71502e12591f281870cf40618126a813009c86d9104a80f03747265405804e438aa01c19d21260a0aa00c0dd01c63c3a9ffc3d1003e03649fe811f8eb20142017c02f023d4ff622a80d908f94fee341868500660e529fcc10901954fde0718e4ea7eb038c78e53f387ce4fc62788404a7df0144857d0af06f908f611e811300c54fb66a58044a7d70f9c1f28ffa9c8747cc11e82391c860fec0198d4b072e0e441c780450d06402c324901c83b70d6c0ed8282a41b10646254f2d8b4e4832791cf2d09be3c8a792c4d309d63c929e3c6830729352e0ec81dd23e608f411c883107f60dd4961802721c64f1c1ca86830a86352a9f4c39900814eee1d693baa7cf0f9c20253e587ca4f8e22b879aa56f067495b826f00cd3a4e30d8e92a7c311542298edaa7bf169c11a81eea7bb009c81653db851e0a2c06643e187ce0f829ecc4e109ea3ff23adc0f50db612ba08ec3ff023a019236cc0e702121d6c36c53d782d247229eac1d5007947ee3e484aa88d311a48fd51c983e247240f653d387620efc2f0444f8d12113a9e8c3ff022a01a29e7c01903294f363388298a79718c4320853ea7934f1c1ca51dfa1b2477a9e3c68501420afa943c683250d4f163eb8404a09347c41418231046641229e1d01d0079457e1f8915e9a97009c6a58832a78319a429f5163812a458a981c095015d05ee010817a934b0824981463d934a18f297ac3c925e94a0e1ec9282a77f0f9c94a51cf8042473a2cec2190b394e561e69394a5bf0fbc96f409f89fe027a957c2d3255d474e01091e8806b00d48e95253879e494a9cfc213273d182619b8608a6d30c949b4438b87de0e2a9b2c32b26c947662b491d88be70f442f9526b879e49aa413c10d104d20462b48810a2830f3c8a0837e9017169c40552378e5e43022d7c5af246d4ef633690d2a163026485850d78d0a435a84fc663213d4eee1dc85dea77308c4119901ca3bb433c1bf51af805a46ba2cec3d903ba186c29a819d23ba065c0b3816b0bb61b2c9dc80110b394ee61cb85632406166a2cec59d00854ede04a812aa3830dd48e053b588be039c24a459da18216729d9c33504a14ec60eb8044a75f114c25653ad88324b729d5c6710a75425e84b8600a753042c1aa815ea74f143c2bc8b9ea4a707ec92953a5878a0f9c8f493a3a19e10129d0c4dd08520fac256539f83ae05a49cec535032d4e6e1728692a733151c402539783ea0f6c02b5157879a455a3e1c3f10f854e5620c91a4a7270f6424852518b4e49429c8c45308f94e3e1e0912f86ee44ba9c6c5ad03dd4e2e332868ea71316b430a9046a70f0dcc22983eb0f3516ae3028603068a16ac9c2c4bb0de946ce2d381ec818b03148d9417b82f60dfa9c1c40b085d491e22992468c13052c55e46038c120ee4301520f87d6483a959c23725654e0633990d2a6ff19442b6937d859e1a2a9bdc5e50dbd4d8e1959362a6f34d1c31353778b2a2a8a9bac2d326e719b414c53718e620b7c819536f8916142a9b6c1d1032d4dae1a186f6a6d31c049b3c69b0dc14b8e971803ca6cb1a7c37053638d3e1294370535f8cce4d7a9b0c33706cd0b6616c8296a6bf0b6434a535d85b2199c14c47c7a0a21f1a9adc37506ee2ae29acc2df0e4a43329abc10901ca443c02a800f075a0192976c04125da44629aac66515314d4e17082bea6a317d49a7ca9b00794d361a686bb0e254d2e0848fd8a69307f46b65347807e165c01e5345877a182a9a1c21100ad4d0616b8294a64b01fc78245eb80661f5c9928815075217aa978c3c725e14cfe012917ea67b0f1c2728404a677) (ReplayFast.packedGroup 6 0x50de0139443243d41162d09044a84f146c1e8801f2731504e0739412a7f3039c22f93f8a7c70fac9f153eb804e407a802c079005d3b361bc816b00353b16291851b1ea93ace22f80ce94e719a42a047c387ce29ca08dc2d3057d045603e802e816f012c22b87c2805f046c01780b7200a4d5c71e40b7805e4014025811b06e241749f583cf022a20c47598fd91d8a115476680b701b61af40ff92931eb21064761c7e520793ace80280b1289d04569f583cf005e401482e811b01ea04548da8ec508aa036c35e84191d6611fa08ad005202a046c0179005022a4fac1e7905d00960dc474a84550d7a3b0a9f5c11b1d354b163f09394a4ff0fc49f150058236343a7aec4fb08b21bba766c3cf06e23ccc7c68f7b207a43b43d64ec59ea23f8ca1b8f849d8739bc74b8e9d03fe0fc49494ce1804e018a539c5a10bd91e2e81e8523040a509a08dc02f14e646d476283c506e2488482e9357023633840018ecf1f321394654878a99c33e3c9f58ecd258a3e5208dd3572442046ca2780031d86512a3c5c3e724fd046e9ab905d24420f141b893eb0236513c97e87d10f9e1ebc81e8f610f163b0208dd05d24423fec67085a12876046c7ae4ec5a36a4d5c91083c5289e515c80283e509a63b143e884049d8b4d5c3ee87af08324e54966802101b63b12802c3c5200a3d8c1f384e50832502e010940aa8b3433c9665457a0ba3a92a2ad42d25f9514e8a98404a8a3407488c803c9efb3e447be85471f291dae3b580b8a89b07fc35e85ba9d8751342d0943b1d85513e08d821102d218e402b83b3239151361e283712896168465488091c25512e7b29449a07a148c0fd94278d7a503aa04c5471319154e1fd83911062154c089810f253b446480e804494e729cc684456f8a8e15ba63cc6bd01b611f2001c41909ca0f141b892fd0fa21ebc63c92cd00064bc2605c3e5253929ce01792211a2e29cc1e294272842344a539d4091a2e00bc910802728863cf40558bf1083a29cc0eb8041072e10d4a24921f280a302c9068c010852253aa24c3c506e2344c97e87d10f9e1ee468c85a11a2234349788007241d502668b802f2442009ca24911d078a5024a1492fca89300bc79e8a7317de009c5f880ab16f7510c5bd9447804e075c02080ab288643640a6814502ce4f940cc85771a4a06d29f2d381052e19b42494a7397e22fbc5394b7b9a4a018a539c02f1e7a02ac01394432442487c3119445086a0e649f2804116f6071c79490d900c629cc1a184a9172d51161ba83fb23e620c408990d9035606c486b83949e7b009ca218f3d007a0dd41fd93fb1062071ca02811323bd510e05693d4a883069c0f0543da2a616eaa0fc33506c950266a494371b254f969108d12a72f1f4c97e523d879e0dfc82985c0a2ff0d3478c47698ed248f2876c5a107da1e6a66bc73f06d132be0ff86bd25251e8e19c86f686371e8c18d4cad82d61452654c04b2881327e2d085be990308448764c7987521ebc3ee85b586f616d423c4c7580964f923fec24f0ffa2042017c02f18ea301c66b8ca318f2323481e941f0f6931d601793fb0d021a141e2917f18ea32b46318c9f07c605fc65785a118f2320481e80210a4641448a087d303ea503420280571952133c1d683b1098531e631c939698eb18e463a817f00fe31e42d0943b18be4e5e108919900ae0eb41d991052552287a63ac07f18e9482636b8742a2ff00bc5fa807f17f505fe20086810d06092c2d6860a805f00bc0bf8d571f1646d47c6811b1e6643ee2d08523004250f20bfc02f02fe45fc8da811b1cba50ec2d08e9c8237009c108816900ae43ec1d683af24ca4414892801b0136046a090c3750731046e090811b281200f2256c04b095945fe0178d0ea037059c0cc44ad88ae4824256498180024e5a05ac005203602d20bfc02f1d3504661ed9342805f05fc4c0917f005e0464723544188aa4bd2a1ec205228104660178119236a50f2a0cd419080950f6722943b0b42395aa1bc5a1287550c62218966a58b16840f1d3e303171f3c97e4119804e3cf4962811900765024108816903c6015c0cb819501260ebc0c5540f8f6a132c2dd4f3d807e46ec1cc417b8a4605ea79cc33706c5078e12381e29dd3148c28d8ee893734e8c81e411b834e0754090402f805e01fc08d8f392872503c8da89b907b6498c02b81f51e7926e61e289b9286d503ea078095287a4412a07c1d7258a091ca04802703c5502616b8f0ca58b44941dc91289e7301fca078f38a45b148ca154f39878a13cc73683e31d7f10144dcc7d10f5e40f472c41e38486048615f82112861046e0138399023214f49748f39258a188c5c54119a2920b840139409075a0ed402b9007012602ba017c07f004e00fc1cc8027007e00f42c893472376510401794390236446408c91051fb2018c1d683b500ae07d40f18f3d010b021400d4119a8720f1408c8121207a148c82889b90fa605042024121a8723cdc7988ebf09c2503421487cf0f9212b208dc02724ca0eb4200805703ea3cf408d922c805f0ffc090802f223151068718c7d0a462612a1fd0890d1550f61d69342a877008429181fb2281505e144828d03313cf61e283711e7a40f4010852320a245043e985a1281a3e6279ecf371e7a3afca0685a1282d50e61f183e51efd3ce6291851b1e7150de202940d286b)) (q (ReplayFast.packedGroup 6 0x1684a158c9f0a4620249238e608bdf1b745d542418a4648f20bfc17f039720b4011417f804617bc87b8011048205fca2d81ca8bdf082401183d12442390c3d585ef1cce148c81e87b520a2132c3e987c5207a41443e983d128ba3a723e2cfeb09e2463a2f7c02324421eac00f83d12856148c73085ef28ba336a2f7c6dd003e50ac29185a10046009c1e8804706e21f443eb87cf0eaa430c3d787c5102a49fc0288c9f24be11442f780d10d661054110912500c60eb408484971d8151868bc8022a8bb137c2024f698a46146c7b44f678a46146c7b3544787e61e6aa07c6b7193d406e40c81989fa7148c73145c18ce2434a1d5c3ab208211fa1c9c02d0725008e011801f07a2406c10485c10a360dfc3da84cb208a4acc7e980711d3917062e08c3b1b614ee60b4820b26d93f4e7e98e32a75316842dc501b8b82008c80d801f07a20824038922b06fe1ed42658fd31d3d4d5635c9064a603114c23c522b8a46464628d8e62a037007c1e885b30b8226b41bf80230412406a8c7c5bd074a10122e0c2090b81461e0718ea89eab0ea423c45c18b823d5401180711d3d17067aa80710b82336e35c87d9a0ca39722e0cf5500e2008c74f8f550fb2170466d51478b1244ea66dc0710c2a007c74e89a51d2917060e991af1eaa1f6430a85c08fb3074c0b4820b032a4db40ed87178ce20a5a2e0c3d100e21ae42e087b50996327c74e45c187a2007c03886b906fe497c28b8e9d1d1a312462385a107ea00942df85c11012203c71e87b90fb22acc96f925708763a5c38b84fb068e336a870d20303314196291940f20793f369f98de29eab08240118f551f9a406e3da84cb1b4636dc802c5231fa71ae42dd4fcda07a368a7aac1dd004646bc1e88db71b5636a435c84f107c610143e890c3193e4acc6da4ed987c61012762c0e31b59377e28b91828ebf15141fe93888b831ae406b90e0894f41443e993f288eb19fc340874882fb438c80e402382fa11d430b8023094e082400f83d100e23b14a2344a78412007c2d9802302fa26b423a8617228216846da402388ea185c0be84a70412007c1e880711876146c1bf91410f5a1edc1d2859f0b421d7c3ae80510416419411980d1044217048a1918f004603d40304c3b80e23a62253c209094d06ae8ac81aa894f11d430b817d003e129c70a8e19186b146ca1544a78c2e0d8400f83d1094e2e8428d90f90f6e4144a1583a50b3e1d743e98c3918760144202820b20ca08cc06884cf046240740b144a782fa36c223ac17d06c2007c1e88fcd08ea129c0fa8207050609fc0db822100e23b147aa837f046e1ed47ac84cb102a1d342d083f5228e16e42b886db0d661a1c3a144a7803e0f440388ec506fe1edc3ae8051094e13fc619c0e31d291dd606b8ed8894f007c1e88ec506fe1edc3ae805101a216cc29e8361186a058c0af84a7083a3a5406c8e3d083204345d184d11d2d129e00f83d11d8a0dfc3db875d00a2034425386b30d9248f454c85a10e92311c6248e9d068a20cc8c844759f9a05f41b085b3003e0f444d6837f0f6a4144265874d0fa611d40fa8207050609fc6ec8ddf036e08dc6f193e7099e1dd223acfcd1b56007c1e885b302fa26b41bf87b70eba014406890510fa61ed4265853d06c236c487c85bb17160e943598405099e11d40b1815f186a1d1c01d80ad094e0d1461982809f9b0d848024cdb83a2039c0b193a9015a40749f2901a988340748a1802d073130d661a8162847708ec8c344a7894e124a61ac09502bd1dd62d085710b721a1c359874a894f4d543a5417d9882518ca30945d1cba148c1b0861f03ba0a0c0fa918b0442007c1e8903d0f6a1eb43db87750ebe1d7402880d1094e13fc119816302be03d42e085a107ea48f4030800b062a05f22e0ccd919b648aa253c01f07a20d8430f81dd050607d43db875d00a203443d687b90ebe462c110804706e217047e69301156603d40af84fd1d3a43b461a84a71fb917060ee801f07a20dc41cb80451d3a16841fa85c1199633349dc4fcd9fa63f342d083f50b81518e0389461a8ba518429183610c3e077414181f52316007c1e8903d28561edc61c8c3b0eba01440688233046240740b180e309fe388aa30cc411b45517e1e884e527464eb2a2ec3610c3e07748c845c1808e1ed43d687b709961e6c3ae85c108de0142a2dc28b220d515e1d684c4a7df007c1e893ad2647038c99150b7a03a466a4d2c0e313494016105915c9883187c1b081d304160a0a61ac01f07a21edc3ae80510f5a011c1b885a121da11bc91e4c33986630d485b4b7b803e123c24a841501a24fba08ad1d3219e4f9a017c1151cee04540178b7b1882081c72c4c41804e447400f8e59245a39e25bdd457244200bc08a8b7b07a2310482887d325fa39ca620d4571e7a02ac0139443022a00bc00f8ba125ba39d46208c3f083234948028e70a8af2dec08a802f00f6391aa27c01f07a2512e81e87b70eba03740284b7b9cde04565bd81151d352dee013802f022a2dec88e820107a2007ca23c37f0f6a132c91c8e9c96f704545bd85231cb95116013944324420dd49fd940528894016a23806296f700bc100851b003e0f4480292dd0f6e1d740288115005e038c5bd50058a36045420c8b7b9d323a5408a90051e7a312462380ab004e2dea802c115200a39329c8c4d72721) (q (ReplayFast.packedGroup 6 0x18a566d1d31a292b2e1f383e51b251d7e9a08044889b034c69b43b9814e1132087c10f288907661dc882d0ebe2b340ec932315960ee4910820318752b2e1e8801f00a23d8c85741d983b22b2c1dc81dd159a009c01e8ad1804e493411a806319ce05340a2929f22ce190c318841e959b07649248acba2f20e62558c02700c6052c14047c581ae038c71f463b957a00f21dcd17903b20e649248ad083b308d40138ab1047a18ec8a481c903b2018c08790750212019c1dc81f516ae07ba31dd3dd15621f143af92c3249a08d41dc8f3d229226d4996863b18a52ac611a93dd24821d7c01392c300ce317c5668acb004e019c1dc92411e7a0cf403d8ab095974b0c3af924127ba009c0338c5f159a009c03383b924823cf4565833c959b0ffc1dc91f3003e2b3403d853d03ea3fd47ab8fd11fde07b428f85470a862e2262fcad123e64f749619149136a18ea568c75f25912b367938f151dd63cac79084d927492b2e1018c8c9563080c62f463b804e019c1ff83b924824b0c10793df1e7a0cf45588acd23ca18bc31d867f15a614fc56885e91596159c67252c99d3601ec72a433d804e018c10793df067a4b229ecc4ed27b14b162778fdca0eb18e483a529f876e0eb48b3910b092949d601380630502025416e80aea4bf033c078517181c603746e351418b4e45d40b483d9253e3cb27e6d27501993d8e20c8ea4889f13c42274f5fa2ba3b160e8816922e24ee20e7c025239d07160e781c5057d30ee7af8f63258a4eb260ccc1903b630ea60ccdb103b7076c60c852d80e201b472641db98324e8c0ed83d1003e14b40388e9524be106474a452d83ea4fd476241dba74630640388c4718923f341e8801f2282145c296853306fe446c3db875d00a2034406b81db1c793f362ce8ec580e2080c72e4c19a7463064a0181dd0c360f4400f8dab1b5a106476284e506fa1ecc3db905120821d743e9848100a23f3435981f51d253066a0193a3003e0f448a0851706fe1edc3ae8c189f9b07d41418e6906c2080c6ec8fcd1bc93066299852d07a2007c60b8c1927da446c02880d101ae367c0edc1070c3647c410782310466076c15f54039b5601ec6d053f58c36074c29a94031d254fb630d83d90406368c29a8f2ca7474e8c3af80711d354e8e3af8db2a647038c75252e780e24b9a94dd29b23914b9e0368f12a4bf4c8c1be52478d4248f633086d2a413083c2ef51919ed20dfa8c3c3d1003e047e071811f22431aec890514187b2186c7964feb82da07ca7e9c6bb09013da628b8f2c9ccf0e5c1c74c8987ea115c07f92e68ebf1d7c01183d1003e082464492c31cce3da406e80510eae41441bf851b1d31399e03d8c89004e4b0c104802307a2007c733851b186a2e8487c87b50f6e41441d284cb0eba1f4c11a85bb00a2101403386b301a24fd426783ad076e1252733c75f0046394a644c2090ebe0f4400f8c891fd60374028875720a20dfc28d806d1c293226104875f00460f4400f8fd31e26146c8a0837e8ebf1d7c6448e6697572eac8a993f2991349040ee93b90b123222733ce671b5601b40118e4c9ccf01ec733516380e2373a89dc3390c0d411e0ee91ae9ccf1d7c959802300e2373c0ee875f0412007c6ef942a8ebf008c1e8801f04121d7c8b18e5d0ebf01ec3af92c30412008c00f8e670a4650ac72b4e67804639123afc75f04120f4400f944b1cce1d7e89d8feb0046411c81e87ad0f72153c6e28f0b25be0e2c3af8f10a277082489d944f1cce44ea8b1d03d22831edc3ae940700a144ee7f5820900460f44823903d0a461ed426592391e2d411e7f580231dc93fae03d8fd3804601c46d04f699e2630d478b4f6789e24e8a760c289051a065275ac5ad208d39a630a823704f9399e036807b1bb1325e8b18064991308d46444c93a0661a4c332849682370a2408d4c8f846e441a1d3c237074d3226105827c98b320d4370417f8e5e480a011c023004e316473391f302fe072e0e893e882ff008c0138e6700c6043c89283b9047a16cc0bf836103960a041b08f3d106619fc23a84ff1ecd072e0e58023004e399c031810f224a0ee48f98c59047a4b0c1e88f3d0c4206dc13a8c8903da05940bd4621804e47cc9f4417f8396008c62c92c302fe007c7608eb48397008c0138e6700c6043c89283b923e6316411e92c30b6607d41038f3d1912072c13d83610c4132260db883319263224a138c8e98b3008c013823d02fe0774733912500c60ed46738c9727d646eca02814b231615f48318c592039339e1b0861f2315325e01181dd1cce009c0318c972316052c01e4c97803e05fc01192c303ba399c1048c97004e018c0878109224a0ee41db83ad047a3da40b681b503e615f42b982ef22761a9c0a2814d092a39a48c38523144d325e64b922d19cd3da679e94509ecf18bc31c868124113cf6145828d03e51dd607187749d8316847b491409ccf08d401147c5804e08f496183fb27f647cc9f68391047218fc80e417f82fe1bec01185b30f8a4b0c31094610732490429e8f6717151f160bf80230f8a336e9208f3d073202aca224bab8d72327a3e2c17f0df616cc2f286210b42007c3e2942b21f23f4a3e2c5b30a7a008c10381cb1a960e648c88b8a839707d411a827c82ff072c01192c3244205fc35b82090f8a419473347c58d6e007c1e8804706e2) (ReplayFast.packedGroup 6 0x51c79c4f2589da3c9291fc4fb256905ae298816a858b197c1624d4b878a352a7fac3cb1fe93d7608b8f5c9d270864749409d813a48fa635cbf318d5335660f8cd48bd70fc42f55157877e497205ac0f709d210641e6845522ae4b4405a87daa7bb03fc22b84d921654ad622c92b4a36f03948cb51938a8a109437391b707fa464a876c37321d943ce1fe90f2a78308fc1aa827a8aab075c8d74515a0aa46420b5c16b0aaa1452062c40101894efe2d0926d2471031688e85ad0496004400983c100d20314883517b83fa4fba2f6d33f22f6151c2d083ed0bd94e9e11b8d92a7434cd4037836ca73317f41a186f2a6374c6c6a04b6b96da2dac5b8c43f16e14b1e10492c6a6474c8c74353979a164cd620c8d10a65b2d9499693158e0a4c52996c6fd16cd4c563858be696c31bf43818b5c964709b416d941e8703007c1c04b1396262d841828b2296270c341898b1296fb4c545be438187020142991c20704023cba990ce871aa607ec6a053158a36147c6a6530384de5102978c153007d471690791c527414b8693d92dea43b1b2c90e52d9a79a1762969d3cb0bb10e460168391274e0102964c5a125870f4c70952b7821a4b828c2c4fd2309144e1ea93fc835b06b4289855ea38f02ec60c50b387e610a48e38ab29b3f0b7c331873d0d250b1616282928ffb19ec28687fc941b07f41018f2e940f035c6cf463d94c229743818a488a9b153431e8a0d140a0bcc5034a0d860a0be45064097812a025c03245158b4a14523d2c459236e42cc3d24ea380ce0d0403240df9ca63a8c06f8d14a47748ec021529f832e0b547949159010949fe1ec86cb264149d6207809d011149363328692a4872fcc65a4c518416438a61bcc1f17e6008c9214c1f983e4934038927518a230da93ad24d00fa02ec61f526f876a019a926cc1f17dd3146877916c983f0abc15682a30562307c628524997fa490e0388c26819f1194145828f019d44d61fe9134a48308640e98535033948b62d183d92541468e31b8649083d464605d802ea3030a2c14780e5018d45e60728054a2cf07d45fc40cf821a033a632c28d0516460260dc03700352fe6146828b25b12fce60d8bf900fe01f45f94c1b97f2094c03f807718ca306c60f802e98ef0a2c1448c7392163176178892098730abc156828d051607ac0f885ad04a1307e2d3828d0516307a586c30905ee2c3260fc21503e12fe661c8c1f00ea319461c8c1f00ea2fe40388bf3220a317410d8c73207a1ed4265852307920a341029239235231da61cc0bb17f1307e5fc828d0516306c03d8beb0436441461b8c1f184e30e40fa9165a672015a61cc28d171246a461c5105842e438a647c28d0516323a87ac21921c543be146828b041e4b62871c1d11d8141161ec922e98c30dd4146828f23452fe6630904500f62fe464c90afa3ea00ba822cc2300ea31827fac3d507a23eaa006c007001a4bd20ecc0e103b12b467f284d71fd91d661e78ad084cb18843ac8480800330d4822800104ca20227f7c7d10f5e46427e8c53326293cae4da932f0a86065a790c3b7092d30ee1e88c3a9e2b0f1c97887d118151d5e16b93e487030e043ab4ecd87fe49ba622c3c7277d20b61e493bf22a60f4ca07423d859e06ea0ecc6bd090102ee05d882d047902ee0ec80bb18893a261ff918883b3076405d92c31d1107660ec802721c6390e1da924c89630fb436e84db085212c26a5c3c9078e3eea66dc20f27bd314e06b8621803a4cd20ecc23d03b208d49968620981b10fc2024ad187ae0f246b2423d8b6208f2566d15327cd2ac61e4940c934b187479648d7a4361ef49cb446d919205dc46b41d98b62076211cc0990869076601380bb0472168411e92211c8607646b28d691ac60f241b992fd0f9e49fc6068d2083b308f411c85b3017607642368ad1134a3a02236c02721dd08f611e80bb1a1508f605d823d1cfd0cf62848bce847b02ec03d8e48847302ec9248e8683b3342c00e8e5a817708f492181d9237e2a741d680bb028a44120ecd2c30472076468c423d959a08e40ec92c30b62353a11cc5b1067a11b492180ab288a0744013823d03b24fa411c8bf117de407211cc1d1248649040139165047215f4558446d959a076468340bb98a602ea19ec5b108d902ee01391bf153a0f6c66d8a9d075a490c882809524ca009c1d78217237e4b0c09380bb00363b342a19243012a0744920833d004e0e648079303072a0a0c16b900b256e18d429d4cdb823a03ba629c1dd2292009c01e91bf153a0eb488280952606403c16b821721ea0672236c1d91a1e08d419e85f3159a0764013806707fe3414689940d0f9e1f242368d0703a2490c013806707fe344c68284e123e6343403180f507ce10a493a84b10c3e1b7468d4acd8b622b32628cc5318a20afa08ac4f3022911b601391f308d92b3619e85f315992e26010922c959b2b341ff924c959b0764687833d03b2344ca2a8d16867b492419e8b890436076466d8d06867b086c0ec8acd0679303608492d2959b0f14687433d9e2a07746a5839903b2086c5c49221159a41443e982350b4e3cf419e8c0725fa303278ad24d07f6009c92493e89c7f08d48fe4ce58dba2f0a646c379075e0ef42ef93c10bb9317e28f9398870341441c04b89a49a0fec5c44c3b878a0f346bd4b89804e08d4924846d88da))))) (q (q (q (ReplayFast.packedGroup 6 0x37c403a8f88a8073c4477a80771b91335e0ab8cd693a7274c51353fd9496291c2b689d6a1e33af406190f126814b9e16b945525cd3c861d68f20a7eb3bcc78780771b8d4a1e9438757a5fe35ea02dc0d10eae4d0489e8fcb1bbe1f1402d818700360ed41dd84c8a5cf302419b8ebd01be030c068875725ce01541d683b100d2032c76fd3f51ce23b7c03b8e94a7eb4c5c76f807701b638e298bc0db1c794b9e0688d29018e032c00a83bf03e54a1e6d6806f1ce1465607180db1a3d3f2e1d683b10991302616b8c089d7b0b5c19a8c089d5f0cd40d7811a9bbf0b5ca014c6f860227b25decfcb238e366a2a4ca0f142e111450841c58ffe152206fc1c505ae0a5c31a80890ce2199c3178ebd177a4d0406f9381051200ec01c80af06aa503480e8269030e418c9fa8c6f00352ef60e2815101de03b49a08a4587b62a720e2c2d7038a02ba416c1eb25ce4c5a31ec0bb19f611368e38dfe83d7372c9738d36838b0b5c14b86710cce18c431a862f2682037c061828902ae0d540a5815106c2071489e86f5148a402c13b89cf0c7a3aba06fcbbd01860b5c14480d1105a07ac226919526820a5c6ef905701be18bc3388355038a29128cac82d2329113641680d100a607ac5de844d02ae34a606887570f8907ae41680d11d7a030c0ee8d290b12187c3048053148a415c0f5520199fe01d469d505785ae516a522c0c724024d020f5c2d7018634a45228271105a2d8c1aa811b02da07aa694c1dd05ae1c5c6945021875e0eec2484d29905a0a249438d290b364d740cb920302ce415a694cd29105b0344a13815720421d5c4165021a37e4d02416c0c3177a09a413b942706aa052c1b087c503ea0344a0980cb227a0edc1d883bf0d564d0403480550c0e08648108d11105a346a810cc1927f93af675e934093d727ac507830114753af681082d70186434c31780af06aa046c0d78ebca8b71d5ca2ac157015d3af6105916e9a53510413e444d9d7a11346944ebd81ae037475e544f8cfe1a043a0544b8d761ae47dd5089a11208f25dec56526be2ef2a22c5590b460fe49f68606977b4d040619445177a09dc8b7542b892e142a9f6c6810672046a6efc2d7052e18bc144860920ae059c9f64bbd85ae0a5c9a086351bbe50aca22827d03262a544d59381284e055c9fa8bad177a10e45e25445a85609c4a2085c11355510619a86830362046a7e6cfcd024550ae9a080c32855377e9a080c31bbe50ae1368273030607aa555caab1329509e16b80aea83742a46e1807b1bf142a603690a8a83301c46e1540f9a5e359469cc07519e133f669c8d8100ea33f26efcddf26813ace0798eb301d91f163e28d0301b63442a06c2d705120a5c317940d2039274e4e9856d145550360b3936ca8070a5c31a8088a7fb038c740482d9a32343c4168d16a7df296c2b489de9f9b3f3406349ef94aa284c18089ee97b30ef4556c01903e52aae2b688be93572aac5568bd8818726ac9a0403182da00c4061511781c2081435e9116a62f01d46bf4c6f90f221dc21d888294b3277452c8a5c93570b5c19989ab06c605a410593ec9813046c522c62f052d28fe51f8bf501c2302251fc0e301ba31ba4e7c9cf148a28fc2548a4e948b12942508a44939f271c4e2849f139d4bfe6ac807719ed2bf657e8b03a62e01f497f4afd9aa63dbc0388de695f700c403143d787a60f5c6b349aba7020b5c14b862f0c6a0a241998157029605444d5820b03ca084c0c691990236199c0b49159008206d49fa8041036a018c42093ef136642ac12d8afb15fa11145814841836a21042ac93e8a7eb0e3421953ef8afa188a4d5c33305ae0a5c318862f256219c40b482891356005c94f534983fe4d224d5c14b02a20b5c14b83330c5e046c31892b1135603229f6c2d7052e19c49b6519da72a48449074b79879250622b0c3830a8e10a42b0823916f1207e1e38455103e134c8ce53e59952202492e53e387a20dfa233c5a70426202c0b485dd0bbe14e4298929b0d4e44bc325846707814f7e347904d0cc217629a9c401004e093401f80411d46025c9a9538fa0f6180a93bc237271947460c68a18943f084450f83b300ad1aa635486f0a38b153c6f45039803e038c90c4f27834e0942775d2631b7120be2a78df48f0b1e1411347e9880240e23b4c48b0da907be2d381ee89bb148c28e8fb881f34b7c8e8903c8013137422b80f907d620bc8e287e900121da25aeceeb1e052c7e58f82f116b912e625c924e9dd33ba47758f2689030f3420c92770901445e1e7903d04821ecc1d491168483008412053738c6219042a04b05960a017c540532d812a12ec09349b193620a02572c3d315c92aae9968aa90ace2aaa996c56d0ad62f5a775d32d1dd6147c782532d8a36147477150ed8b06428a587c1771cc5171e36285c70d9a4e3a584c111022e3ca2572c45321da506a56ec6bd20c92b6e1e7817a94330b549b94a0b866e053c0954a05940a0be41898311143128165058a05062e2c3a505c30105fe282a535c31306022c22534c49b09cd299e5338adb14d212a45724a6795ba299c24f8a6a95bb12842528adca62b0bcc1868305161d2d969968b65262a2da294cc3c525312dc621c8b70a65b1b6c9964b618e0a2d821c0c3d1070148761ec921ca56b0dcc9f1525d879248e264fc3c9193d302e1e38c0a9e73) (ReplayFast.packedGroup 6 0x11dc16b80df006e0acc1b286fb06c6052c0ab819f018603f42228e7104be096c55f8b4315ea482c3949441035e2cfc5a48b410ada4dfc1988297104218d43fd883500b6152c9b38383095210dc59d40fd888a29c2063c0ed06060b5c06f803705660d9437d836302ae067c0638bd1154e0b3c16b9341052e05c43388bc70ada4dfc414877d037d031e07b82d701be00dc15983630296031c2228a84818f03b407b80b30186037c16b803705660d8c0a5815102ae4e0424984732682031c69490551da600bc76f40c788e6031c065800f076e0ec40328055250d03de07682d701be00dc15983650df60d8c0a5815701864e0407b8ba9176a2cdc53b8a9f05fe2b649058baf26fe208441a9363176e1ca45d940f785ae037c01b82b306c6055c9c080ed018603dc1818b3081ef03b4061938101ee0c0c59a40f781da0b5c06f803705660d941b1814b02ae0aec0619381051203dc07e856d22b20a5c31a8671135e2eb4394805a81fb193c37d814b26fa208441a830314de03f43948b3902f71294198936681fb0c0c59940f786062a22076c2d701be00dc15983650df60d8c0a8814b02ae030c9c080ed13f205ec07b8a0f138628cc51c89d50c9e4df4410883526c628f43948a3681ef0b5c06f803705660d8c0a8815702f627e407683650296067c06180fd0e5203da07ec6fb2702152435989c1025e0a1c34e824f138e292c52789d7065219dc167937d10421e7c41a879501fa1b82127c69d050e1acc4e0938109260b5c2388445139a29944ef8679094a4d8c41c883b107a1fd43ff87ef0d7e10e427b89cf1482482c51589cb0a1e3f2c4d98433080e103412784c90a3201541ff8afc93670e0c1c691d914b5143e7c7823900ee20c470e417b93f20b5c06f803705660d8c0a8815706ca4e044d98735146e03de52e8445149103b62b2935f0b820b5c06f803705660d8c0a8814b02ae4e044ec944115f6424c9fe849313c627244e2403782f615949af817b201a03dc0768ddf25ce037c287856505ae078401b803b030621d400d450fa12605ec80680f701da4b9c6048337056e3af406f93810512143c66b84930b824ff44e9803900c6278c4e489d113c226fc4ea870908e2017c09b8e2521ce371a4e4c56d14aa27f44e48a3508e2017c4ed49e39472298c500945b13be11c44edc25b1bd927664ec93ef14a527664f189d90ace276a4f1c56b0ada2942319c3b52689143e0bd900d01ee03b49738ebd05ae18cc338850f279918ce973900d01ee03b40bd8a9514b2159460483371d7a4fb416b829720ae18cc2ae855f07f20e3430383bf099a02bc0ab835909ce4ff2287c5650322296483e850f0aba511484042298f0e08a20bdd09302f5272e51a8a53088a291a4e2c44513a926ce4d98a3a82f727e480680f701da4e044e2849325ce302419b8ebd27da037c06182d7015e0d640bd49c5938a403407b80ed25ce302419b8ebd27da037c061815719ae0da437d873d13fe0b5c9c0831d2416297c4e58a131392295c51a8a531382278c4ec803b144d272e18e8a5f0cae297450a89cb14c2278c4ee803b1451278e34e82870cee0684167937d10421e7c41a879526ce03f607e82e8938b403407b80ed25ce3af406f80c313c6145c4e289eb19ae176c52f89f10b6e45bc24249eba70227ac2498a1113da11c44fd844513de27ca4fdc5b703de3e4a4f6c44513de298a4e2c0c31d7a4b9c80680f701da271412b938101864b9c80680f701da037c4f589f9139e11144f68cd713e127e616b89f78cce0a5a4f7d16f26b9278e80680f701da4b9c75e80c305ae27bc8b793cc939f285c531830113e527164fb8a030602278a4e0c6530cb2298a076c15101d903de80780f687870b3c0d081be81ef03dc1ed90f081ef4ef49738c09066e3af49f680df01864e0416b80f706d2055c0a8920302f715241e1817b1367298c2228a4c82f7480c4d98a4f13f6292c37e8a251cf60c0412d89ed149205ec4eb49b3888a11c44e68a6528b61bfc2528e2527a23ff21e1ca3313f228ec51e86ff1cf6288c4f5825b146e27540bdc18d0b2e078207bd00d1bbe4b9c6048337056e3af406f828921ce03bca2a919f01ee219c9c089c305ae270401d913105324d74a068635139a46bc21d8ab9138903de806828918120adc87380ef1d7a467c9c092e701be48c40bd89f914060f0c4d989cf00ea03dc76549cfa7ea106477649b380e601dc9fa84191df90f0e63789cf083237349fa417ba7da4b9c806828918120adc87380ef28aa48c406180df1d7a0cdc6ef919f2702015402983ad07860ebc1d883b303ea26cc0db80370076063400d816500be28b463789cf144605ec20c8dcd80fe37b20bdcdbf02f637324e7ce170d7a38424d9c0ef233e4e0416b821103e60a649ae90250c6a503402f83971572133428189cf1366096c6f74c6f9c021af46fd4a4394c6290c21d8a3a942328446378a4ca8ab159416b900d0512302415b90e701de4b9c19b8ebd01be467c9af9455279a0784918946113fa27244ec825b00be3692a30c565135a516c2b689d100be26faa2dc9cd00be2802a2ac28918120adc8738211201a03bc02951318072006c0c38052a1e344c49a0500d98120cdc06182d721e20efc80680caa81b5034a13d42700e601dc78954279c2a01fc6e5541389ae134c778540d9dee)) (q (ReplayFast.packedGroup 6 0x2541a2901694b3296456386fd15892966382870115dd295e5798ac90e162bc252ac4e527cd27e6108816913f23202529c013218d29461b191232189293e1de8019149b0ccc525c33503e5291e10a90da9487004c0204a4183ca1ac251ec6c10d8e44ba51dc333208528d61a689388b730ea42dc4a3382da090c8d94a2d8cda0a5a515c6a3221528a60d285e91025289e19b812a944b068412c81ba9447114c1f89288944346a411b927701ca06b497d4a1b84d6019a07ec1d101fa285e81280450b82065250ac1dd142708347344a118daa1af45d74a0f81921f12504d29b0bbd280e1d6860a94031c9437949ffa17a37024fecc1d27f631a24fdc2db0fdd27e68f3819a93ef3a8c09349f389ca27be1e392d693db145c64049eb8a2e47b24f1c619242527862e180ae93bb0f2c20c92dd0f6641044ee807d1dea038c8d249df805e030a4eec3cb09ca106406c807d1d6e496406140d9803e036422a92d093b70124a2349d993ba098c51049d786661cdc1b349d585be1a424e9c2df0e7a49322fdc3410bf50b6633382d88147028c5dd49d18d5242542ef49cf8d7a327a02cc5a7042a01642ef49cd87520e7c268841908f1179e21483a9073e0e9426c89cd0fd612ac2f392fd24f60e1a4e6c39f0faa4bf24e1c9c3005600a494e49c3807e01040e6901c8c8f0fa41f38cfe8c7f0d848c2428d890e106a030cc3f051a0a2c030820d139d018661f90ef1886335405d80610046270a030c63f187e31448778c0f03ba274466a8c05188600043238637051215045fb852300c22c840b98aa88c7f274461f90ef19aa310c2f280bb0002191c31b85650a36274c29f863f17ae151c4ea89cd18c230024e6ccd5004627324eacc2f186e2faa4e8c9d118ad274e61f90f503a23e724e8cc8f187d27360368c6a93872fcc635806d185d1f0e2a287c28c93053c0324001938619244e6800103ea274464c4649800207d45fc8649138600040fa8cd503f630e40178c8293a300bc61c4649800207d476081d70c9227368b380008c93270c00081f50c92188a4e1d0ef0002270c0fa828d0516273a4e1c0011386273466a49cfa67249524e6c209040a2fda4e1c00103ea438a1f0cc1f198d00061f080bb00010ac62b48b0e800300041f082b1180a083400082b1180a0a3414591648563000461783e121de33541f0806d18d6008c65a40619712307a000c00100c2307c1588b8924910ac600083e10562314464142b180c2307c2d085b307922fcc1f080231386187c5d58c1280030f8460f83c900c24414000861f05622e245d58c948563307c1e48bab198900066308c4f183e2e7492e8809101a1ee48288001267e32c481e8c8680c3018466c8c1f0b662fcc1f08253056231446488c371822417467186bd20ca33024e5c4d7275d271e37e893a938b1e04415937c8003309c0008c2a910f173c37e8938910b151c4a243e1988e018461f83e117e601f482e8bee87c3315c1f089c5110a01f45f74885983e168462585b307922fcc32286370d7a384c36b8809110a036c61e935700ee305a442cc1f110a221c65492f5187a11449ed49c5983e312c1e48bf300fa2fbc0728c3d0096115435e929306e2310a324cc651871018603086489387303c323863717fa14ec87c802117ee0744a0b42b181760ac23b0d319138e01f43b0406180c218444e1406180c2191c31b82af055a0a8c630855f0c9216cc10d83dd0c1e415460f80570d220d940f08c8b1942337466885cd069a06e45498a8f0ace2a42324c649188e01dc6328c168ec3464465a4649991e192403086288c93185c61f42b1a3223262030c60d0c2618542a7806103ae505c2c3858905624fac8b642b183ae191431b86d122920ac45f98c6b194201cc61742b1a2921d8402282a3055a0d9432482b1051241748d18433241a2dac0a6815323023b7c5218a1b061228223b0cc27196a01dc64c40618c26183430a89c500c246440138fd9248643949a380cf828a0152030c54f00c2305c03b8c4680c33354146828b1cf6308c64e8c7d194201241f4802517e60f2482e8ca50d6e13ac06783a9220e08844e580610ec21ebc81e8c9893972fcc1f480f52302316c06d89c9a5aa11f2067c3730b7e20249c3879b194e11540678c5a938f46445fe49c58c2a270e632916c881b13041a280a10dea190c21b40f7881a03da4e0cef528263bca4dfc07519dd26ce05d869d06d514b64d98d050a5a36824d9c9b319d201d468749b38a5a01ec6d549af8d6244ba41ed1db0a8120e61d785df0a811fd670d8d0100f637423f7c33504e20daa3cac1a303811afe07a8ce0881b1034631807d18d91a7619b833519c1152e03e8fb081fb074407e454982ea398a287c02f260913de79d922b1e5d124e28e8f74881b01e403d8ca2880f3064a0d424f80f6370a0d7c07519d903f61c2804081ef2fd45fd807f180d03b66998d7b00ea33da06fcd111d2a01f473840c7875e0ef42f040c380f601f40388dc080b7055c39f836a806f00dc02d81c72681016e84982d713ee0b5c06f803705660d8c0a881572702124c06180f7018e016c5a3844516a1016e07682d701be00dc159836506c6052c0ab80c308ee03f45a28a8d1ce2096c5a58af70e5206bc14b84390c6a2cf402d900a81fb03b416b80df006e0acc1b18157018603f42228a8a81fb) (q (ReplayFast.packedGroup 6 0x30ae00c8819213e0652613c56b117d308e1de83af0bbe09a45fe4691877a0ebc84e86910cc6176260ecbcb0c220dd460bc399128d304e0388e02981f303c4c84c1191621c2c4604c0f931e1c2c4994c0980e237fa600c92912921c2c4a54bcb8c36291c1de83bb076a2f2c15582b70cfe1a048098cc31332265436e87030e0a32e44bb89352202053c1b34bfd932e2654385893497ef004c1da826900cd2fae5f589769797186c1de83af179648225f7c3bb002e051492f4beb932e1c244ca4bcb84a601845e54bd793321c144ca4bd5920a1c1c4884bcb97960ef400c820f03e12f2e30d83af06ee1a9c8508f2c977b266438089969777252421f893e96ff004c01f44cd87760ed49ad84cc96f700f402f860911412dae0d48562948f291c5b58b7f16f52ede33681989437004c1da8a1a96ff2dfc3fa80bb1cf601fc03e8d3c96ff01c403a8d3c96f7291c5b58d851e3201e40368e7b01761fd2523c3af00ae08345bd8a4716d63c645bf8e7b005e01cc70d4ba984360da25cec8fd05fa244a5cdc48908392dfe7da8b7b96f62dfa180c30105e60bdc4704301919a0c0449c4b979722233417c88fc97230bcc17888c8970f214c179884c96f7291c1298b6b00fe3c2401780771b412dae5b58b7b170e35c25bdcb7b1cf62dac05d8e0500e23ed25b5cb7b1cf60ebc92a8375172e35e45b58d9b1d3e0f145bd8e7b0032004c9f480bb03a234046a880250a3e474c8e78b911b3a14f44c2827522652e5e5b58e9f16f639ec0098375003e2e5c9f480bb177a06dc0e88071078a38cc7078c5f1bc92e5e5b58b7b00c239ec00990f727460ed41de861120260de4009837527d247548518b969733099c3024b9196f639ec5b58d9b06ea35e43d687b9173236743088b9097334cfc5cc4b9196f639ec5c88b99817634025c8c7ad0f720dd46bc8c1516d6366c5bd80611cf60ef400983b5267e0e2c6ce85450c0a4fa48ea8b9096d72dec73d8565173230645b5821b1a352dae5cd905d16d62e6c82e8b7b1cf61b541d78a9d00aa4174009916b03ba107414a803d12ba24040a8830912552e6e5cc856516f639ec60c8d1a97332dec7218e7a972f18145c8c26719192e3e2b291c68d8b0eec31886c4970f2dec5bfce7b075e49525bdce9f1d162dec82e8ea909ca2dfc03b92211b6d2dfe20c8501083a25425bdcd1b00fa3a7a5bcc9511572256a5bac01326a12ae61bb8375089610fc42b8ab9129d2db6334853a96d710647544b5187a22dea5a5c43b089221625a4c87312260c0c49c4b45805a399a076cd7b1a6603b403f80bb1ab12d0697092fc967f08147314b3d88be411259dc2ed10151b161ec86430d8a46b2147c28f010e4c9a59cc3cd08a613547584b3787ca517259acea909be3a82599d0a71d012cc61e68eb08d271a4c06e80e11a212cbe54a907d0c012c6639889d495f313945b6444d889a37c257ac53f043214ea0d9c02d0366157a569c5a70bb12afe86187dd079213ac35b8f5523412a5e2e7872d0da90fb61f6917c8bf70b842fd4a878d42198438c86d094eb12348e14a2f85b609e485f49a98e6a0b4c3c1c271283d1a4e9fb8d048b871a9c36b440b9de6139477843c391ee1c2c47a43218e3641a2166c1d5008a409416b819484b350fc0e1408580520212113c2cf058e2a1a0d8c099012a13320c3c2cd037e4a441624133866a09b41b5412985be1a4a091c13700be3712057c0af056a0d9a05ec40b16a62e6405e8b9b024628bc17a8307165e2c64353866d172e1ccc094412397322d4c20580bd1736122c5cb8733211d02f6165870b061e0c2417b8a2f16322cbc0c389a9017a50bc54b40bd817a2e3c3388193053502f6165937f104220ac3c187a903620aa41528abf064209640d08353025e04cc53a80bd0246017411341b1a6fe20ac3d488290efa15b416581e515f20c8412c8a2506a605c4099829914ea18c495441878512253416b9341241650bc0b88187171e2a5c2e1937f0ada20a43be92c107862e4457c833b0361102e5cc8b8715a62e1c2228b7515ea10fc5bf82e10132102c0574b0f891a417a57ac43f16fe010401690b095a7112c4d4440b88162b4c5a98305061a2c645cd82d514592bce1f38b7888172e5c5878b5304ea2bd45c38af317321c3c73d8745088a10fc5ba8b7f0cd6102c20f4af396a6426c5cd8af306122c6257acb5315ea2c6416a818d23a22e6c5988b99242e2dd422489a902a60c3c5174b318e72426257acb5315ea1ccc2e786d509160c1c5174b218ca21a2a587cb5304ba2be41318a9704c22b4c58781e5165d2c3e17882f7163247445cd4af784ba0c841a94af586122e6a579c59526bd2bc616d827306c92bbe0a8912295930b6c1398362958f4dfc414877d03852b161698362957f079457c48499132228c22188488f3b02343ce4aa985a60d920d8c68303620afa553c58907312a5630081b10c0d2a4e9e592968c57150c30b83a68a5706b42af8379003513be2778fd289bb3eec26e8f428a5314a4315852a93cb0bf44f24a5983ea07b252bca5914ad2a4695991f9005d17ee0d385fa951f2f2c5e6870b16b12a2690e861915112a360278af095171be43a24a899fa24a0a542c1b918bd29de28e85ba94e32f4c5ea870b16bd29be30892a494c7190c31886af2359297e15482a5025529760a9936e94b7) (ReplayFast.packedGroup 6 0xebc1bc837706ea2f5c65292ad0bfe0d0c2ee859b254607948e88ca90e1e25dc25b8967087632c614689589953248c653c2f11219329652382550d222f5c6528ca71182165c4a44ca78e0a23142cb894c994b0ef41d785dd191e26525ebc691192a291c2e48bd7192a175412a8533077a0de400c837720de07c2348c69104aa22c449a8ca18b2e24a264fc5cf12690a36335828c992b1a4412a8a47192a26a464ecbfd0b2e300264cc99d0e02266a64ac69104aa291c60888bf1917164c4594c698d22095464588b1077a00640f681f318d2173c45f4c69948e31a475d88bf0c1a4bba648c67f077a0ebc1bc83b50d4e3fa491e4c8b84aa0ef41bc8019076a3cf40f98c8b0cfe16542c789a923ee1a9c91e4c8b877a00640f981ed0d2209545238c8b110e3aec977860d1269221e49b893b110e24d2645c255077a00640f68a471916323c4ce89950e02173c4cd4c8f8e161c144cf85cf1331322e1de801903e60ed475d92ef0c1a1814641c585128d30261a29068946b291c49c89370dfa1c2449d89e9125d26a61de83af0b2a163c2ec48c780be379a3d0c34d069e3bb2348c26f077a006434882db18111a46137885d00261e8212ac69104aa04cc1378f75148e0d3445f82db12691a46099826f1eea291c34888c70b9e1724641834d1199231e34888c7018e26a484f8c369353291c099826f1eea09544d48c1105aa28d447e83131199294e21d892a946b1c2c13088de935324e413088e0918f1a44099826f1eea291c51a82550d22231c1718a471352293c49b8709125d293e385870d12f126a6523869104aa173446382e305aa04cc1378f7506f20ddc1a686bb126e23f47dc86fd062a0bf449d88731226122433a906e918f04cc1378f75149e291a348ca5304ab0954099826f1eea291c348834d1352173c2e48c831152233446c8c391646408c7e488c70bd2238a641c133197632f41da83af06f20ef47f4826f1eea00640fb8e630336202c637c6a7210926a6523813304de3dd41a689a91269315e21d892c9813507c42083648d23291c604869113522ff2604cc0918ae17f4099826f1eea3ebc6378c7d802649ba62bc13318ae30247d7825504de3dd465d8cbd0c664c0c63e943700fe3c0a63ecf7518df01dc6ff4c57826609bc7ba8a471352293e1a688b0935309bc42eca4f06c9210619981f284ab1514099826f1eea291c645834d18f904ce13785650266315c42e88410b9e17244d4837900320dd44c7898711be156c85185f91182065c47a817504aa3cba4d4cc57108217242e780010266159413783bd075e0de400c83b506ea31bc2b689a90d021a847f490850336320c646c5f70ab5320e1d78a0d11b126a62e485cf148e320c3828c7d191622f44d486330c4d26a616d80191352066c9814c8b86f20dd42af8c87854e413a641c37906ea264c85188c498fb0de41ba8933214622c2637c5c9148e0de41ba897f0ab6157c2fb82a70566262c1b287051261210662b83750aca0de4099885d18de31f42ad85f90abe06dc00c8013108131f61ba898f0ada25fc553894498df217462b81330aca291c6378689131d31be1bc83750ab60de41ba90a30bee230446186fd118921762b2837906ea21742af82a70d2d31a64618701118921762b2881918ae04cc484885d0b9e198446c8b19060a24ca42ec5650266291c4c8885d13261c04552893290bb04cc4c8856504de21749ac893290bb291c1bb83750e1a25c454d938b10ba255421e896518cb12dc2174c578aca04cc1bc8375131a157c153869118ad318e0ab803c98b7063c0f04c27984e2652099c1330aca0ef41d793df18b5317e2b488be98b704cc62bc9950d12291a628c6810d4244ba4fdc9370ace24c2099c1330aca0dd44fd8399185d30f64a5830911fd30e659190230c6530be617894293f74ddc4fd4a5780ee369a4fdc1330aca0dd44fd8569187127ee2b280131176159c9a788c0826715941378a47075e004c1da85cd0b9204cc61b805713f6230c46086fd118a189c57e85fd00cd27ee2b28375073215ac4a4413394ae30f484f85c90b9a09bc00983b520aa314400085fd026607546a98c9b1ede2bf403d921f1dd904ce5238013076a04cc4cd88df133a2c0c13086ff00ca24dc4bc814f13f504ce5238013076a075462b88e1133e2c0c130870300ca24e44bd814f0265315e5238013076a1bf4385870912fa24ec58186490265295e1378c3d213e17242e68545148e0ef41d783b518ae182c5918a57141b015c5068d5303ee350262bc3af00260ed42fe805718a3019c57e4c439292252c37e894c987b1594604c26f0c4d2f2e1e188e688cf0dd47bc85471ed909be00c8467179609bc8fe4bcb88ce30242e485cd1796291c61b8c3d0602310c62788cd0e162382627c37906ee31444928939060a1c144878c4f133d31461bc837706260c3437e88fd122624ec627c67120dd310e62188de982330444614c4393360c3449b4c3d803209c48fe4c3786f2006495f8c1d8cc614fa604c37517960de460e855b181230dc1cc894498133ebc00c821b1ad638fc6044c37877a0ebc61b820f0bc130de5e58467077a00641ba85cf03da09bc61b8c398732250a61bc3750ad20e644594c2f8ace2522233c25300c20ebc5e58c1d041e323461783b508cd30be1ba83790ab632cc65e94091985)))) (q (q (ReplayFast.packedGroup 6 0x323616c8873148e0eec00b8535191a220c387870510f6222c440868120321a8400080c9225e3aec336887105e221ba646c2d910e614d408e8a47191a21ec3838a871115323616c88730a6a48dc423848710ee0eec1d7837706ea324c1548433087a21e229aca4707760ebc1bb8889092e1c2c44185298cca107a190c11d148e1b54a25888885b30c8429482d9029e055409480170776032429a8ebb002e0eec06483af00aa22044508921016634846dd82ff00de017c46e8ec704d223ca29ac52905b2055c190811d06ee0dd429a86d509f6121c217895910be31f621e89668a6b14a416c8321023a291c29a8155075e0eec24b89d318c726544cc86fd132d0b6629482d9028e0eec1da8c7d18c613241908977114226642528e8298fb0c8416c811d148e2fac36a848d12ee2654222895898c7047454382df075e0c8452383bb249a123c29a4c5f8e06265216cc3bb05b204741d786d509221d9e335863b86ee107a16cc321148e2fac16c8881132e0c544854529877a006429481ed06d2004c13683350c7514a61b485290aca2fdc1068766976f00643348bb6989f004c01e4b7b803244ca599c3bd076a2c0e19a913a955713342844a0d875e01523fcc33503d90c86190874f064214a43fc836893ab17f431247f98aca004c1da827100ce1d9e203940e8e9f0ebc02b860d84ee0da2190c60d06420b7c13b885c8c1b0ef400c860d0642006416f83bd283e07b2190c74f21b60474523876718fa04a413883351646507c16993cf0b8e237c46a8703064217f447147678e9e0ef400c860d0ecd0c86381870911c60c8447047678e9e436c57e474f823a1d3c36a82770c4a1fe463e905d03ca1d9a3fcc277023a1d3c36a905d15f91d3e13b8529023a291c1de83af003218943a781330672408c2fe8aa90ff2271e02a80e5110f3aec0f947f9877a0de400c8377043e447c0f9853720dd1d3e1d781550252015457e46c5897641ea32ec3bd003207c22e3d323264114a61de80190a52171c324c2770c1b09c40f645dd86f20dd464645c7823a18a4294c5290b8e08342ee45298b8e17745fb826904e60474523860d0a52265c35c8d6d1c0201c47d84529877a0de41da83750a5226342ad86070d422a1c3688669052518362e385dd04d223cc5fb827300262dec6ff45dd8b8e04741de83af06f200641ba805711ba44cc0f6855b04da26342948fc7041235aa2e3c3690b8e0dd40098afd18fa2c8c9f4454b8a9635b22e3c11d148e417436a8535a896265a294cc5f184e261433189d4853b26142db899685272aac4c242559666342a08ec11d04aa09be0db822380260dd49f4417582a200f2099c13302ea25f437e897a82eb1c0c384899e8267266c4ce86ff12f104a600983b50c9104761378175190e0474094860d00020ef400c82230b9a04cc14983bd07760ddc15b833906661ac4850429384a207b2099c12904de05d46438369000204cc63e4223823a0ef41d785e1196608541118c7d1605088e094826f02ea321c1b4800102670cd4a0f82a90556004ca28411d8252183400081750bba09540db826f148e0ef41dd83af0032004c1da86b30b9e1724111937508da32147a08f490b8e321c7a184eb188a1f5c3f387130dba3d140f6929b066a0474128412982ea0ef41d781330bb214cc09483bd075e04cc2ec853302ea09bc523837717d60a74294829321420adc1b2452982ea09540db826f00260ab4631836a8a4b11244ac429d82ea09bc15582a3225e0a4e5238beb07760ebc00b8369216a053c06480550d8a1f14440413384aa06dc13783af0266088c50688dc826705d49b8826f02ea321c12a81b70baa04cc2d98379076a0dd42cd829d0ac649a419a941f15520b04485898502ee197429487f90e9e0a4a14ec255036e17540ba826f06722aa429a89851216070e0bb8e5a8327097c4664175832617744668255036e070c1118935148e0ef400c81f1053a24c40ba8e5a853b0de41bb85870b9214cc49b893920de271a111c0192739070e2ee82551966064c4668935036e04cc52383bd003207dc73192bf032e07c449b85c905ce313a0c9c223053a064c9ae8cbb0bba291c49c89370e1224bc3278255059e19dc0e18931110e2ff409985b303ca327c1a185fd122624cc37b8a35050e068c28684b71126149449683290fee02441504cbb8bba32cc65d8254832717746598255032632ee12d88e68327088c0c983bd053a0ebc2ec8c9f0bba088c0c9893104aa04cc0b885b30a5224cc3fc8781240624dc16792c0993f0de41ba85f917bd0a762ee8c9e8447177464f85dd11fa09540db8a47077a0ebc00c8223033214d42e693df17f9088e2ee893904aa0b0c65981330b660ef41d781c3126217640bb8e630a52183417e87f91e92244c3c081e5037e088c47341c384aa06dc5238379002617345fe86630aea010e9cd858d008506f60e1829d037911b6236817302ea241a659c26f1cd532964948c950b1a2ff264ac5890b0e3002648cc91133e1c1c4bd4c918e1a1c044be4c8f8e1a1c3c4cd4a4f949e266c387897a98d30d347ba4bd797ae237c2e7899497af1c1464788e28d2310ec4b045dd84de291c1a68e6a8a6b006429a819885c722e438388bf255a231212acc9504aa1a44819920305460b8c4568c9105e222ba12ac691192a31a412a8a47077a) (ReplayFast.packedGroup 6 0x291c0698a4f05de0bec75d8043148e034c188870b03a50c4617a892485f70eec00b80cd0d8a0322177cc990e161c144cf40d38086034408e8a470776005c19080d3051219b409580cd18a20bbc3828e1305f609549de848710ca11244af42fb81a22832177c2890cda314416c811d148e24ec381892f0daa434c2438853089224aa06ec66b06ee106a069c2d90a0a23f4069841d1256112421d885326b624b2069ca4705b2010c63480d1075e1e8449d8703125e121c495831105f6233448981e50d4e034c1778e4901ba015468542ef802e0eec064837706ea053408384331695034e00983b51c760bbc069889300d639246d384fb01fe3a0a634c00112691e86350868101a20eec1d78017225e19ac248901901920bec75d89128a0b291c1bb87050a0a1916335841e8a0b323402180d1148e0eec1d78491069e0c1c17a8e49122223ec27d907a8643010c16c893706420f0e183890c8643010c16c8937023a04ac0e9c2f5124504ae33690d480870b6452383bd075e0064190812b191e19140218505078631a4245848d1c261a043508c9512f2389400092ad225e2edc0e987a0992b291c16c83210256323c32280430a0a0f0c634848b1c261a84340870f12ee00048978bb70b2e2502634c01917fa327464a8198878714140218c8f023a0de4634853b0cd20f0c486830913350f0e08e8a4700860b6463483790a7619a45fe8e87191e293c82d85170c8a0dd43858705078625744cf81f5031e17742dd8c11198e303c404856b0f723e9c6ff843b156531a628280430c8a323c095832105b2047452380190332066c7338dcd0e1e0de41ba90a3091634a44bb897104ea159c6344e678a0a191400c819b0332010c647812b0642291c1de83af1cce122c2468e1312f21a84712939904ea1e863d0928f110d399e322850500320664021819b05b204745238dcd97fa09d43144505823a291c74386b90a0922961bc93aa8a0b291c021811d064204ac6478ca51b9a191428288a504161e826e6c11d148e010c190812b191e32947438645032206341e1870b130e16dc46f40438c8a047400c8dcd0086390e8708e0f86f2198c2c3853a8087323c0958321023a291c021848b150e1b42021c645191e480c6e880429b9b4ddc6e64ca5948e122c336908b1c25191632293412656313a322c11d148e19147078e87194a1ae44cd4ca58c8a329428b8e0f064204ac5238c8f149e122433a837906ee1c2c382890f133e41bc17889249c1f1914647812b0642291c2458e0f1c6725dc712c70f1329383e5238c8f0c8a0c84095848b091a329408e8e1b0e1e2434712817702f2383c46f8275043e03ac3d04e259c260ebc1a782f11dc6248c9478eba9c3725444bc84490876216c9ad89609c2f0cfc0f94e139c2625f438289789c271c3c383899c9c1f22e438788c099c722e438388c48da3266438389768c8b338c33083210256122c647811d148e383c32286d09c1f198433f912f150e1a9c5ea82f112363796383892699c7338c4a58cd1132d338e6478ce31ba206dc0098cd100813746184890a99c7338c45f8dcd8bea251a671d377197b33444594ca5991e04ac19082d9023a291c5398ca519c632f466c898499c72ff46088ce313121c2c4c34ce38b1614f2539c3790916338c5398d2992de1c3c4c34ce3997a25bc3838a87131532966478a47194a26243858985130e33664a18cd186ea33062c98398994b06dc16c811d148e004c65e8bfd266e0102647c2d9023a291c1bc8cc1191e150429e86691949323e095832105b23344647893909161234497892b19c622c484d8cd899c70b6449882d9064204ac6478939091a24ac245892f19b2330416c8c8f12720c84095848b125e338c47e817719a204741de80190cc21b443538913172e07cc135821f1e5e03ac771807f1e81338e16c811d148e19b49ae86d1126e1a84381893a99a30b6449a4cc185b204745238cc118ca24e2660ccc102560c8416c848b091a24bc495893505b200646688445126e41dc80d4cd185b2334466cc445126d33462c98928998304ac19082d9023a291c1bc8cc1091619a4368892f0a761a8449d8703126a161c49b4cc185b232ee49c8c8f823a291c632c6b91d0d04ae09582d91976323449c49d5918e24b2095ca47023a512c09548c786ee0dd463241c3997a23744c285b71d0d04ae64681c302560c82452cc8f12f6054c66088628787291c4cd8705133e0b645fe83bd00320f0a282ca4713361c144cf82d906f200641bb8197032a19c48378301124904ae523899b0e0a267c16c8bfd077a006409583c383da0ef400c93990d5a07c2095ca4713361c144cf8c8f12f60b645fe8013076a04ac13a83c3068617f40d389e900ca09421e1ca4705b22ff4095827513361c144cf8c8f12f6004c1da83c30a0a052403388a504ba231a282ccc71966229425d85048257291c4cd8705133e323c4bd82d917fa0474660886302a6331c4ea83c3196622941a28095097604aa4eac26b13a9331e00983b500ca019c2fe89e89983029c62741c3991a010c9ae80431982243c08e8cbd1312070c4614cc58b26265a661c665083532f61bc8cbc808704741bc80131986427c33180430a75330e00c9203033233062fa894a997b198c2a04c8d823a1b52190cc8d064132ee08e944b148d32ce09a805f1b41)) (q (ReplayFast.packedGroup 6 0xce40a3806517b217f46438250845b19dc0c3814f02aa055c433888b110221c442383290a6a103414382d1011a17942fb886d10fe017c0d2879d045a200c12b825b257221ac434887d0b1617340c7853c8583061c1dd80170af60b040a7815501923aec44542c18cee291c0998beb120a21ec356925b050a0b1c0a88147273217dc42d889b187223bc4b8808d1172017c19681a504b61e12094ca4703621c240c380d10ae60ccc094813306422872094c677029e055c16081e502ae19dc0a782c1062e034409483af00aa103446e804f26110c5e18b88e28af70ccc55442c181a2005c1dd80c9077a00640f6833315520d945788ebb0582231448888a710ca23e40d0825b050a023402f832d0f0915ce0c38303124e0ce4554831511f514d60ab801326f1103619c812902ae004c2fe8251034e00f2190c3750296103442d844312c106c60c3808f126e267419c81b105a60d94047893703620b4c1448187133a0ce43408a47064205540a88beb04f2466a190c08f126e061c4ce8a47110612e45f582fb1d760c0c49141b1811e24dc523890d036215cc0aa8beb04ee0c4c46f41b1948e023c49b8187133a24342bd8beb002606c4811803c8363023c49b8187133a0ce440d4187811e291c36d81870266318c0d886fd126e0c8448685350af705542b9c315110514d61b484b9877a00643244321830e023c52381b10dfa24dc36d8c6302660ef400c82d306421fbc51d81f286430b4c52386fd077a00640aa88830606248c199864906c906c652381870db604cc047893913360c8425c895d0362112443141b187760ed40ab803703621422282c3bd07760adc19989ae89730c84191c37710390c860c38a470db6318c19083230b2e310a191ca47030e1b6c0908c428643088c46181871336243c32a82c7011e24e452386db18c61594190898902ee310c2be89910a1a4b043bb87790ff61fb451488110a4e23dc2f285b304e21892190c187148e1b6c63185891885061e52382ef06420c8c1878959240612e4487865f154a367c2b28187129512e6523832106460c3c4ac865905de2a946cf8565128e061e2fa8581148e265c33c869b1216261445f898d050a05dc28681a3030e4d6c4b384090ea21fcc35c8526830f242c0c3885e8647265c37f897686430bbc864894b0a0a336417790c906420c3c49e4321948e1bfc17782df0cf20ddc1ba8941154a15942bd8595128a22cc0d1920311fe0a141618177064224fc219935b0972022c42a8895058a0cc43c6432182ee0b0c0d18a470dfe25041908781087a06ec42a825319ad0c864018a290f0623a2177c08f126a0ac66688928811f291c04786db0e020bbc5de8cd11295023e1a38a47011e267c1588bfd13360c844c483230aca159c2ee8c0e8647023c4cf8a470562293c1a3899b05960c844c48c01118e25ac5fe837706ea14d42fe83231796200c3c0843b073225742cb881d1822243c0bb8a248a6b023c4cf8a470562293c4cd88c712d60ddc92d89250876257440e82f1121d0c8e5fe85e50bfa17dc5e58c0f034a204a190c34705620c8419144878ae6177220dcbfd034606846078c9f17950c8e6008a4686430ac4523834717fa0dd455342b1811e0ac428289968563023c1588996861f0ddc29442b1811e0ac42c9894a8563023c4cf830f132220644a585f5121e262400c88c303320ac2187c57b0bb904062c9938a811f291c3868321011e324424393990d5a0bdc48d408f86420c3c080832308361b3c6688c9f129a231c9cc86310d321ab49cd90b9116624f44a18855127e24544a282c903461964047867d08120a1c18f87968837291c331939b0a0a2ef44ac885f118e31f2190c30f0202291c190841b064614d42c38bbd19a225322c3c3bd076a0dd446386c513d2047434c85ab0b0e41fc28286048b570ed45ba8cd10b0216aa2c3c5e5128e22cc49e8943127e24542fb865908120a1c3fe89448a6b17d44a6811d0c6242e44a3441b948e1c3420d43218202291c38683210837324424393770a6a106c4b785058a0a161a29aca47090e164c4a0441b8a2e22e400c88190bba066448282b112e10c86190870a86470ddc33283230a6a106a2c3d09f0b0e30da385c1010d9f480c6e84321861e0404668887502023344190806a8a0b1734707432386ee1224661406b80260ed403588e919662252190c10119a2004c978431986f20dd44a290a5116508a618c87888203291c385834700260ed45fe8a4f05de0c84451832305ee248c356907b067e4e6424d84b70de62f2c03589690bca17dc0488c0f034a2d5c0588cb3025e04043b8825d04510c8652382ef149e1c2c36282f712450b661a2814d265904761a2938481a719cc2104043948e047402180d101a61b3c5068b4b1d0e0b64646899e85b3291c50682d900860c84380850485b3010c06880d3141a2d2c16c811d148e512c49c4c8d8d6e3a02632c6d11269283664680d30cc219fc02180d107760ebc00b8c9300aa0a8c89786a7019a1e8671d80d71a151b3e16c86cf0f4232ea367c0d30086034408e83bb075e19843508c510d9e0a8c64947a1941a1e825a5c3bb075e0ddc2948496941b0c3c02147a180860c84282c307121d121e4cb870d12ed0c8690180d283a7384c75c40d385b2074c52380d312720474632431180e2354a0e9c04301a2) (q (ReplayFast.packedGroup 6 0x1a6c19884a918b220822a4c3090a6b0bdc47d45058116016c111861f0502121c2b286fb04a60de41ba85050e8617fc49a8995131a0b24327937d03464242282c2530116016c111861f05060a0428287230cfe01841bc83770d1a192c1de83bb148114161bc808b00b6088c34683770c3e1d1c837853506f2022c02d82230d1a0ddc837891300260bf428288fc8a6b016c346801305ee0c2447d8505a6ba434c8a144878446022c02d861f117d0c9e456830911610a1e22980fb216508f67d580711bf5046e1bc8c1c818f083c29e408b86f20dd4461811b131208f4143808b1cc615a44c889970ab6185c063408b850e046c4c4808b1336230c0bb935f121d0a1e045899b198a290a11ed1830237022c4cd83bd075e0de4331811b047a2bd429d924b185508f608d808b1336004c2c6901e8237022c4cd866306f2004c29f858d0081022e46185050116046c47b81a1132e1bec129837906ea185c30e861f265e14ec29e89910c9a05c42b5908926f9046e04585050032265c30e826b0c3e22940ca853c81171414343837906ee291c04781871272267c19c808b04e209a45f58c2311c2046c9e78671255e41bc44482ff1249046e1de837926e620e482c866f12d610ec4ae408b811e24e40c3899f06721a0428288c3059e19dc12983790032004c47b80c70342496c37989250c620a1c1938997107a09dc2438171279e06d44c8811b0ad6022c3c9823c8a0b0ef400c85050a6a031c0c3899f24b607ca29ac8c30a0a23dc0d089890ada14d2282c8c30a0a068c4c88c9f132d14164c488c30d0e15b428285358df64dfc414877d059e094c0e045059312230c1bc801906ea023c0c38939133e09c413485ff0b3623840cb854889f300849d244898672141223bc727198d11b62228ab888370b8452d440d878e29521ebc6170c7d0dae3b080608063090c018432d861a29aa194c00118ed0c8e00f93e282f71bfc0bd40938126377a190c3cf07ad0c5e39b87688603198458c405b8d66016a0bec289253d00e601c817c85df0f248c742e5879a4b4216cc3c917550b1e1e990ea85430f3c93840d58766455a05ac0d501690a1627c87a483b30f4c0ec427984163b1212bc213228104ce1e79410820343d48ea40c780b6023c49c80c700b6265a069c37906ea43b2063c27901671854111405b81a6291c12b805b0266040416c80d30202291c12b805b17d604cc5178c4e80b7034c08080b3058e0b7428480c704ee42fc02d83370999031e05980d302020b1c16e828506ea0e643a7856513662a9c0c38043018e0a8416cc33915790a864c588e30b6e0a8498242c781660a140098375268e0e62059c2c7030e2664177885f118e259c08082e5087625645cd82fb05b222844408379076a0dd405d81311b4238d402f80b311e624842ff8eb524b50bbe16381871332231ca1842e581a6061c4cc833902020dac16e844310bd0b1e12b89948583004c1da82dd192d0a8660c8cfc850b251c12b80d30202291c5218a2f1885095e06982df0202061c1b383390666480c48882fd124d08b623688bb115a05e445441b192b2111c42f41298342068c47840d385de291c0478101126e1c244978509011e291c49b8709125e034c47e82c7050a061c49d84b7097624b444981b10252244a0d8c091011e24dc33b8a4717fa061c49d837906ee1ab4837925b273217942fb8bcb181e0cb40d282a110024ae421d89310cde24aa094c08f030e24ec52389370e1224bc25b892d02522e6c529412985ce08b208ec32314a5034e1bb8379030e023c49d811d20de480c49b8a470e1224bc069822c823b023c0809203126e291c384892f01a60eec1d786732855034e04781871276034c4958937118e315a069c3770912034a080c08f023a04a40d8892f126a0404117c2e51252164c34b4101926a214c08084471255040608089288363061c047812912760474463892d045e0c3c4958153036108be094808f023a0c3c49581871276231c496804307760ebc00983b510e6125c23b822f153605342b2806500aa36b4688806f183239c2117c92b036310f44294129823a061c09482ad06720ccc28289270cce0bf448841298252047416f836482eb0ddc6614129830e12e44cc8355023a0b7c09485e3140104a61de8b7b04d22ab40c384b913320eec00c8013002e3aec83d925b021a44cc064827302e9047608e8a4702522fac631815505f63aec4408303124104a609484b9023b04a452381b10e1219dc0c3808f06f2004c5fe893b125e08bc42982d104ae244c14382c1146a05241a284bb023a17942fe85f70c2a184487b82fb025a18c45e58c0f0a76022c19381a512620a8440092b88583023c0d88a470e1224bc117885304ae244c5fe812911260b0420d830085830ca4046828705a22ff4129867705421df41608301916209d418042c185a21a240e04257830e023c49d907b096e0b02117ca4703621c24047892f030e24ec0a982fb1d7608b2094ca4703621c240978187011e04a45fe893b125e095c356907b24b61b149cc849b096e17942fb8893179624b4607832d0122069402f81050ee21e1c1174257811e04a452381b10e1224bc116815310a6291c384808f125e061c12b893a8583110c496425788862752116c08f169104a652381b10e12004c1da8129058208b40998beb10f6) (ReplayFast.packedGroup 6 0x22c1bb8375088e034c267872309fa13fca1c842f01fe119c57e846f00e2356c12292ff08a610f2237ccef1bde37b49d68453085247ec3d64467877a0ebc00c89c681ff0dd41bb842f075e37a47bf80711aaa01548bc815302923b2407f884881a7022c05e83b50026019c0c3805b088e1a041de83750e96034c3028e6d017a016c3a580d3131a022c1de83af08de046c2ec84710a8e119ca198f9e88e30dd46f880711aba41747be817512b211c44bb446f80c216644e1444780b60ef41bc801906ee0ed46f584470e96034c3028f8d08de41bc0f9446f86ea3dec3468f8907322212223c3751ef600947b7805b06ee133c27e84ff085e3e1c7c28429233a11bc21ec8ed00be42ca0c3c997017b061c05e894a881324bc4778cb31135101e5bc84070892111c4bc440790b611b443040cf880e21640678856880f101c067844112a1101e4b08447129d0c661dd8377076a0dd421784330142132215dc37706ea028421b41a187760ed408684c881ef196c327890c819f10f421c885a817b02f41ba8399080e068436d805b017a0de41ba90a501160eec1d78013002e033c15582bb0cfe07843a2803f063210240c7805701ee053427f8153141e21d218cccab19a601fc18c814d18e10c6636d837700260ed403284cd112a402c49f84a91fce3e5c03b8e26819f000405e81a1036e022c00983b50632033c2f285e90c4623a40d38b7f0bf640ac03282510a4b0cec40540cf802600fc0d0840701160de41ba90a5017a24a436d83bd075e004c1da82e10a4a14d4033860b11d237d47c6805f00ea01c444a8efb019e358229ac2e126060c2447f818d061a233a292c26104ba233c4749303031a30f2282c0731bf1101e0c3805b0a0a0cd416d873f080d14160c38013011602f40d086db05b600fc1bc8375214a06dc1de83b50c16188c282902b00b61cfc39d869b0df6000418c894911d206942f4827510761ffc95c8943080e14e42444505830e0b6c02d873f0566101a204cc2f1289101e0458013007e0c741dd83af002e0d8c577814b10ea1254507431d875e2bbc02a42758bd24aea0d0c0bd06ea06841cc894c834302f41ba839900b61c9c3908013007e0dd44a48941088a24f48588bba830f02f409040c7818e04fc0a0892e818f214c0a1885a817b02f413a805b0c26061c199859705b6022c0d08f27018e016c30c8013063a407c10f431d86660d8c1d78013080e01520d0c0bd030e0ccc16d80010116004c1da806700ca069c1b191df021218e495841878b2e252c2cb80bd0cba061c30c808b03422454009830305fa0c74203c151007d0c761d7805510de063410f41a1817a0b6c04583bd0032292c1b14187817a016c0c39023133d031e1de801914b2233a05ec59701160ebc04786190c26075c05e8057119e0ef400c85c7005e48d205ec59700260ed465080bd00ce0794063894a817b02f4650808b04ba068214ec99b164226220d0c08f0c26165c4a588e9034e094419d80c785ee245205ec0c71942075c04786130c321bec2c585950b2e15940db808b0632252c4a489430cf60684165850d0d16208441587a9063a050c09a813b1282225443a87271736101c14e80bd127a01d449f869b081230843a844079ede148c7c5431d8596101c57b831d1e4e23a2243c2f1123d101e16583530f4e2094345864f0ca22622161d08d06a50b061ba8f6d0a463e0a14ec37706ea453a063c1d7011e18642cb800101160a740638928853f375c03b8f4a853b004c1da802f00ca3a8c64292ec818f09d40eb808f0c321bec2ca8597011625242ca81a10aca0b2c345882b0f520c242cb80c711d2004c0f29347268214d213ac5971295031e12e8af71e6601d46e9408b818e022c139c275077a006496d408f811e016c49c426780b6061c4cf41c3931224c41848906818f070c1ba83790116031c2b290a3077a0ebc1da898d04e6265408d85d9130a146c28f81d101763d3c9d185471a9a3dac5cc805682370ef41d783790236198c0c7826684e70dd41bc808b018e1594851898d0ace251c4c281d104e5070e1ba83790116031c2b290a303a226340e189950ace251c4c28273807614fc42f866f0a49070e04580c70aca265c0e8811b038609cc49a935d1ba1070e1de83af0bb2070c4cb42678bbe14ea063c08b03ba031a111c27304da07b2063c3bd075e031c2ec829d04ce0834111426781160a740638985041a099c1da801300ce0a7c6b58dff00e23eba14fc1d124550a7606383bd075e176402b822304d30a7446e42239b2e02ec9d18fc683d720b40f58e1500f633ea063c08b04d2088c0c780c684470ef41d785df044509a60ee808a8447074429e41a186f2193432b864f0a82261a045cc4f0116016c2828361090e088c30f85650df6094c1dd83b526b60a7c33f873d0e4a130c03082c10942101c4be896111360cc4254936710761dec02d873d04a606f40b8935d120a0b0c18981c111aa068413488ee880f101c45044a1812a289a203c1371b42017c20383af12ce23cc250826900ae34d214fc08b00b6088c30f829f26b625dc4b3843f13290a7e9ad8505090e022c02d82230c3e159437d82530e5602ec4ca89990ae60b3c327937d0d3602544108829141620d43be849b03820a7c3704587933a25b421d895e8ae7016c37d8967132a2664450864f26fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cec113803d030e119a113c08b00d6498c79a86bd1186243c4cd82270caa09620d2c3bd075e1764045806b034e069488f44678e8617fc4434447811601ac0d383bd075e176402a911e834f00640cc83bd075e17640d3441786ea01ac00993e8864f0c9c461432f91ea24dc65988a2863b309c4c642d580d6313a0e1ca47011e42d45f5411b80d6046c0bac6630026010401e858d1531046e035808b077a0ebc00c85d90332046c0ba821f034f09a41168f3a82eb022c08d806100d600640cc83bd075e176433f837906ee004c1ba803d030e4d6c04781c3034a3cec63f8c7b1e5e3cc445f851b0a3248ac29081bd0d1a1ddc799802f0c96374c34c80750ea23b84213841720ba05d44a741a5811601ac009803d030e070c45f81771215046e03583bd075e17640458013014a046c88f803d030f0ebc02a83bd00322bbc0648840823701ac00c8199077a0ebc2ec805704d208b47ab807d1a9902f61de8013076a005c1ba8a950a561802052c8bf04c624d2035c0bd00d6061c052811b12160bf40a4c1e51241049685181a4823702940c380bd01d32374189890a81a7159460b40c9866a0c72052c0a5017a50bc1de837904d206443388838814b022c0c380bd077a0ebc05285d90236119c074806b00b61d0c23880c90686016c00983b501a64f2c37185911e4e4bb403240e985120a2c07440d386ee004c1ba90a107324ba2052c0c900d6069c04580d3014a0782069c4670192061c035808b075e0b5407481e500ae063446683091191029666a84670192061c03581a7011604940f280d3014a4d74074c549173902961da801300ca01ac0d3808b019202f40c3805b08ce11c43a18343057e3c9c373801706ee004c1ba842f014a00ec9a085491251034e045806b034e03240928cd5017a061c02d846708e2004c1a092ed0b321d0c3a580d301d104961d78057065d03a61d7821f00aa052428180e9088e0492233c0c9030e016c03581a7017a022c1de83af06f20ddc00983b505b60cd40f0846719aa0cbc02a8057063a3ce41b1803f00ca41740aa85990b224ecc20e942f0e82404c371915088cf01ac0d3808b05b6078419a818700b602f41de83bb075e0ddc00980170bb2177c4d485330b2200fc18e836315de055c0f280cd243a1f1420f935b10f62dc443c418da58e2e1424240c980d6069c05e808b077a0ebc064818f00ae177c0c682db065f119c982418d875e02f41de80c9031e177c02b818700b601ac0d3808b08e24c140ea8446819302f40c3805b065e11c41de83af0bb201ac0d3808b08de063406444718cfe1a043a1446f875e006402b819b260a0b54223432f877a02f41d785d900d6069c04582db065e4ecc233c02f197e111a197c2db077a02f41d785d900d6069c04583b520260cbc223ccd500260ed4032802f21b23ddc9928fb0865f4d0c98241c5932a06964c68567130903266e8893480d702f44cb80bd00d6266405e806b076a0ef4303843d0192046c19780ff075e176413386fb01161a6c479898d130a06942f482750a1a3de47cf883b0a360712197c3bd076a181c4cc88f3076a004c033808b131a17a422340c980d6099c05e83b5077a181c21e87430192265c4cc86fb11e61a6c4c681a50bd209d441d87ff132a4ae44c242ad80ea3bea064c0bd132e01ac05e8741011603241568489066619c449082fd1215032637d82db065e23e41b183bb075e0ddc00b837509fa13fc0aa814f085e015443680c9111e23b42548e90865f0ed41de8607087a26344ca8999034a1a6c2f4832f04ea315441d846702ae053c42f87991141119e16d83628237163c08d406b80d600641de8e1680d702f41de83b500d618140d4837906ea320c2af406b80d647945ec410380e601bc698406b817a061c02d806b0e561c94372810311e508966ab806d1de1040e21e80bd05b60ed40098067011626542238467020601dc02f80711142022c1dd83af06c63ce40868055110212548ca92fe820702f404582db131a119c4a381a5076a004c03383bd075e0dd40818de91bce151c6f885910bb226146f9852303ae374a081c49b076a004c033807f00fa08946d08bd916ae04344508da10776005c05880c9221e040c0a88be90ede1e6442f4467876a004c0338dab077a006402f88a103e62d5c0868362888f0ebc2338f8d1c3201cc037805f1e2e360c22388a088cf36d41d7807700ea017c0388efb11423584223c14700a910f61bc837516d501ae05e806b1269034e3408013002e0dd41cc8467223200ec25d84b7014901ae21e80bd01fe034c0c3805b0116111c035813f10be00ec4a3406b876a004c03383af1de2030c6968055077a0de400c83b506ea07cc35691e52552181403581a90b0a157a223c3b50026019c65980bd01fe022c1de80190dce111c7768efb1de2030c69681ed225247d40fa8ee117123be2223c13b0286111c2338940888f1c8c25d84b7114622644338b9b0876225a21ec0bd01fe034c1da801300ce022c1ba88e7088e3bbc09a814308e210f2223c8e7017a03fc069818700b6022c237844688e3223c25d88ee88df23a42338723096e23d447684430076213a233c0bd06ea1d2c2cc8398888f0ed4009806706ee0dd421e8ef5085210bc476443d827e04d442793b7111d03fe479825d1269034e05e818700b61b6c1da801300ce) (ReplayFast.packedGroup 6 0x23c12d818712b1096e39a860c8247266438f8122837f133c0a5808f00b6061c0df82278e622de20dfc08f0e9e25620a5c14b00b5061e33580ae829705440aa837726e2101c04ac66b0129048e4ac89990d4229d206fc70326e2256a057c377012b1234210408f812a023c09183af00aa016c39a81870a59025606f80af011e02540db837700260dd4020803d01564324219869112f1037e02d808f0e6a105409180af204202540db83bb06ee004c1da8375007a052c0558433098a139a047c415024602bc81083af00aa016c009888112ee04f4239808f1a223a5406f8e4f189631340388b3506b63b346d64123815e016c0478017024606fc16e81510c120d9c3a783331d6506fe04a81b7189d048e04a81b7002600f416e81510c120d9c19c84cd0245023e39a808e82470ce419a82b3076a004c03280af06f20dd447988a1166626644bb81370ac606fc7918122815f02540db8013007a016c39b82dd02ae02ba0b9c1b7003206541bc822d0cd215042e4890b02e62372111c05b0e6e05542458317175203ca0dec2c50f221df40de41c38876240a0bac37906ee0c741498683017a19a483940c98892219421d935b12d902f61bc8375017a156a04ac0c9012a05d41de8019044506fe2f4898c82f74dc402d417585b61bec42e409580b60de41bb8095118a1a04350817b117222fc000864b0cc205d20bdc095118a0ce406486fb002600f40ab8abc812b22fc06486fb00b605ec45c8cbd11821b6c04a81570892212a04ac05b0026005c0c3803d05ba29744eb8aab066e02547e6418780260ed4033827106d105ee38188c1117e322c1804175888a230208ec275094a2232064c05b148e1cd439b808f8e6225dc2228994811728f40458fcf184a2fec0388ca281170ef400c83b5259e4722035c2db189d016e03580130082016c1ba8cc100b601ac009804106ea2a9c08e806b002600f49ad8969118205d4133808f00b600641bb89870ad2022c0b88199103a05ec4ad81bd08721ddc4bc87fb106a1cfc39391d9126e26742149368811705d4286806b023a23042b482670cae068c009803d26b625a433d805b0082023c0df808b06ee03240c3817705822434214881d0386256c49b8439059225e40e087270eee267441a9368830f0dd479d81bd1e6231ec3c084270d6a18b2064c06b023a230402d80130082023c0df803d0116097c12d826311be23d449b80c9043d05ee035808b04b6098c47a8937066a061c5624175823a016c03580130082023c15d81bf0116006445e898f0e7605d42c9893312fe4d7c13180e9033213da08ec05b00d6004c020808f057600f49ad82670df6193c08e817b044e0a7413442bb86ea15f41cc429d859e068c2b589c5038109a64b8843f12c9089e08e806b002600f49ad822682f704740358013007a4d6c0bd8227916e10fc45c41bf86ea18641cc417b84c60b3c08e82670c9e023c37d806b002600f4020805b082e15942be858926fa20a43be825f02f625c44b792c102ee05c49a0890482f7023c37d82670c9e105c2b2937d10521df403580130082016c2c4857d007a0b3c12d817b0346089c0df417b84ce023c0bd88f0844f4d6c1bb843f08da258c40e8177120504a621f892c823b099c327806b002600f49ad808f0df6010402d83750e7e1c9c55383990aca15f40948227059e4df4414877d04c624b44988933258205dc08e88fc844f099c0358269116104a6133864f011e1bec0358129117a22c446288bb05961a2c41087fb14520c34113412984ce193c04786fb059e4df4414877d0382068c094893305ee0c3448f81e511b1099e04786fb00d6004c020805b06ea230c13387390e7e266c49c8399154e0b3c13185650afa111c14e426780d6004c01e837712f64d6c4b5843f0872266c294895c811f01ac009803d0116023c16e826684eb126c24f82bb116d09a612e8261044f22ac45481e505ee22ba0bdc6fb00b6327c49988d90e521cec4c9898f0c9e4df4410883502f6227c113936503ca247a113c49b093e0aec4b241c385a60a52074c0e909263a1a074c51f0a463e6a02dc0e900b6022c1bb881d044e39dc0358013007a016c16b81c2844f01ac009822726b600f2113c32700d605d4134805b26be004c02085810512089c047847106f20ddc333864b0d32159437d80e9077a0eec45f893512ce25644c682c90872068c4bb81c10e461ddc358899903ca20d413a88f2864f2564181c9950876259a16ac92b027621da113c05b00d6061c1134267a19a099a113c05b05a6022c1b182b5006e0b520e1c3bd075e176490585de830f004c01e80ab006d046e2878f7681d301ac45f899700d6029412f825b11ba23cc19a81e5124203a4181888081d301ac052808b0026070a02dc05b132e242c17e811b04b603a449081e511e5046e03588be80b701ac045801300b6230c456811b062a0bf4113411b80d60c9c02dc11b00b6265207bc02f1be9016e20b808b0236061c02d899701ee15949be88290efa0b3c03580130382119c2bb804088cf068c4c64447905226443be879480b71bec5fe8beb00b6099c19c88c712d60964221886284b3055c814422790d222bc19981c395de00f20d3c02f1aa5069600f9218830f105c2b2811b00d6022c1de83af06f2006400983750bb206642cd81a7088e070c88f86fb034a)) (q (ReplayFast.packedGroup 6 0x504047805b077a0de400c83750e5a1c6c04580b101be4294091817903e106360c380cc82f301ac02d83bb06ee0ed497581610992061c805828d060a24340e18900824704bc035805b0cda4ef450c80af02c20644975817902460634491891d123e068616582c3027106361798b870446237a0bcc325063e249a091c261044e237a06fc0b100b60504047806b077a006406f93bd04b6058206fc0b100b60de400c8195024608b433480de8247023c0a081370162048c00c8195148e016c38d872d00d60ddc0788275034218c4363817925520584805828d258e099c0c6428d91be234421d88d284eb04dc523805b00260dd40bc85c30c324fa20bcc08f0282004c5f7803c81bf17242a040b180b60de400985cf043e05e402d808f0b9e087c0b8808b026e291c38d872d028204bc1de801901622edc2e186d703e61a6464f80af01be261c4c7899d1182068c2b4832504c61a9206fc2cb04ea0a4c146882901be1df44c992c111890a4e2228952851b4dfc09c88bc81bf0c94410882b106a1ea4370835304c6037a13ac2cb117225bc2b68263158d02c602d808b026e291c38d872d06f20dd485291d1016225e44be896f120a25c416585670272208417887fb123628a40f288ee8163016c8e8837906ea429404785cf043e05c40fa808b026e291c38d872d028201ac1dd83b501621a9c95481e520be05842648633019a23d44c7899d114609742f484a51f3102c665480b1120e0bc448e40b18162121c48440b18ca20b2c35985670a1a04e44108829104620d43fb878f0a4e0c8405888fb030e2fbc48b82c510a102c61b7831f05e22114488869f26ca1b7c251849d2525022e09b8a4700b61c6c396808f00d60de41ba89371276022c2e7821f04ea24c414690a523a224cc47e89fb24c220843fd879f1452239c0f280f1122602c4195869f05d10a36035893102e2291c02d872d126e0ef400c8bb71162170c167937f03e620a464f877d258224ca13ac05b06f2004c0bcc6690aea063c2c480408117000409b8a470282016c0bc86c1011505e609b8a4702f2016c1de801904e3170c0f8417980d6233402d80190cd219b4363893111fa066c0c692c702f2099e0ff8d3e826f01ac02d83bd00321bec09b81d30326423c1334269877a006402d806b03a6064c133d2ad03d9064e7198934826f1bec035805b0cc204dc84d908318c904de02d86fb00d604dc0528267211e064a09bc05b0cc201846288136832701ac0c988b0826f016c330806b023a1bec0098269026e00f2134c66106f20ddc030864b0d4e1bec3688269211e4d745ea83051722232a134d09b0032423c95f426784ba098c17188aa845f004c117803c84b3098446e4227909a088e22488d082f7101c066cb7926b603320a0c0f3011d04f64bc843912d103362228690811f016c04780cd0cd6198420340cd828201ac04780c702c631ac02d8c51019a211c18c844110f1033609e806b011e031c0b18c6b00b628fc1bc83770199050609e806b011e031c0b18c6b00b60de41bb887b147e0336066864a827b023c09e887b00d6058c349413d948e01ac0478163018e016c0bd81230282198409e81d282831c1c635805b18a2222c0a0895e82f701ac0478163018e016c06e8873125605062398e4e827b389438792ad12b6220c47a847304ba39c209cc6510ace1a2a09bc06b00b6291c09b81d318d2314209bd0c100b5047633f868103a5023e02d935b277a016c06e808f00b60374035811d026e0c1c4958439125904de48184391201047649783071209037e08e88c4811f21e443b843910f501ae1de8019149a037c02d801300d61cdc12c90c506c901ae06f801314a2037c047805b02622544035895f026e099c1b2413786be0b7c523870312b501ae03581312042023c43b80df00b6004c38f92a3143a4a140868ede82631d9c02d40cd8776005c35386c3019a2d8a06fc05b01be1cdc39a835706c21cc438f83af00d60154047801302622b245fb803d12ee04dc6d0813921524e8c8e385d5052504de02d80df0e6a1cdc4bb813d026d04e61dd83b506ea25644cc8881216204f42618967093e34d2098c25300b6037c39b806106c21c7c1d7806b00aa023c1dd8013076a0dd40a0887b12a22354335804f02f604e4098885b0446226a0bdc37906ee2fd417f864b0d4e246a0a0c25300b6037c39a806106c20ebc0358055011e05ec4404137811e01ac43b80df06c2016c39b871f0776004c1da8375028204dc4238867044742c4261902f094105ee09e817b009e23720bdc3bd06f200641bb801717ea2564335864b240a4a6a06fc3bd0032192406f8a47044605ec62f89768447094c030805b044619ac62889988447023c25c8958837f198462840df8972037a0a5c3770519048e06e805a81bf023c02d809586ee32c2035c22300d6016c047818712a101ae0a5805b011e037c035809506d101ae03580df011e016c04ac735024501ae02d814b037e094c030809504d2089c035836684d30ef41d78379076a0adc7f480f2812b037c02d808f04d202541ab83390daa12344af4269844e01aa04ac0df0296016c047837706ce1c7c04a895e81bf016c1bb809500b6023c13480df148d09a6047805b04cf1cd44ac425ba5d607c2113c25b099e052c02d808f030e089c1de80190ff22af212dc14b00b6) (ReplayFast.packedGroup 6 0xc9434182cb0df601ac1bc837706ea0a24336864b0d321b0c0598821105620d43d486df016217945ef80fe81671a2c3298aa112b102c61a9813f277a217a057c0190d06022c021805b0e3a1ccc37d806b077a0ebc1bc83b506ea181c14080c70ac6018409a819f147a447c0f9805525d6223444e81770375023e05291d104b1022e035805b00861ccc49a404380d6016c021808f148e02bc396893700d6010c0478a4700b6022c36186c9125e0de41bb80010c961a14094408f80d6010c02d80af0002023c0e9893718a219ac0bd408f815e1bec04740af808601ac49a408f80d6010c02d909b045d010e045806b00b60ef41dd83af06f20ddc1da808f0df604741a6806101623fa40218055092219ac628864b03a61a9c901909b1c1e1534067911e80870de41de808b00d6023c08e83b5075e016c1a7834d00c23fa405886fb008602bc02b905d01662a741358a1b14e6033477480cf0c2a074c60480dc81670d3c1a686fb008643741088a730a463b82057c379077a022c035808f023a0ed41d7805b069a01847f480b10df600640098017015e02cc0e992ad00ce07cc975907b1d764adc06ec32f0e1e1022059c05b0032004c84d8e0f03324ef49a38818815f02bc1bc83bd011601ac047811d076a0ebc02d834d00c23fa437d8377043e03341348b970cc22a1c3258bd50d4e0c1446540af86f20ef4045806b011e04741da83af00b60d340308fe901621bec00c80af019a033c0e992ad22ee016c95683bd003207cc059925a819f0de41de808b00d6023c08e83b5075e016c1a7834d00c23fa405883770cc22a1c3258bd50d4e0bc46f280de819b4d7465240af86f20ef4045806b011e04741da83af00b60d340308fe901621bec00c80af176e314472181d2815f023c1a6806104e602c2047c08b00b60de41bb8a470d921b0c194864b083e291c047867f0d0a033409e8b78811f023c40b805b01161b0c364837906ee0ca4325408f8116016c364863a8117016c04582890cda4ef462880ce8117022c8fa806b011e016c1d7808b00aa02bc49d80dd126e1a8409c40dd8d4219848f140af8db601ac047892f063224b4057843f126d02be035805b075e022c02b8a971269023e02d83af0116015c02a80af120a048c523808f01ba2a5c4bc813702732c3c0bd4137815e016c09c890481bb04dc0918a47011e016c1d7808b00aa01ac35392eb2222226c09a80dc8247016c1d7808b00ae1bec8478976815f016c1d7808b00ae02bc37d87070e1e423c4cc9247132902be0a1805b148e023c05786a10e361b5c0bc80dd05e2016c1d7808b00aa291c04786a1161e1c640bd892281bb016c38d83af0116015c02a82e71d760524072820d1c8d02be02d80af019d031e1a98af7064a23e2057ca47011e031c057408f80b60ebc04580570b9e0ca404740c780b61a9c639805b075e022c02b8055152e031c0c68ca6818f016c35380dc815f016c1d7808b00ae01541dd8013076a1b5c33080af121a2674178892325d6079403284c9114623d402f84a504ba08346f740af80b619841d7808b031a0152045c08b00b602bc06381410cc2061c0918a46830f06dc035805b0df6074c956908f04f5050606381b7015e0004045806b00b6004c6288123148e074c85d806b148e1a3c0e941238c3e09ba063c0af0002022c035805b00260dd40638c5104e622c46718a470c3e4fa2063c0c700b6198433580af011609cc46084451169031e057806b00b624bc09180c7027621ec0c3805b1c361cb48604123815e022c02d8123120a037c33586611c35037e035892f0002016c1bc837718a225f419280df0c9604e6353813785e2246a091c0af0002022c035805b0cda3144091861d0c36291c40c81d2824702bc02d866d00d624bc04586d5000231444be832504a60de41ba86fb0c2e187c396853b0ab625e44b781a112e1037e497825306f21a0c33f811d12e225e452382cb0c3a187c1a9853b0f4e25bc4128138815f01ac49a808b0246094c03080b1148e01ac047805b22221a9c05780df01bb0c6406e89190872245a06fc08b0246094c03080b1148e01ac047805b22221a9c05787490cc20bd417880df1101033e18c80dd019d02be02d825300c202c4523806b0e921984497891b05e2241417a887b277a02bc18c80ce8247016c045825300c202c4523808f0d42417c09b812312b104de09b814101e60eec1da84c500d64d6c0b04141826e0ed4045825300c202c4523806b08ea03cc0b08bef067e479411b8eb5050206a480e413780d6057c0c941238116094c03080b1148e01ac23a8345024604dc0a081938d2622020a0c05b0d420d1437c825300c201ac1da8163046e3ad420d8280826f094c030801301e605148f780f08247016c045825300c202c452387190982048c079810d01e1048e0918693021a1f12091c883087621e2058c06b00b631940df8192811f01ac02d84751479022e035808b126a016c058806b026e291c045847502460ca451e821f124201ac09b8a47011611d402d8a3d0282023c35392eb0b8644440b08bb7067e071c80e414980d6052407f412381160bc4091817980b619b448541238116016c04782f112ee037e48593bd015e06c2058c06b026e291c045847500b60ef400c825900c228f4058866d04e102c604588dd060a242a045c137148e))) (q (q (ReplayFast.packedGroup 6 0x19c03193bb0212488a14ec29d24a10c3e6f782231be90c1620c8dec86074e0c217845b091d091e123811382263382180c0e322410bfe1578e2085f705a4833880b01820bac00d802b04a10bce07291be85770ea415d42e984423382171c5ad03850b76276812085b7145410d8db285ab187c94042cb8176368a164c5ad046e43ca098c16902610b1610d8ea485871b2ca278a88858308dc93b8ebb0c050aee1e484e5083216d215bc6bd1eaa4b0a158d44b1f7d00a600880291d5e0652157c02f1f750a8e35e85b904dd0a767e881bc8527168c8f5428d805e38ba145c34b069e39ea144c22f007909d605d92591ee509ce6ea80bb1e5d09ae6f091911e8d07061fe81c104d509c610289ce84df1af488441c587fa071413541ed849607b2135c3fd202611840d8426981c20c6c9c84267809649e2131cd1d0eb61fc2042c20f24fd004e009808484b7004c5154259802646c2051c013014508be00989e0845b004c60d422780261fa20bec01302f9088e009922c8073004c01c41f3802650120f8c0132311079e009912a83a7004c93941c580261a8a0e1c013254107060098462837f004c81a41bd802640ea0ddc013084506d600990108363004c1e041ab8026401a00dc013003506a637686b083470f249f8419f9e4a3c7a090c19f0242068605d852c833f0484682807d1c8d0666995875e832702ec9d14191a2e2147c10181a4831b34ac6998187804205ea0bfc6e701bd05ce03e81731de505ee20c9459267905e628f903882eb030c696807719d505ce4ee8d2c8243392c0b9812102ea083492a83b302f2074495993b901fa45d411082790506162472b85ed1ca505e60ba8e4902e649541ed8e4f0f1639120bbc7e506f505d60b9821b1ca904860908da082e704840a6cda1029701dc7234149840a41920a1d06b0f2904862d881208283114c269847c824304842d9802f1c9104fe00983db00ae0ffc22c81e7224904f626587d7181504868fa81208277088435f413980422a1209bc61923d904ce20893268263169c504412b80263a22094cebb24ed049600980df24e63aea091c459251904860178f04823b038c81340ff8d7a0f242df877328a5037e1fe83a681bb06a42bc907c81a70efc4f540cf8c2e180c31583f90359033603a8dee81933dcc0178dee818f39c420c8e6a817b117c9c940b38026496c939907a816302c4059807d00de3bf40178dc4816702c477889df1dd902c6036807b00f237ac8c88f6e815f34c46978d2d00ee464467540a580260d0c0d5409586e6114c8b4408f9a4a0534670408b804e020688e8f7880d701c46f4405b806647cc1fd82210f860e52021c20503fe3cba00cc0211a0d005e93590530265004e00b80430032016c6688013246e00fa00cc13100322524098808f0116291c382806b0192257a035c1310032005c000808b0086016c62892ab127a10ec49f40198086005c045805b06ea0e64009934714ba4d6c0478a4700d6006404085870e0a220c17a830b12462f5c09540818086005c045805b06ea0e64009934714ba023c52380810e0a0322040c3c311050066040801900b6005c0008c510cda010c80c808b06ea0e64009934714ba023c43383071121020602d80170002314433692ad0086022c1ba839900264d1c52e808f11ca0c1c4364019811e016c00b837500860e642cb80010afa004c00c92ad036a11dc3409347077a32cc70b901c80d7010c00b808b00b60dd41cc8013268e29742be85970aca023c523806b12b622d44aa887705aa0b2c38282630346257c0e09019255a11dc17d877f112e23ac3b1805f140e0202047c06b002e010c158893700b6004c04a934726b624b421d808e812b04840358928811f052c495401780d624d402d808f012a265405785650116291c0358013002e0dd4382899918a20a8c15780610a56094c052825918b60712057c56506f20dd431b8669024a05d204ac08f0aca022c021805b002648dc5ba803e811f01ac49a80430116291c04789950e0a26640988959118e0c0a047c08f1216022c021806b00b60c3c91b895910be02544c289470bea029445f81770379025602d8043246e217c045830f12b2198433f808f121601ac1bc8377213e029445f8061037a192c0b881730baa4dca047c08b148e010c035805b051219b4628893513321c140bf89948117016c02187330e5e02bc05e866d019a023c04580b305961bec0638325012a02c2066c54506f2159461381c5032214fa04ac7a7104a022c05982cb00b6010c39986fb0d16194c04a408f817a022c02d80430e6601ac04740c78086016c38e8733133102f6021805b0e3a1ccc4cc805b00861ccc04580c704b202f40a440c7818e0334045832501660b2c021805b0e661bec1ba8921019e0d4c3d3882501a64982067c13b026a220497588a0819b010c02d87331215031e045804300b61ccc05ec2f1121502ce021805b0e5e1ccc4ca40af8086016c3978733132a022c021805b0e3a1ccc37d837906ea0b2c4c68999017a0c942b280b3121649844108829105620d43be87a9018e02bc14582af1242158c34f937a815f016c021873312161c7405e85650d06022c1de837906ee0ed43258669060a2374178892102920794303843d015d031e045804300b61ccc3538c5c8167016c02187330e3a02f42b2808b1332) (ReplayFast.packedGroup 6 0x34aa19cc0711a650b0601a80711a5d0a4e52f936084fb09f401a80090526381c7bd80731e150a4e0048035024209f40e5807f1bd107b603a81ec84fb086c01a800904fa381c6b9806d1e1509f610d8121039607b603d8cf2839701d40904035a3ea00d2080c1fd230d027e7ef8ff3230e3f9a01ac1cb006a2cf404f854f02022bf468781ed058237620f6c1ed1f1201bc70a41ed8406091406b8dbd00de3b2a080c1cb020200d20bcc2451cb900d604f81cb0a9e00d467a8dd91c2a38446fc806984060f0a01ac09f0396153c0f680351a1e3fd40bc8afc806b094c03083f90b4618448098237041e49dc1d38eb504fe47f413e80691d76156408680151066407401a41ed813e072c2a781ed1a1e3fd40bc8292858301bc799429383da2bf2094ccfb19da33c467c8d010042147c1e291dd166d027e19c81cb02522cf42a7809f0526269c57e807d0582374c21c8db882032cf42a78100813f0ce409481cb0a9e0fe467d8ced19e2147c1e291d30f6a1d34149809f19de34041c4c1b922e504061fc822302010ce60e583f902520a4c04f854f15fa01c419c435783fa396219ccb77078a0fa403b8d3f1cf600847b391e8813f027c0de429383960fe409482230a9e2cf4080c10104fd04b608880348203184414984ff0d960d84080874b0552198c34a41018c220a4c27f86cb06c204043a5812d0cc62a648c642c1840607f46e9412982520b04038841b238e36b419c820305950ce61e18da2858304a40388da6825304a4160431f87d2036c22a841913e50c760bd8cf6861f01dc67c42c1882233a2094c1cb05821844187831d01be083c094431d9d220e22187c3f90b46184480985b3183e08dc107913324ee0e9c13e806903da00540b6907b10664074086803485830fe424d81ed04ff1844107927720f60e9a0f6c36103c3184411b820f04fd072e004806b063a0c7a059c0b3199101ae035913f1ef501ae0358cf300ee3552035c07d00d505be1f283e91c1502ce60180711859002e0138ea30552025c0f0919a801346d400583ff0706002482a80b30672184410c81d104fa0a0c0148c6d180e01b4618402983a200a2059c009001641541ff8383024201d403d841f17da184410c81d104fa0a0c014c02903950026005838300120d5c05983ff0706094c030816e801302cc1ec800b07061794090807f00ea07b420f830f24c601546dc80d1001107b61c185b3183e02cc1ff816e8167002c1c181ed06ae07b400583ff043607ac11f80b319ea10f46fc40b3801602cc203423f847e3512059c00b07fe07ac61d861123a61eb43dc838b0a8a08dc10792771d6a0b04301827f075a4eec38f80b2887b080ca0082448877080c1224357a3ea0ce219fc0731f090ce6112841e850f13a4143423f9bb201b477241ed80160e0c090807f00ea01ec0f6800b0706048403d807507c60ffc308821b03d603b4676832b19e2474c82887d3252a1fd411b820f2266033c13f81ad0e3e4eec75a41eda3ea33ba080c23f0dd20d5c4d84069847e0d5413f400b801647e40348dab00d2002c82a8101078101a600591f900d106fe8678b3680d301a4080807d261501a6005905502022bf40348077067101a60348101001641540df8d1f0016415467793dd0446356a0dfc00b20aa01a40808cef15fa0f141ec85a3037e2d046ad410180160ffc1c1810080d3002c82a833f2611002e00584010b46092c062911d00d2004408481ed0ba210ba21cc0d704890f0e071824480170ffc1c1831f00150e266b48d4921be361c69384190042115417242458a3e06961e881a4801747d42f283ff08662bf421c83c507c6091467d8ced19de06e48e9851f03ee1ed43d6905120621d343dc87d3001615c46068388848b17941ff843315fa10e41e283e3070601dc69f8d5d004247a43d690510f721f4c559838b0a8a0f0c97f824507fa4a549338e7a87870e0c1e1443995fa0f14038807d1be2374c8e987b720a21d743e9851f078a080c6298621207236e40688ded08be0c3c90e8b371cf50f0e111824482f301bc1e18f331f0a05e47c44433878236aa217c24b0fe2447475d911487ff0c741ff442780fe3692211c07d260d107e4ff83a1082f01fc09043ffa3ea105c1ff91b5083d108603e8ce8883f33a420dc07d2155105e1ff91b51b550ffe18e91f507fd050e0a1881087ff0ffc038841180ee34221ffd1f507fd102679980731dc9101e8548d6487ff0c741e04225820608921e1c06f04063cca1e0cd0f00de39ba1dfc6e30e810ef6274837687770f6414d86730d9a125a1dac0d71c790ebe08b86ee86f313546c242b385661aaa1bbc41905c90dd6145917f1de10ace159907d212d0dbe20181bc86cf3dd40178df08557421c8ae41018432074408093e9055648921a9c4190a360dea19fc2190c22168c08081d10c5e18e480992810da64eea149c3d90c1e0a4a19cca9119d10cde1e384d326010cd622a8c78865f13c46c7432b878a0f1c6b343298b4a32b2193ccf1244235a20e2c0bb19fd05be1ec85a30c2208dc1078f2d236629bc93f8669035a05bc0e243258176378a0e2c23724ee07149c743218176388a18fc611046e083c899927704fe06b41aa83611d6a180c1fe86ad0de908d61078234863b08dc8f8431ba03a41c218cc0bb1bb90c5e05d8dda846b336c71f82350022)) (q (ReplayFast.packedGroup 6 0x49048498e9281bb00a401a821d030502ce0888160805300d482a803523f20224004806b006a415401a8219011204cc085860f0b46056438f802923c2180493481ad04da065a014c10b02b2002404481330e3e183c2d18b2f080202cc085808902661c7c30780dd006a0d7410c80290c0606b490a4159806a0864085860f22b9042e01a90550215037606e826d0c05042e0ac816b0012022401a8611043202ec0e8936d033a06b440c89ab0215060e004808903c201aa0b5c5b3001202241f08133006a168c29885390b92174c0e080350112002409985c904fe174c0b585a30802089c1598b2e82fb0484785416ba0aa01aa0b1c041059a456204bc02700ca3a8c15482bd012e09640c0919a82bb20641cc8aa3153648ea078c34d05f9028e20780a2817f05840b180bf01e104ce01a90550266056601a8089001247e40354133811200d42d1861104324eec2ed90130a62074414180290c0a06b42af81b3032a0ae41cc8037007d00a601a8219011200a2051c0a3086d042e6bb8c191f4d02262a78c61011103ce26c8f72811302241ec85a307f200b41d0803502d63fa46af845d08b64c9c044803507b2168c10985e081972064551819c818303cc06080cb258a3c42079c19f15a23c62065c4e309aa3c3a060c4f51e4a137c78d409b9f5613547d6409989a63652049c9c109c250d2044c03520aa00d40b5827f012614e401680890c1e17342e585c9013603c43e280c128860a5c04c836506660b0204cc0350a7200b40609443052e05ac2e5809b0b92173404c40c1806a05ac29c85cb013617242e6860f06d203042e08098818300b401e81d5019502261fc8093006a14e4060802d074209fc2d18089210e2c0c085944306ca03cc05581570266063c5fc8f28826714e4060802d00820fe401683a1007204cc99440f3806a00b408583f907420de401e818f030a2fe4794801301e21f1420e80a315fa03cc9d080c681e7268451c844314610226049808901e5030654c802d20c200f2044c0c1015600d40168159030a00ec804822d081e05740444159806a14e40169443052e084c89340c1806a00b4a2183f9074214e40b585a3007a071c0c7818517f20564078809b002611a40da85d3057e0a3c06081a882b3056419f82591e5103ce01a809304fe1a4c079817d030607540c2822e830710744ec80c7146d05f6016803507f2168c01e81d5036a057493a839508220e9a0aec3f9005a0e8459d828e826706242eb85d5077e0fe401683a118c2006c099922e82170d8c89193d4813300d42d1922f01320572065c24d02e9026e1fc802d0742318411140998d5e4f5a049c035005a024c0788341083e060c00d80c11015024e170803504fe00b404c819b06820b5c14b824d0c6a05d420f81830036032c0498089056a026c1b281588197060c01682d7145a4f4c1fc83a102fa042c17580ca849b0fe40328ea304990b8601680350336176c1a082d7145906ee01683f90bee06ec1ca42d783aa0b5c01e419b842600d204cc27f07f200d42d1860f2026106c016841f038e00ec8049423013210f40cd916d21cd066e20d827f006a107c170803b005a402421e819b0c1e176c8c290d7035510f6a118174883f491401a441b806a106c016803d03aa066a20dc60f006a084c2ed42f185e20bf65958b1505fa2d9a208c33f136d066e516819a880f47e401a43ffa4ea006a1e1c02d07f217dc8258394877b29c45b08bd10e022d6a1d3c83102e90e8634293c6849b00041fc91f3049a17e49e44379a83a50da112c225163e2d1a112c22506120bf4594422596160bdc5884175844a030e0ba80c300fe26fa1a0c19b0069027e6bf809f1f5d0bc65868b2505e22d320cdc1690426066a19fc3450682181a19ccc331a1d0cb63ba8d0e865735ec1bc8d7c85f30f2c19542c1940a27d44f289e684fb1b9c27e874882bb09f40ae832d162e0be4596427fa56600d213ec347262a05720cfd3d9033d093e73d86891f2108fe2788e7a82830f1c0a0422388d248ba0c8c4250955002e005812993ee0192042c07b1aa500d68da91f5006901a66bf86891b0900d613e806907f207c401a827d025201a41fc8225010a09fa034c12900d2088c10d8191067e38420c8c223043604a401a8191081237620c8c069044603841ee827d0b46357c228819100420ef2112c225074227fa111c03504fa153c0f58191025208fc21e81291a1d064603481290322086c2828f6e832304a401a817f880e37e2034d1f5006a04a46988f0f1dfa09f42a78f1300d23b9206cc3cd0832134406c4129a3ea09f42a7803502fe2cf40c8824f025201ec00f83c51b7e372c71a91e90f6e1d746294129832209f40bf854f006a088c675812924fe01fc10789fe849f0b040c88035049d0b06678819180e209f40bf83f903e2064413e817f0a9e00d403a83c51a5634dc69a802100ee47a469690510fa62cdc0428d3c832301d4160417f832201ec19c8cf7074e09f41e18191078a153c67d8ced23a61ecc820803500fe33bc308841901c213bc0bf87f4832309f41d383c50672153c01a819087870e9c19c827d0a9e00d41e1807b006a09f42a78339074e0f0c1e28cfb19da33dc67c802123d21ecc82080e127290f0e1e281919b7e33ac0c88dca874f0ce401a824f19e10ce603a803505820ce41f48071030e) (q (ReplayFast.packedGroup 6 0x13c00e8009033e09648fa8d8684b3067c12c8ead23ea1aec27583e7078a3a446938455139109668fa8d68833f01f40cf825d04b208d47c7425d846a3b3a12cc6bb09d6144c82087d51889067e11a8f9882e301f400e804f02e20f9c11a819e83e702ec7b9419f9f1e517c7b94171809e0074004809b81763e62027c19f01360f640f98171009e1b7400e86fb26ae04249fc8d0f001207f413281e519c1067e0cf809b009e09649188d0e84b303ac687419f81360f640f98171009e007437d80090262067c37b91e50f461bc484a82a504b1067e1a686dd0df62da41da8a6102a205544de8bcf0d3a094c1b282df08962f92080d095054a03c490585d88137026c8fa80dc813705c4027834d013607cc36e801d0df6002408093570656140412641018dba04048fa8d7a820313549a6883f0fba4c5c890409b83e605c402786dd003a1bec004804d01360d3408081fd230e067c12e86f723ca1e8c3789095054a18c414b80f084bb0424666825316d2321c0138ce10d3a2c8c9e1419f869a1b7437d8009033e1bdc8f287a30de24254152880b04b318c414c80f0833f01341968a6116d205542738bce813707cc0b8804f0dba3eac04d934d033e1f7441f417183c2013c737414f81d648c2027c01d0df60024089825902e20f1402781f309be1b7400e8bcf04da4174137827f160e338412e814f16d109fe1e28b370fae205411085e722bd09be03e8d0c84db137c1f8803307f6019c110840503230fec01984df07e21b743eb87cf0bd620543e4854522be0e541d4819082e3007437d800902260964027825303e6137c36e801d0df62f3c82e807d069a09bc5b48d6304a210a415484351785013e0f9801d0df60024027826d04b2044c1ec8021078a05c426f86dd179e2cdc3e887d70f5e1f9c1bf85170b4e1764359848309161c4c530830707762c9a137d31f23e620c4530814f16d20c2c17a8aed03ca2d3a136c1e11cd5013e00e804f04da02ec8fa8d3e84db013c00e9055046a3422027c01d04b2013c11a8e5884cb2744576404f801200740f986dd09be1bec0f080272886094410983d913a22f3c5768b69009e0c34530848b17cd044e37b936b022509660f984df0dba1bec0048501049a2f3c1a3909520f22a3a0f9c22303e600248fa807d1a31094634e8364847b00840bd8d8c83e7002473c81e18176007204fd1f51ac101be05d8f78803b47d404f8dab003a01bc983411f80de343a080cccb0202301200ec09f003a39ba04fd1f5003a027c08f830f003a027c03e811f83e637ba04fc09f07b2007400484df023e1b740f0823d00fa01dc67883c500420d349f987d10fae1ebc3f3837f0e26145c3598ad2849b2f3c3d18b58847b0074855422f80e2358204fc01d013e08bc6f7807d19f108be03b81f380e2356a04fc09f003a0f940f0802103e608bc03e831c845f0f94677945f1bd907ce03b81e1013e008400e83e500e205ec6ac41e1803a07040f08dd300fa33b20f0c01d038201dc0388d3e823f047c6fa807d19fd047e03880771ac1027e57e801da3ea027c687809f003a047c6858d1300420f141ec8fef166d047e04f81c11a0d027e0f981db013e3a5c0e0801d013e078411186dd0012080c37d83d9023d088e0048e9c83c3002437d81c1003a0f640f0809f1eb23d4c73186dd0d122f948268f2c83e7027c73f419b841e0a7208fc1e1023d027e0cd85651832088c004819b0df6070404f8c130dba080c128811e8337002400e81c103e608bc11e824d033601c4713419b803e0f2c253819a849b01c4715423d80e23772117c3cb07b22cdc3e887af1ed20c8a0f9c1f3044701c46fe41f38df60f640f0809f18261b74101811e83c31aa4378909525a5047e1078aec813f094c0f0401d8382047c00e8d451af635f41118d64803b047c06e86fb038200747d68fdd1ea6139c35d80e30832099200ec11f01ba070400e822f0dba08f40ed8f5104061bec004809f0a3e083c57381f315d908f61f886dd003e114c26a821d033e1aec6ec87e30fb61f7c40a87e70f924144257805f18321c442f8856706fd08be00e811f038200247f1821d1eb1007608f80dd03823eac00e8f40823f0704004811f159608bc6b48d49030e361a117c11f01ba1bec0e0800909be08bc36e823d049a351c01081bf1b1214045e782518f464dac8c5424d8012070408f822f0dba137c37d86bb0a022f3484a8bce847b047c685422f9ade353c6c6822380421aec20c8b38823f0024038811f1bfa38ac70e801f07ce05ea08fc07101ba094c0e0811f003e088c6ed8227983206fe0df819a8447007c1f2817a823f03740f0823d003b0074101811e843b080c8c341f3a7961bc204fc09f1cc6080c6bf41e184e601c46a041c180120704405821320ce0cec7938251224e4914153871683ab01c46f641c184323d7a06ecff518760be46b240898b4e084c2ef40358a4a3c9a014c80b0af6449a004c407005200d410e80090112037403541b584060d5a0d9c3d306a504c61098130835b0f4c137411d87a604720d4c3c50809032e82680ca833f0f54180419d87a60cd20cdc3c523d1065e1ec89e2831f009c8dd410380ee040a0c4c1f3286d05be1f1816e830b0e0c09041838a620ca20b5c5e50ac105660109036826700a4903405987b60162085cee916b9037606e8029006a) (ReplayFast.packedGroup 6 0x5f411a807f00ee370c281897312ea2bcc12cd0151e0d05f606680f1038a08d40be807f00ee0484a128dc282fb134c29e807f021605f211ac0f100ee0714066800d044f089c6d3413d827a5132113d357236a134c60587d10fba430c964819d1dad07160e2802f01e2087603b8dac83e713640f0d42d035107160788003019906b69ab842e81e303c473f417d8a062f12078ce95005e00340e280f102fa1554a13851b042207820bec0f1038a0f3c017800d019a05f46e281ad281a075c0ff86bd069609a41488f0c835b135c229851b035905f603981f302f907860ff86bd15ce087457540f1838a033401780f1042a10220e2c02f001a03340e282270aaa097470a84190a3607840934227805e03c402483f3044e153c22983cf06e232bc74e4227a456114c1e783710d7a08d20e2c0cd08a600bc00682270d7a09640e28e0684b309740eb89ed04b1097622983f3079e0dc40248caf0d7a07fc12c851b1fe216b412642598d7a07fc22983cf06e2513440489db0b3e0936108816923322bac072929a844f033401780f10d7a0f3c10a8226846b5134404880f13b641044e64227812a0a7a10ed13716d9085620c926b0fc2049a0d6c1ad03c343a4a2641c5883213440938b3113021f6a078c4531bb2008420c84d10d7a2cc204ac02500920fac96f809524222732006c1e101e203340e2807d1ace358c57e802708a6134c1f28c0b0f9e1ee43e4920f04c600346b741c583c20334017807d0389078607880cd1cfe00bc0f08cf51af635cc0f9d2df08321eec3ee812683c339fc017930e81e30334078807d02e200bc0e2c00325fd05c603e8d0a81e303340b880f11cfe00bc9878d4519ea1d5c291804907e6114c1508d830a9e05fe29e821f15cd05c63ac8171005e4c3c3ab817f0aaa35fa0bfc4d1083206cc3da87b30996410415b41719aca2bf4058810f821e20c20a0cc0b22aa05020a7c21115d5019e01392e900cd04d68b0921a824f114c1e984d10d7a11e207dc015014503c60fd82011a89033673980cd1d2e03c403e807701f6049c7e1802f1c51049e6d7905d079200bc9ab8cb91f6e3b540258455024e06247e2931d03fe32bc10888da824f3f04013853d024e3d144c181fb27ca44747e241278a3a146c7a240cd819a39ca080c3e9030d03360668e97020201f403b905d01f5040674b81011f8600bc03b8e2882033a5c08080771c3a37f4093816f07ce153c715412789ca06a43e887dd21861ebc15d92c282033a5c08080cd005e4d5c7db8ed500961154a128fa509ca0dcc57991b51f89040674b807d00ee03ee6b4802f19f1033674b80f11dea033402e80c881e33a5c078807f280503c60178e9700fe3c02060c19d24ae11fa04bc4011fb2015c9329263012e049a044c08900f601c405d8dce811334ec03a81c4809f013c74b81e1003a1bec044809b89ea0962044c04f003a3942027c0f1009e08541ec8056809f022407883d90136138c027801d0df6002407d86dd06d20a2c09a81011aae01b406041018df62da437b91e50d520402060c6fb05160da46f580c100122d7c37b936b068a338209ac3d90df600244e88b6881f700240a74089843602ec004804f013603c400e81350dba0d3c27186fb049a083c1ec800913a209940b880fb19ea501c1018a611bb2122c04440f18136138c00e86fb0a0e03c4113414f8f623e32078c21b01e2026c027834f003a1bec28384e30012053c0048fe31b0608747ac806d23ae3862078c09b009e007437d8507001205fc10d80f082ff138c37d8f6f1f660d440a7c6dd049904d66c1806d01763862078c0bb02fd026e027801d0df6002478b86dd01360f6409a8ef106d20dd45b486f723ca1aa484a82a501e2202c96c4135803a013c37d80091e2e1b7404d84db041e0f6411a40c18df6142204dc6fb0a0e0304004814f1e2d013e00e804f04a6137c37d8369069a14245ac405980ee373a027c01d009e026c0f9813500b2137c37d82598a12089a02cc0091df608541ec86fb13a2016209ac6fb0012358469686dd026907ce05d821b03e5016626f86dd00b22f3a0f9c09b009e00740f941358a12137c37d813483e7083c37d84df0012480436e83d903e5064667880751a5d05c6541829316d1026e02784df003a1bec0048507013605c405d8191044f0da41458b58832300240c88efa82e3137c37d80bb1dda3de436e828b049904d65e7824d0dee0d1409a8a7a8137137c37d814f01360ab46fa409b84364802027c01d0012026c0b880bb009e01ec0c8c3e509be04840d4813187f600cc36e83e509be04c20b8c09b003a02ec03d8eec82631f3c0c885eb0f9208842a2884325e60e5204dc131003a026c0b8807b009a030c00f86dd07b20f2c26f86fb00e208d410c82271b7d08d600481f393a20cf20b8c01d00f65062098c4df003a1bec00485070262053e36e8bcf049a479484a8b4305ee2f32098c01d001204c405d804e8263007404dc00900f6458a027c07b1df500760278e97009e007404d93571a26007411a804f00fa39ca04dc171009e026c0a78d12813705c4027801d001201f41e583d903e6026c1f380bb1d9e04c479b8c530eaa1f440cfc4f1035105c60278e97003a067c9ab804f02e2344a0cfc04f003a067c7d68edb04b247d46be42599fba1aec37d82351f0e07f427393fe833f))))) (q (q (q (ReplayFast.packedGroup 6 0x13f40798c61005a0fdc1d08037020e0e5c8d789c326621bac1ac85830e91041e98b814720ba10740838fb11f5e07fc0cb913716da2b5c5d6851d04223d02083c3cd1d3638f474c86bd08aa047201bc02d07ee0e8463084fd01ca45e4232810d104e104c945913d020e014c0af83b31f96079401b90e70dca1c7c3929129021214f41cb8390821319d432585570b5d03ce0a3905d083a13f491080f3262e06040bb8fb11bf232dc65a8ed11f4207fc1e986bd00920fbc012845506e64a4c0608fb30b3e0ff437391350c022a54124810882ef13f40799317034a1acc74684fd01e648841e68e9b1c7a36ac0ff804b08aa0fbc0bb81270a46167c1268e5c834b3a6c0cbc6bd176506061cc8b6e81e703948bc8465021a03cc881417f8e8e1d2c75d935f05e1051e20c8e7e81b30364737412786e210641d540c18d7a0dcc22a82670f361eec3ed80c081b30364687411d8832146c0bb4109a03a270c2c08585207e09f204ec4fd021a4adc0738109013a057c38f84c68213116408692b7276a03ce04e945681b300c4910930e8063002c8fa803080a338ec0c38e36808339cc73c8e7511ae39b2018c0311a120144018800b001216cc0208c1f01b20f640798d711ad213fc36584d915fa034c6b1842906062ee2079cd13078a0dc42d98c1f1a324bf45f88d1b0f9e2a2427f80e7038a340c1cb8c750bce343206cc0310016002402085b3183e014406c8d6f1ad2359c20e939712ae2bf40698d63008f179c02340d98062344c1b880310016002402085b3183e014420e930701a64e5c68c89571a2234342f38f14814700840bd92fe80a300c468480310016002402080511ae235a426c8afd01460f6427f86cb17064ed43d08399149220c4087814715a62a4c3a340a39ad635a426c8d6f159603746b3939711ae114c6b189ef07f64b3c12a4051808200c4005800900a2028c68983c501b236746cd92fd11ae1f446bc87af021e474c6a840d9878a13fc97e81c51a2a1f441cc87af021e474c68340a395964e5c20e8b6f1a220e64032c17b021e0062028c031260d01066878031801600242d98041183e028c02880d30f56019473d80311cd5011e1b98f14806316cc60f804709fe0b0c068803103ea169c0cb40479ce616cc60f80d31cda0f2c73c85e71ce20dc402384530f8e4eb2069c027072e4fec2a940518146010400580d300ca39ec73584ff07b21b2c9da80091cf239cc00f83cb09b24f9c0e287d1073238e43aa810f01ae06d402840d38082002c004807d1cd6031c00f92cd20a21f4c0698f99081a3e3a069c01f018e4b3482887d307964bf2051d0ab00cb01f4020ce6f0082019473f800b1d3e13fc1ec86cb276a513c569851703fa0ed41c08415091e311c7e840659cfe018e8bd8e9480833a5c06980411cfe002c1e8801f00c603647f980651dba043c0518f5a81b313fc1da81fd0061018e36c845f01ce0fec90e8064808339fc00580d30446010474a80d91c790106013810910620e6403192290082071c74c816b1d19018e013810925d2018a069d30f1cdd028e0fc843880cb337466f8fed1f6a3f540048ff91fe6151c09c8f5b0382009c089944327d206dc4da81c7100a2f8486c851714fe01948f084a9035606040518bc080631b2c1ec8b5101a60692005c00b006239da002c4d308a60b94002881e819b4bdc8aa8ab0806300c40058e6f1c8e39ac03a802f1b49025603a8de6806303340058031012a4174738905d07920f9426986bd018e4b5419b40b7873202dc0798366816f14f405b8b8a81e73e047ba80f91cc502de28e84f6812b3dbc0178deb20ba3e1420c83d30d7a085409380951e661f7c7bd855520a206cc7c44031801639ec06681ad0402354c57e82090062043c10f8acf072e05fa018cafd004e354c104811d09fe3dbc7b6803101e610a4570821f237608e45dc40319eda0dcc0138c9b079201847ba817f0312510c9f48f790062071c2d085471d8e436417480b682ff3dd46a9820902fe3cba100c0b11aa504767b78d5307920f947b8845309a64b5408e41ad801600bc855400d80e220bc226400b801a06b4005854b1f62417499241e380fa35b2057c24b0fe23aec41b400b801a002c08c800b046a06b400680cd00fe01f457e836b015e01f40878d6317fe06246b785a106e6009ca2183c907ca00c40f18d208063039c22f8109020e3494670400b846a06b40068263004e080482e926317e600c403f8c6702420feca12800a840308d40d6800d019a080403f807d015e09746b84263846a06b4006826320ba09a603f80771b85098e0d68afc840307ec1008d40846b06b473f417f8a3a05fa0d6c235035a098c006802f00fe41746d04265a19e06a2131c235035a00bc210425d843e13fc26c8ae0846b01dc0d641c589b22e0a0d6c1ad005e36ac0398e4c802f168400b41ad805e36ac0068159a0ba0f02006c00d1d0e0564017800d02fb01dc6d94159801a3a6a078c41900420f3428f81b902b22cc418a82e4801b033400680f1038a05f40d6807f1dfd06b603b8dfb26ae3b4c22b804b004e352c1f281ad1f7a07fc2d08235042205a450f919911b6006c17380d10f9a020c3b5423583fe06b47de93571da6115c0258d4b07ca062c7d1942509ba14f44c193be831716849ab8ed3256a062a0bec1c501e2003406684d308a6) (ReplayFast.packedGroup 6 0x264032800d00d603fe0eb8c811e1a16242e093b080d701ac00b40b780ee005a04cc01714ae005c10e8065002e0264004905500ee05da04cc00d00ca005c311806300d701dc6d994491b4501960328171002d019600b806500fa3442032c099005e00249108017016e2b2c032806a803300640bd406b813248840178009002e02dc00680ff0c32044c0358d191a26140420e84190bde346a07fc099244200bc0048017016e037468c8d131a2a235c68640cb9a2a343409c8d06816f01f400b40998846005a035c4eb013100d620c8af8802f00d48fa80171cfd018e50f912d2332092405b40178196005c0318fe1006a1ae40ff90651ea2075c07f40638196005c37d80350daa1aec03581d7020e107454f825f00c501ae00b806b1d361aec3ec4017802e3a5474d80cb006a075c0ff86bd01ff041c20e80639902287c10885370b862b6200bc0171fca3fdca248f5a802f032c0068613020e018c7f08fe3002e3d42065c00d0c4600d42d680cb143e44a48cc833b016f039405b8b5681973a54031c06b00c502de31886410a7627e2035c1f703fe3d5a031ce5d15ba3a6a01ace7f00c6343a018c6290012189a014d22b28990036035800d006200741fb81f1001a47d40068031003a48840048029016e0034018801d244203fc00480351aa6356469f8647030d00d6018800d003a488457e80ff0062003400e80b7244200240ea945f07ce0422014c6fb20ce202c0b48213273e00d492d8195019600a46378b64814733b40c38cf680d700c400680ff003a028c035411b82f637b2051c00d24424154855406b801a00c400e922101fe01ac82e90aa80d702dc0068031003a488407f800923ea2bf403582f907c604249f987d10f5e028c03883052531028e0518d3e821308bc6fa40ff801a00c400e80ff0212488482e84228213003407f905d006200749108109261e33d2084c15901ff0034018801d244202dc03e80ff20aa4c1a07fc00d23ea02dc03b807d0062003400e922100122bf432380a319d902de0068031003a488421991f5001902be54d92031546413455a40a9879203fc3b983a9139102361f483e519f100de1f48cf2801b02bc73b80af006e003482e8d4b006202347b884eb015202dc9108de707d210143e887dd233206740728ec6815302a43e88031006e0034057808d20ba3dc42758d4b016e48846f383e9080902a60188037001a02bc0468f2f20ba3dc42758d4b21861f747b8906d040a16fc1d480c708f1023601b8031015e003482e8d4b0df6464408486d50d7208fc5e68501026200b42aa83f728860e8434b8be3049e432c35c8b9509361bec11f8c3f025e0fa420287d10fba067408d803b161226ec5408b0505a2023459180a916ce1d941a4876c8263417401886fb0d7208fc5ca839903ae39c408dd1991902034428b84808213464401b8031015e003482e81091ba637b401084eb0d6e0c140bd83a31661042601b83e9006e02bc01886fb001a417411f8d4b1d7d02be0188037015e003482e810900ee380491080b6821302bc01b8031001a417437d919102361b541a680771c4213c420c86bb17662f345ca810916ce274c1cb8be30d120a3208dd191015e00dc018800d20ba352c03b826b1c42008420c817b06fa0f8c1f387b51c1a38c43a6854f051a26b41c440af806e00c4006905d0df602bc36a811b289601dc05b9221021200b42aa94431bfe1a5c3448be2816f1bec05b411b801a417401886fb015e1b5401b919100ee1ae4084802d0aaa510c34b8be302361a2470f411b80621bec35c84eb179a08448cc8aeb216a09845b34109972a0e640eb8aaf04be053a057c0370062003403b80af20ba1bec6d39221016f139c28086fb28961b545e640afa0ba352c8c8807703fe02dc0578397083a0602057d22b015e46ac35b880d20ca41440d98e62816f02dc1d283e32876375a05bc0b71bae061c70440b7816e376c278811e816f13ac20287d108322afa057d3551bb50036057811b015e30fc01b80310df6003405b8d53193604240388de72442063c0c480d3019208e47bc81131eda10a4672410980621bec7ba868902120c440878de6816f02bc6849191261600da006c03700620f240578c3f001a354c0388de7004e488406480b701a63db459b87d70f9e20543e481310b4204ee258813b22bd04c60458de6816f0f2405b8b3702620202006c037006202bc8c8800d19de34fc27883e903c100368c88037006202bc0a3856500e2374c10384f11712047c006806a828f48ac19187b520a2132c3e980711ba60e6c0cf411f87920f8c4dc40af815e00dc08f81e282130e645c9904d02b902be01b8031023e4d240848afd05b235bc9a580ae823f00dc8c88422823b01dc674410980fa00de7378e9b006200dc82e841d020e1bec36a86b91765041e0a38e9481b348ac29e8bda806f047c73f91911b5500c60189221006e36dc01b811d1cf500de018922101b2369c08480d920ba10740189221021213f482e8037020e36b20c0c36d16dd0366084905d023a39c4084905d0062031c20e84fd01b200da0afc7b902bd05de1e28da91b6236d409c8da282bf0e2c8c98ab2823b01dc01b410980624884855803700624884211410786da03662728ba4806f39bc06c91f5006d03ce1c7933307fd00de74f803101b2417474a905d083a)) (q (ReplayFast.packedGroup 6 0x83c0128071043602ec1c183e70a8e023c1ce839f07da088402f91fd004e42cc00a854300aa117c95b836e80ab344c27d805515be29e418992231791026e10d84f11a35002e000800a80ab2c74536855b021a045c02a400b80161bec04d40ef841e18744d292810a2e06dc2b740eba3ea05d2074c4e509e634ca050c4f309ca371a019c3e710620fec01981290142016c40a93c4806300c460540d79016419c0de833b23fd02f62d0926d24b90196365861d00c9021e95b808709f6039c1ec80bd0c8a4ed206ac6b90291034e017802902f5032e1f483e50191031e1ed80eb21a248fc27d845907fa43f412d828507b6070c2d483f901d648fc27d90d101aa096c21581228173186c0cd40b7a3064eac89340a989b2437a04cc46b09da102a014c3e90051023e93e933e81071af41028a7680cf1ccc36a40658b4e4822018d0ad0061018e1e393e680ab19048d340418fba076201ac27109ca454c76c403187ca134c9d74027841e07ba00bc6bd079a148c93580170f6a0ea4a0a4017879a3b0a009d23305f603ba006c6bd09ca02a2000c0131cd600c48fa80131a12003401380170002034c1fd92cf021e004c01a4017802e0104009800d0062186473d8027244250e41e2800909e210143eb87cf102a1f247398e6d1cf2179c09d40418062002400b83c5004e48840098040806b39d472c8e3901ae10ea018c027232200c2013c0270063004c7354027804e004c006803120ba005c01a861907ba415473d823f00aa015c8478063005a0e5c8d79347033215fc2ca815302a24cc41de822507ee41ea031c0c7078a00fca058e58807f0f8c97c4035806241740138013001a000401a802d0aaa153c1cb91af007e39643128199039a15fc2c580ab018e10741c986850862439c31a86431cee1b5c2918b1b175e0c245aa40358026005c018905d004e003401a806301fe3962031c0631f2a43ec7c9406380421e2c7ed817a806b004c018905d004e159400685e50c2639ec36a8035018e10745b98aa70afa164c2cb8baf17622ed454f82cf028500d635c86bb1f25009e0098035004e354c8fa8013006a3dbc0138d5320ba3dc46f383e9001a188c03184cb0fae4cf2031cf770d7a018c797820501d216ea01cd42123a500d601a91f5006100d60138013006a41746844035801a188c0188063002e004c01a8df31f26040479d4035802639c4009878b1cb100c600980271a1100a61f38df4804f004c98640179cde004e01a8065004e510c014801720ba0034000824700622ffc01c8029006a009c88e801720ba00c46b7805d064e01940878d6317fe05a400d8083048e003400093e90c4635ac0db8f290b4e084c405801302660b9c69087a10a2e115c2b78807017100c603e8035048e01940139443005200340008cb7006200e69f5818f03ae15f405580391a4a418a018c029006a48847d68cb700ca043c0138169003603ec123911d2886005c006800100624fa431184ff038e3ca4109880b21b2004c75d81fd14cd00a60328029005e4e7c00b8029005e0f64032810f004e003401893e909fe1b2c0e393b5013202ac013944302d2091c2d3821320ea4722014c0170052019c05b4029802e00a4033c0172622019401783d9001a091c2d38213273e202c09980310b9213fc8ff81fd16a1019600b905d001a000401a8027244244741238065011e4fec8f980d307f6090c0188623037a477c27f86cb23fe0d7c0338d0f015b344c26c8224811f00d40478065002e4174685800d2442009c88e87ab005e1864014905d2442346c013911d069a0f1468c8d071a1a344c2f384db035210a401086dd0fa21f5c3e792a70f5e1f9c95a8451259a1c4c68181bd082a1acc0738f20811f005c032905d1a16005c82e80352442009c88e8065011e0f140658d18811f35f46b28d451b0635cc6bf851f037204d2032c07d00ca39fa033c29b26ba0a5416986311515019603e8035001a000403280d307f64b3c0fe83b502f23a62032c035004e00340328067048e0004624808f0afa165c07880ad015600e4692911281e30264006408f801a000400b86191892488474b8027223a3a7408980f1023a02b4055808e823b488474b804503be094474f834d0dba2d4a078c00d0c3203c40568251015602b4013911d244218640898247000204742e78a331892407208ec3d9276a047433f8cdf09b60ef208ec5a707b20afc6928afb1fd605145318b5681e34884006804503be16541288161249e268a033c01700ca003401886cb09fe0f6401a81fd07322d441db806680cb00d403e91911cfd00d600b803500ca02de82e811c80d7039c17692cb2409019603e8035802e4c3c014d05d1a1d005e0149221006a01ac7db802700ca005c00691f5223a352c15786231f7a062ca128fa280d701948fa806a8133009c9a38399245101ae00680351d0e00a4910802700ba019400b8001223a188c9a38227015a02ac99d8cb91a4900d603290af005301948fa8099016e0194035802d002e003401483970aaa46bc9a381b70afe10749988393075a0fdc86b805500ae08b40a981f502ca00d417f8adb1bb500a6006862300ca005c05b80631b5a00a47178de103ee0084272817b074603c2014c1ff15ba00a4731880d20a206ca084c02128760e940bd406b80d6026652b801680d701948fa8017043a) (q (ReplayFast.packedGroup 6 0xbcc07e8011228600f40a990fe802307440088385032a14dc2c482aa80a7085c07e400d802a014c823800d001e035409080df05ba445c05540df81be077487d8a1300ea0c8206fc075062d035600a800d01aa037c10286bd04820e940c340dfa36e02ec6d1831f1c6d03560978053208e044a055c0750595014e0068015001e02ac06a820d00a6034406f82050832005a06fc6bd24563914276848081b3038472240d5a456035481e90fb040a1ed482884cb0fa6037c03a80d881bf02ec05082ee81b3081478e82c9200a3c7a06ac31700ea3b9a055c53d001a48ac00780ab083a139420c8ba309fa2842055c015025e00340078113005a45ac14a83f7074214f4915820d00a6015c07283b1007a029427e81550daa2c4c55b8ac306122ba2052c1c907ee00b41d0825300c2024401d901d075e03ca048c3f7005a0e84129806125c605842628355085a20ca01ec3b122d6094c030803d0156054c0a8814504f63f2c26292750149003600a800d011304c401b4083953a0eb410b91bf03a2094c03080fd073200b41d0914322d6054c0a88145025242dc13d83431f95014603a8efe806f085c07e801b825a0e62006c0150036020c01b9047024201d4129827301c20814006403789ca411c044819d236e02ec01b80508113411c0ee83c90fc6410426587d51db23cfc50982711f51020e00d90470176003c6fd80750225006e00d84e501760f246d383e9080a454c02fce850106396a01bc3e307d237da00dc00f1d010056007801501da006c0748089006e153c35e800f0592142c06f4037817600dc02f408981761af4044864700be411c1e481eb0a362b349d4405f8792048420287d10832010200ac00f0036047400a854f01aa0ff42f2812f07be094c24d92b3046e0b240f38b7d0a7a03ec36a86bd160203645e381bb096612d45ee8bbf14fa0cc4048805f045608a408240d5a5660b246a380d51b1d037e00792b305922df429e86d5178e05242758d50806f0f8c01b4015824604741fe801b001e0f7c1298061256616b411b82c903ce056c36a86bd0266077430a9389024a037c8ad82810aa2441c25e84bf06b6443400a831a82670e645be853d1719048e08e812f2566044a08ec01b001e047409681351b1a43ec6a3411d8036003c091811d026604c409ac0bb0c8e0062099c12f0262044a08ec39902220472091c0bb0792159428d83990222045c29e86bd171a2e2c36a873309ca2e02088c1d1021f4ee41058a168037003c1ef8d67003635bc95981d31a82348410280db0019006e6b3810f00361f42087c0bb19e20fa499e8d668037006c01690c304e2048c6a0401b9ac602ec67883e90792139499e808f0fa235ac861827102623502007c00f00360f6c17140b380ea052a00dc11125ca043a007c00f016604cc00d8135005e04ec02cc07f00b104ee77d807501ed04d6783807f1ef1006e08c8135005e0f6c22c926300ae07d409d802d07ee06c48a581e9003649d45a283950aba2e7c15382888277048403f80751712374a09ac1351dda01dc09f8dc2826b01fc03a813f1bcd04ce00780b3026904460078133001e044209ac111026700bc0ba41119a5e030c03f81a681674b9408880b3025b00b409141118176003c044800f0322044403a90fb19d9044687d8d2a816702cc522810f801e0682059c00f25ca048405d8d39035e08145c48088801f0004007802d07ee0e840878f5d016603fe016825300c20744a21823b216d02ce087800f0a9e000482e92210a7a0b2407f8b7d1eba00b41fb83a104a6018409680b306b609dc5c58eb50ab20e3415f8111228902ce7ae802d07ee0e84129806109f604cc0e48833203a02ca099c2370b5a3d7401683f70742094c0308281026640742ac911282670fdc27d804502c20f0c24c914c825b00b41fb83a104a60184899801502da45ac80e812d057d03fe6a08cf1263635c410283e90d7203fa087c001001e00b408783972059043e000800f005a043c091c123228504a60b3936d0b824ca2087d05d021e35ac08ec1291cc5003e000811d001e04c610593b904f2048c8a3915c801f000408e81d127d2003c95b8011016f07449dc820b016e190428891c8824707449dc820b0b82449a08ec12f08d6044e09080010226047472f81310266285400083fd1f72048c83286b90d660f5c8004133a44200046b38d8919ee35d430a811f207a03ec267815f0f5904c608e83fd0002159429e8131026600845d087b50996048c83286b307ae401475441338002147410282c9041a1b541588ae8826300046b3903d0f6a132c1648d8f040a4012091c1f500ae014c1d98a20823b0474102811d0002417409190650d661ae41eb8d1a8247417468541138242044c09181311cbe04cc1028135027300040ee906517121ae410682d5200504d6000820503ba3ef416c8fbf041a0b52099cfb921f63ffa098c0011ace36346c48d751a8e047c5c481dd01f607d416a4123a0ba000408e812320ba35ac094cd99167e2e22091c1dd1a163464686811f171213c40fa82d51a35047682e8d06822f045c6a34113824248841e481131cbe3a047538dad039e3a3a08bcd671b1a33dc0e78d7482270484087d05d1a0e08146858d19004230d2086c001039503fea1e81a281f7139419740f186c205fa075c3c91681015600080ea804f) (ReplayFast.packedGroup 6 0x1c8c893a3002a002c00180231caa0bcc54e83db237e034400380031ec6004400782db1c82001475540118022020a011c0031a2d002e00580158006000477c400b8016000c0039191002a0fa46d94015800e000c0bd80211cc9002e001800b1b16003e00182c48017000c72a905d1a2d001e74380038006001c00580b10006064c003400b80460002003c00700fa000a003c00300f6001c005800d9dda02ec6e1400b800e000405d8da6800f01c4001c00f0006155400a8031001a001c0078003005200fc108805703ae320429785371e1a434c9d892bd001500c603a8003000e000400785550241000e00680070002003c0188033006e01fc09094251b86371c0018dc8806f00cc018800d000e003c06580c9006e01048c880210235010601f8de71ee2022c2d08043058d00fe0008121284a3702019c031001a001c014800f006601fc006800f0052001c01880330192138401b803f0082464408f91c501ed01061ed8de7018a3de201fc029000e081400680c90792168473583712322148c92e880918ea3baa01bc2732322374a019c001079204842a794251b82370c6df8dc91b9e0dc42d09253101231d402d40318066001c00780370062153c01f8075000201041f4804900ee0dc400083c91dc23bcc291820508a602f201fc075001e00c42a78007000200fc020c0771df500fe0148007006600dc1f48049000200fc03b8ee0807f0dc400083c90a46081405e845700b500de03a805d000200d652b8eec80670034003807500ba00da018c10d000f003c098800d001e00a40188033208e02ec0b78007007e048427081dd00a200d402f91170081017e5098324806b02ec066803480a34b94014403f817641740ee803f142636d2020ca13064100fe05d8003006b43ec6ed400783ba02ec6ea8035007e411c2d0812109c202ec6fb8373079210a497e84ad0f9e36ec3dc9263241e01040038ae4806b02ec0ee905d1bf6134c01a803f9426380a01ac3c928a609c2019c0bb03ba37f418c90fb142638aa018c00f02620034014800f208e00c401980350396411c82e803f00a2085482381dd14263f5a028c0031e9900fe07c905d03ba284c0018f60806b411c0e581dd006200cc82e80350f1607745098f64806b284c7fd40338062411c01981cb01d6000c82e85e5208e3d341028138806700c487d8e60806300c4019904703ba03ac5098fa8806700c40ee8a131f8900c6018904701d639f2018d04701760f247a28fa500a2417401a8fb68053342c8c893131a164644014807519d100a6006800f1a1646440148131001a342c8c88030805334d4046813103ba352481e90510fa6068c6ca8ce705aa07d45c493a6801f00340079191005200cc01f8075084d00fe006800f005200fc040803300024644a0680010a36017c6e08119027a371a040c03f07ca00cc8c8808109c201d40f0807f1ba50206000814c80bf0004059405ba4c638d201fd191006600dc03a807f019100de0009402806700dc02d803325ca0f9402f84d3007e078406c405f87ca397c72784e103c1016e01991911b5e01d4728403380660bcc0b480b6806700cc82e800307ca07cc72f4033806e4174730878b1d4100a60079191262600a400d8110805300a40079191001a00c604683c909b250a42024029801a344a00ac2530002105a007c00d001e0054014825300020f2403f807702423c046e1883109b24bf407a87d7102a00cc77f8031084a016c12c403382422fcc1e483db24c6025c0198f068053094c00083c900fe01dc7808ee30216370c97e81fb0fa2430c8da92391e0d00560078253000201fc697400f801a003c6858015005a0f24014800101263dcc77680cb1ee2101403a87d70f9e379c40a87c9106203d44e5842500b60202028cf0100ea37f2020c0511bf500a600a812d005100fe35e8140805302ec01483e507d237f2014c029079210143e890c300be3a02014c4e509b23eda00ad2e51cd5003e00683c9001e005405d92e502de00a46fd8dfd1bfe37dc27288d708a610a470192a725fa1b6c3e787b9070e495411b85ad0a8a280a014ce7d07922d047414015873201841e480d51ee6326c7b688d716823de49a98de6801f0f246a98d631ad202ec5a08cf0801b00a403f8029001a003c0508015005e03a4279802f00ea0c1401f854f0aaa034c0108dd2807f00fc0d480410fa100a6006800f01420054017800102420fdc5a284250052037c09080770aaa0402014c0010242153c77980990052106499e80fd0fa646f43e583b8802b000404a801500fe012ea128120802b005404a84e5093609d4a128ec71eda012c22a837315e6022a04ac00104d2000404a8eec81430034055802f01e6003c05080ed00fe00bc000940d005e146c27683c900ea0c141bd87b50f66132c82082a281db003c00680f3015600bc07680a181be4c4c0828001281a0f2403b80a1083206cc3d9905120821f4c20283a308f64662082c0011de602646e08ef703660fa413240f3801a02ac007802f01e600bc082807f020a13b403a91171ba5041600080fd00ee04060848dbe81fb000477081011b8103ce06f80ed80fe03a603a8dec81bf00049fa40ab801a02aa06ac001024201fc7ba40ab815601fc73540ab8002392200ac0011dfe01fc7b8400d802a02240064011953a0eb410b91bf03a2)))) (q (q (ReplayFast.packedGroup 6 0x2e3c00340058016000c00480050176027a002c00b000a000c0048cff043637d2006c00b000a000c004806f1c05002e007807b001e00340058015017600040268172802b003c03d800f00fa00540058007017600040908397158210941fd8185000a27f400783cb07ce000c2d98c1f0b4e4e7c0de8ee108a2117c7e88e35026e314c73d87530dba137c8fd4015801602ec000800f000601f400a400d801e01ec00580bb0002003c002807d0019002e007807b001e013400580212625002e0058003000e4e7c00780051b8637ec6ea80010c36077410780e309ca0a0c10189f102aa2b82005c00f00f6002c007804d2626008424d800307b2001c0028dc30002186c032804f1c09002e007807b000a000c0058001006a3722005c00b0043076c003400b800e0014614800b1b85004e0008d04801f000c8fa801300fe003c05d8d088027003c05d80010096001a007c0130062003c09780c28027008401180030436001c1f3939f006d003e010802307ce0014007800119d6004c019400f8042008c1f380050006086c6758cf7001e00da010c02100aa000a010c003043600e40038021208e07b2010c023000a000c10d80070b3a33b4010803909e6186c1ec83c51fde3b6201cc005007200046d040398006001c002821b17da002c6754007800e00e401d80bb00f60004001800900fa3bea01dc003000a001c0048db4807300e4003803b007f01fc05d8001000600248fa8d3a807700e405d80070006002404f4039800e0014001800919fe086c00080591be9004e00180010025008e52b80050006379c10d8cf0800f001c03e800700fe008c003825300020f9c01c8033007614546824033800200ca01cc00704a600040908039007e0fec06b8002807f0014001905519d500e6011800704a6000401d83c5000604ac8fa8d351a6e00e4695403b800e094c0008005006233aa011c00700fa001c129807f0002008a003c007007e01ec01d403f808200fa01dc03b1a1100fe003803100f600fc1e2803b000e357408a8d3e80834154001403f8076001c01880848077001c03d80bb000a000c10d8ce8800f001c014c0011c8d00560958ef4800f00a40038014806f001405140158006086c05d83e7000a0054a2f8dac802b00146744007800e005400180050176086c67583c5006e372497e87d10f5e0c8c28b8256806f000c01ad1c10241005600280bb0006086c090863d078a00d46df4007800600540e882190036001c00140158006086c00280bb0c7a0f1400a8da3006b474c82887d327e64bf400183d90176001403291c11c590056001821b000a02ec31e83c51b52368c27c88d7099e13c46d78db7013a0052014c0bb000a369a00ec0030012000477d400580ea0012009c0090025003e0019055273e08640e883c708d6006407d933500c61f443e987af0f960dec68a8d1b0a2e113c1c280a722850016002805d00064154989800f025a001200cc61d2501003e002800320aa0174090931303a208649cf8399000f44e4913400580ea01c4018800f000a001c02e80c2801f00140038003043634bc1e28d2b1a6a04841f484d903521f443d791d3208e34da003c007001e000c000821b005200641cb861b083a4cd45b7401987d2000c000821b000e00a405480dd080a1f443d78019004200da00cc0030002086c003802907d20062003c0030002086c1ec80350c36007400340358006000410d8009006a35bc6a78d931b320f1401081bf1b3a000c000821b00121b2c30e836109fe1d1c3a591e526ba02b201ac0030002086c01483c507b2019401a8021007600fc0df8d14807f0f1401c8d9a80770f146c88d95094e474a01ac0030002086c683400f8006000410d83e9001200d401d800f1add00ee0018001043600d406e803b01520fa401f8021080a1f443d7933506f900fe0248d631ace011c6b440358002000c004805d080600d430d801d00060f6410d85b3183e02e40328c148077350c5a08d48806b00d401d800307b2000410d806500420f1468d8d13037e2d046bb403b806a000c000821b078a0f641f480091cc6350c6a48d4f267e023c3e084df0e9a03bc6a840358006002402e84030002086c2d98c1f17fe358c6b480b90006000410d80091ade0f646b5933f0f821efc3a687eb037a03bc22f8d711a42137c6444033831a00c68fa80028047000c8fa8d2e800b00141f4805d000600c40118033031a086c01a807701f900d603b8ef280670014018805d0065008e01180048067000c697821b006900c61f48023005200cc0184037a3a60df420c8d88806700840018001043603741f4841d266a0df482887d3080a133c07d861d06c22dbc019820f250100ce01d80bf012100c600180010436006600c8d468053000c00080278436342a011d1c100050056365861d01e100160028120801f000c004823d1a9d001600280030002086c5f8800b8006000430d81dd0b66307c1079048800b000c0048001043600141e283e900ba002c00c81171b11002e00080030436003c0058d0c801f0004001821b00123462005c001000a0f14001821b07d2002c0478d14801713c400183d90002086c003c0651a350016001800104360e640048d6f1ac635ac99f87c10f7a1d343e9840d1ace0f640cc80ef0136009a001c003000e46440be80072322000c6d98075002a) (ReplayFast.packedGroup 5 0x1bc001841d239900960098001025e0174006804d0052179402c8087002208640e88019015e0014012802d228630648e5802b02a6055c13d936b009e1b74344803e8057000410c81d10032179401584db0dba1a245e9936b15fd00ae000821903a20064027402587b2000487a821903a207042f2840327d2016c1cc8f2b00560e1402281830a72171403581b10072446a009c00500a9004602c812f0022013400680050002004c8df82f301a2024c03f83cd07ea01242d086bd024d004e0008011025e0134006802500b1004602c85f306e204bc02e800500920044032800d0116134420c85a10d7a288a008d3a30001001602e812f002600140088000800b0014097805d0026000410d804d001a00968db809100fe106400b8030800b01740978013009a00341fa80490002086c03185a1007a411c8db80050086009406d808e807b04bc02e801300020134006821b00c61af401b820507a6168402b905d0a7a017c28e85bd10121ee499f800524aa465c10683f7005a0ec40728ae915ce00f403380a4811f0f4c0604017840a005a035c56502d5004e014801300d5021e2b28c19000101ae0148001025a00040e88399021d00a6014800b006200741ea805908324b743db875d012e188202dcc1900bd00fe5468a64805300fc0148001020500fe01f856508d6003460c8058807f4c4c04a803108d6003404e806b007e023c02d406b88be039c1dd80830406039c22f921d0bca0164027851f0646091434487b50fce169c107808700d6015437884db0dba2aec1838714813b11ac006809ba746016204ac03108d60254006405b8406091402d40958106080c04a824500b10266006800b25ca01cc02340038006041a04bc0030671025600183b48127000c9f04069800601a2048c003262d023e0019406811b000c6c1408b80063602042c0031a45020e0018e988103000c667407f80063a6a03ec0031f1501ee0018f8c80ef000c7c2407580063f82038c0031fbd01be0018fe480cb000c6be406380063ec202fc0031f5d016e0018efc80b3000c73f4057800632da02ac0031d2d01460018e9c809f000c74f404b80063932023c0031cdd010e0018ed08083000c7c4403f80063c4a01dc0031ae500e60018cc8806f000c7a0403580063cca019c0031ea100c60018e5c8047000c6ab4021800635fa00ac0031b55004e0988000801b000c0068253002a004c82e8e4c801b003400ec0031d2900560018f0f001f094c000400d80160f6c92a80288017000c687400780063eaa002cfa10007001403e8005001600fc00282530002002c001800900b10016006800b000a001c03d801c800f)) (q (ReplayFast.packedGroup 4 0x85c0e893c101fd001e009801f076600440008071000e146c11b9175041a14f4019841d0006081456a401f80224954000401b8026004407291970001006600d801380220004005805d0135004602580110026007c10d80730031007e004801180e6004200cc00500f50046023801125ca004e036800a8023004403b806d00b20044011807d083213a407086bd002e120401a85170a3646e40204011803a01640098011000a0142008c07f09d2106450a80110105004e0368005011a016420c84e900da0f7c045801300ca0a1c01d854f0031004e05a81d30109001600280730025006e235804d0131004e023801300da0012009c0130112002a00cc021002300440d940138016016400c800509d2106410d8031002601fa00cc00b00b20264019821b21f601d2009d26b00231ecc82081d8801b48ac35e8480800b012c000800500220034009812f00ba0134014801909a2114c026846b012e006c00f83768037419c119825300c2086402b81d1273e006c0b14019a0ce08cc118825300c2086404081d1273e31040b14013800200342358011000a04bc02e80130832086c0148065043213440e8939f003201a40578501083a2e9a009c0270021003602c812f00ba003402680290022001404380010432074400c80af002600940388a690a02) (q (ReplayFast.packedGroup 2 0x12a001c00500a2002403f8011001e00440098001000e4acc0008061018e46dc00e8091006201640018016800f004c0038011142a0002003c01b0032004c0088001000e014c00f8398800f00440008013000e1af48cb91a9046e0834068938d1d76033c28084e70daa00345718205006d007e1fc802d0742) (ReplayFast.packedGroup 0 0x3002a02ec0008005005e0162002c00523ea002a002c04700f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33284 : (runProg 6 (evenMask 217) (s33284,get4 s33284 0) p33284).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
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
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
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
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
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
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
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
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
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
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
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
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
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
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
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
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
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
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h30 h36 h44 h56 h66 h68 h74 h85 h94 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s33284 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3789,Z7839,(R u1 Z3 1)⟩,⟨Z1111,Z5112,Z1111,Z1111⟩,⟨(R u101 Z2000 101),Z6066,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2853,(R Z7134 u98 98),Z2853,Z2853⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),(R Z4176 u56 56),(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨(R Z1252 u72 72),(R Z5308 u56 56),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2355,Z6356,Z2355,Z2355⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7251 u10 10) u74 74) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z747,Z4436,Z747,Z747⟩,⟨(R u30 Z1509 30),Z5575,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6900,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3268,(R Z7448 u98 98),Z3268,Z3268⟩⟩,⟨⟨Z910,(R Z4677 u56 56),Z910,Z910⟩,⟨Z1737,(R Z5768 u36 36),Z1737,Z1737⟩,⟨Z2681,(R Z7013 u104 104),Z2681,Z2681⟩,⟨Z3515,Z7656,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1148,(R Z5144 u56 56),Z1148,Z1148⟩,⟨(R (R Z2168 u74 74) u98 98),Z6121,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R Z2906 u104 104),Z7160,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4240 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1377 27),Z5390,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2389,(R Z6462 u104 104),Z2389,Z2389⟩,⟨(R u121 Z3132 121),(R (R Z7278 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z770,(R Z4500 u56 56),Z770,Z770⟩,⟨(R u27 Z1558 27),(R Z5639 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2558,(R Z6922 u98 98),Z2558,Z2558⟩,⟨Z3295,Z7480,Z3295,Z3295⟩⟩,⟨⟨(R u27 Z941 27),Z4912,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1878 37),Z5793,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u37 Z2703 37),(R (R Z7038 u10 10) u74 74),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3602,(R (R Z7733 u98 98) u104 104),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3890,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨Z1184,Z5169,Z1184,Z1184⟩,⟨(R u44 Z2230 44),(R (R Z6188 u10 10) u74 74),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2939 121),(R (R Z7185 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z650,Z4304,Z650,Z650⟩,⟨Z1394,Z5452,Z1394,Z1394⟩,⟨Z2427,(R Z6562 u98 98),Z2427,Z2427⟩,⟨Z3186,Z7314,Z3186,Z3186⟩⟩,⟨⟨(R u8 Z795 8),(R Z4564 u36 36),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u91 Z1596 91),Z5688,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2592 u98 98),(R Z6949 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3311,(R (R Z7523 u98 98) u104 104),Z3311,Z3311⟩⟩,⟨⟨(R Z1014 u4 4),(R Z5063 u36 36),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5828 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2778,Z7070,Z2778,Z2778⟩,⟨Z3649,(R Z7759 u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z326,Z4112,Z326,Z326⟩,⟨(R u8 Z1215 8),(R Z5189 u56 56),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u101 Z2313 101),Z6302,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2973 121),(R (R Z7210 u10 10) u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u30 Z687 30),Z4364,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1428 91),(R Z5490 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2444,Z6656,Z2444,Z2444⟩,⟨Z3234,Z7399,Z3234,Z3234⟩⟩,⟨⟨(R Z828 u72 72),Z4624,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1652,Z5741,Z1652,Z1652⟩,⟨Z2645,Z6980,Z2645,Z2645⟩,⟨Z3384,Z7555,Z3384,Z3384⟩⟩,⟨⟨Z1037,Z5086,Z1037,Z1037⟩,⟨Z1958,(R Z5865 u56 56),Z1958,Z1958⟩,⟨Z2804,Z7092,Z2804,Z2804⟩,⟨Z3746,(R Z7805 u104 104),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3810,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u30 Z1115 30),Z5118,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u57 Z2067 57),Z6080,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2857,Z7139,Z2857,Z2857⟩⟩,⟨⟨(R Z455 u74 74),Z4184,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5354,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2368,Z6368,Z2368,Z2368⟩,⟨(R u44 Z3069 44),(R (R (R Z7255 u10 10) u74 74) u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z752,Z4452,Z752,Z752⟩,⟨(R u30 Z1513 30),Z5587,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6905 u10 10) u74 74),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3276,(R Z7452 u98 98),Z3276,Z3276⟩⟩,⟨⟨Z916,Z4688,Z916,Z916⟩,⟨(R Z1787 u36 36),(R Z5774 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2685,Z7023,Z2685,Z2685⟩,⟨Z3542,(R Z7663 u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3862,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1170 u21 21),(R (R Z5153 u36 36) u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u44 Z2175 44),(R Z6132 u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R Z2911 u104 104),Z7164,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R (R Z586 u4 4) u10 10),Z4256,(R (R Z586 u4 4) u10 10),(R (R Z586 u4 4) u10 10)⟩,⟨(R u91 Z1381 91),(R Z5404 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2401,Z6476,Z2401,Z2401⟩,⟨(R u121 Z3142 121),(R (R Z7282 u10 10) u74 74),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z774,(R Z4516 u36 36),Z774,Z774⟩,⟨(R u27 Z1565 27),Z5656,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2564,Z6928,Z2564,Z2564⟩,⟨Z3299,Z7484,Z3299,Z3299⟩⟩,⟨⟨(R u91 Z971 91),(R Z5020 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1885 37),Z5800,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2738 101),(R (R Z7044 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3619,(R Z7739 u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4056,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1189 85),(R Z5174 u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 Z2239 44),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2944 121),(R (R (R Z7192 u10 10) u74 74) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4320,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1399 27),Z5463,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2432,(R Z6572 u104 104),Z2432,Z2432⟩,⟨Z3196,Z7334,Z3196,Z3196⟩⟩,⟨⟨Z807,(R Z4580 u36 36),Z807,Z807⟩,⟨(R u30 Z1610 30),Z5692,(R u30 Z1610 30),(R u30 Z1610 30)⟩,⟨Z2616,Z6954,Z2616,Z2616⟩,⟨Z3315,(R Z7529 u98 98),Z3315,Z3315⟩⟩,⟨⟨(R u68 Z1021 68),Z5067,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1908 37),Z5845,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2790,Z7077,Z2790,Z2790⟩,⟨Z3666,(R Z7764 u98 98),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z4128,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1229,Z5215,Z1229,Z1229⟩,⟨(R u101 Z2322 101),Z6316,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2977 121),(R (R Z7214 u10 10) u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z706,(R Z4384 u36 36),Z706,Z706⟩,⟨(R Z1473 u21 21),Z5497,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u44 Z2448 44),(R (R Z6884 u10 10) u74 74),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3246,Z7407,Z3246,Z3246⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4640,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1656 u94 94),(R Z5749 u56 56),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2651,(R Z6996 u98 98),Z2651,Z2651⟩,⟨Z3443,Z7563,Z3443,Z3443⟩⟩,⟨⟨(R u85 Z1075 85),Z5091,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u37 Z1962 37),Z6029,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2824,Z7109,Z2824,Z2824⟩,⟨Z3752,(R Z7809 u104 104),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1127 85),Z5131,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u121 Z2109 121),Z6094,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2889,(R Z7146 u104 104),Z2889,Z2889⟩⟩,⟨⟨(R u27 Z531 27),Z4204,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1307,Z5368,Z1307,Z1307⟩,⟨Z2377,Z6394,Z2377,Z2377⟩,⟨Z3100,(R (R Z7260 u10 10) u74 74),Z3100,Z3100⟩⟩,⟨⟨Z757,Z4468,Z757,Z757⟩,⟨(R u30 Z1517 30),Z5601,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u121 Z2519 121),(R (R Z6911 u10 10) u74 74),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R Z3285 u56 56),(R Z7463 u104 104),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z924,Z4704,Z924,Z924⟩,⟨Z1814,(R Z5782 u36 36),Z1814,Z1814⟩,⟨Z2689,Z7027,Z2689,Z2689⟩,⟨Z3568,Z7674,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1175 85),Z5157,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2219 u108 108),(R Z6140 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2931 121),Z7170,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z618,Z4272,Z618,Z618⟩,⟨(R u91 Z1385 91),(R Z5421 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2407,(R Z6534 u98 98),Z2407,Z2407⟩,⟨Z3155,(R (R Z7288 u10 10) u74 74),Z3155,Z3155⟩⟩,⟨⟨(R u8 Z779 8),Z4532,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u27 Z1572 27),Z5673,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2574,(R Z6938 u104 104),Z2574,Z2574⟩,⟨Z3303,Z7503,Z3303,Z3303⟩⟩,⟨⟨(R u91 Z980 91),Z5026,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1891 101),Z5809,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7049 u10 10) u74 74),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3635,(R (R Z7745 u98 98) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z272,Z4076,Z272,Z272⟩,⟨Z1199,Z5178,Z1199,Z1199⟩,⟨Z2276,(R (R Z6222 u10 10) u74 74),Z2276,Z2276⟩,⟨(R u57 Z2948 57),(R (R Z7197 u10 10) u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z671,Z4336,Z671,Z671⟩,⟨(R u27 Z1404 27),(R Z5470 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2436 44),(R Z6614 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R Z3206 u94 94),(R (R Z7354 u98 98) u104 104),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z815,Z4596,Z815,Z815⟩,⟨Z1626,Z5705,Z1626,Z1626⟩,⟨Z2627,Z6958,Z2627,Z2627⟩,⟨Z3341,(R Z7540 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z1027 68),Z5074,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 Z1912 37),Z5850,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2795,Z7081,Z2795,Z2795⟩,⟨Z3690,(R Z7773 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u8 Z357 8),Z4144,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1236,Z5251,Z1236,Z1236⟩,⟨Z2341,Z6336,Z2341,Z2341⟩,⟨(R u121 Z2981 121),(R (R Z7232 u10 10) u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4404,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u30 Z1501 30),Z5507,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u44 Z2452 44),(R Z6891 u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3258,(R Z7426 u104 104),Z3258,Z3258⟩⟩,⟨⟨Z883,Z4656,Z883,Z883⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5758 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z7000 u98 98),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3464,(R Z7646 u98 98),Z3464,Z3464⟩⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R Z5098 u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1972 37),(R (R Z6036 u10 10) u74 74),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2831 u56 56),Z7114,(R Z2831 u56 56),(R Z2831 u56 56)⟩,⟨Z3763,(R Z7813 u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1134,Z5136,Z1134,Z1134⟩,⟨(R u44 Z2128 44),(R (R Z6104 u10 10) u74 74),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2896,(R Z7150 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u91 Z548 91),Z4224,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1357 u74 74),Z5382,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2381,(R Z6454 u98 98),Z2381,Z2381⟩,⟨Z3105,(R (R (R Z7268 u10 10) u74 74) u104 104),Z3105,Z3105⟩⟩,⟨⟨Z761,Z4484,Z761,Z761⟩,⟨(R u30 Z1524 30),(R Z5616 u36 36),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2547,(R (R Z6915 u10 10) u74 74),Z2547,Z2547⟩,⟨Z3291,(R Z7467 u104 104),Z3291,Z3291⟩⟩,⟨⟨(R Z933 u66 66),(R Z4720 u56 56),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5787 u36 36),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2693,Z7032,Z2693,Z2693⟩,⟨Z3575,Z7680,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3882,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1180,Z5162,Z1180,Z1180⟩,⟨(R u44 Z2224 44),Z6162,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2935 121),(R (R Z7176 u10 10) u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z643,Z4288,Z643,Z643⟩,⟨(R u91 Z1390 91),Z5441,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2415,(R Z6552 u98 98),Z2415,Z2415⟩,⟨(R u30 Z3173 30),(R Z7299 u104 104),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R u8 Z788 8),Z4548,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u91 Z1586 91),Z5679,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2585,Z6943,Z2585,Z2585⟩,⟨Z3307,Z7508,Z3307,Z3307⟩⟩,⟨⟨Z1002,(R Z5043 u56 56),Z1002,Z1002⟩,⟨(R u101 Z1896 101),(R Z5819 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2774 u56 56),Z7056,(R Z2774 u56 56),(R Z2774 u56 56)⟩,⟨Z3642,(R Z7755 u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z4092,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1206,(R Z5183 u56 56),Z1206,Z1206⟩,⟨(R u101 Z2304 101),(R (R Z6232 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2952 57),(R (R Z7203 u10 10) u74 74),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z680,Z4352,Z680,Z680⟩,⟨(R u91 Z1424 91),Z5479,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2440 44),(R Z6622 u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R Z3210 u94 94),(R Z7371 u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R Z824 u72 72),(R Z4608 u56 56),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1642,(R Z5734 u56 56),Z1642,Z1642⟩,⟨Z2639,Z6976,Z2639,Z2639⟩,⟨Z3376,(R Z7544 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z1032 68),Z5082,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1939 101),(R Z5857 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2800,(R Z7087 u104 104),Z2800,Z2800⟩,⟨Z3727,Z7789,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u8 Z367 8),Z4160,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1245,Z5293,Z1245,Z1245⟩,⟨Z2350,Z6344,Z2350,Z2350⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7236 u10 10) u74 74),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z728,Z4420,Z728,Z728⟩,⟨(R u30 Z1505 30),(R Z5550 u36 36),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2464,Z6896,Z2464,Z2464⟩,⟨Z3263,Z7431,Z3263,Z3263⟩⟩,⟨⟨Z901,Z4664,Z901,Z901⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5763 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2677,Z7008,Z2677,Z2677⟩,⟨Z3509,(R Z7650 u98 98),Z3509,Z3509⟩⟩,⟨⟨Z1107,Z5106,Z1107,Z1107⟩,⟨(R u101 Z1996 101),Z6054,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2839,(R (R Z7129 u98 98) u104 104),Z2839,Z2839⟩,⟨Z3783,(R Z7817 u104 104),Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3792,Z7842,(R u1 Z4 1)⟩,⟨(R u30 Z1112 30),Z5113,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R Z2009 u104 104),Z6068,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2854,(R Z7135 u98 98),Z2854,Z2854⟩⟩,⟨⟨Z406,Z4180,Z406,Z406⟩,⟨(R Z1253 u72 72),(R Z5309 u56 56),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2358,(R Z6362 u98 98),Z2358,Z2358⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7252 u10 10) u74 74) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z748,Z4440,Z748,Z748⟩,⟨(R u30 Z1510 30),(R Z5581 u56 56),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z6901 u10 10) u74 74),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3270,(R Z7449 u98 98),Z3270,Z3270⟩⟩,⟨⟨Z911,(R Z4679 u56 56),Z911,Z911⟩,⟨Z1765,(R (R Z5770 u36 36) u56 56),Z1765,Z1765⟩,⟨Z2682,(R Z7014 u104 104),Z2682,Z2682⟩,⟨Z3536,Z7657,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨Z1155,(R Z5148 u36 36),Z1155,Z1155⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6122,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R Z2908 u104 104),Z7161,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u91 Z558 91),Z4244,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1378 91),Z5394,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2390,(R Z6464 u104 104),Z2390,Z2390⟩,⟨(R u121 Z3136 121),(R (R Z7279 u10 10) u74 74),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z771,Z4504,Z771,Z771⟩,⟨(R u27 Z1559 27),Z5641,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2560,(R Z6924 u104 104),Z2560,Z2560⟩,⟨Z3296,Z7481,Z3296,Z3296⟩⟩,⟨⟨(R u27 Z945 27),(R Z5013 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1879 37),Z5796,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2729 101),(R (R Z7039 u10 10) u74 74),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3604,(R Z7735 u98 98),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3891,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u85 Z1186 85),Z5170,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 Z2233 44),(R (R (R Z6194 u10 10) u74 74) u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2940 121),(R (R Z7186 u10 10) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z656,Z4308,Z656,Z656⟩,⟨(R u27 Z1396 27),Z5458,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2429,(R Z6564 u98 98),Z2429,Z2429⟩,⟨Z3187,Z7315,Z3187,Z3187⟩⟩,⟨⟨(R u8 Z797 8),(R Z4568 u36 36),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u91 Z1597 91),(R Z5689 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2593 u98 98),Z6950,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3312,(R Z7525 u98 98),Z3312,Z3312⟩⟩,⟨⟨(R Z1015 u4 4),Z5064,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1905,(R Z5834 u56 56),Z1905,Z1905⟩,⟨(R Z2779 u56 56),(R Z7072 u98 98),(R Z2779 u56 56),(R Z2779 u56 56)⟩,⟨Z3661,(R Z7760 u98 98),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z4116,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u8 Z1218 8),Z5190,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z2316 101),Z6304,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2974 121),(R (R Z7211 u10 10) u74 74),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u30 Z691 30),Z4368,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1429 91),Z5492,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2445,Z6666,Z2445,Z2445⟩,⟨Z3239,(R Z7401 u98 98),Z3239,Z3239⟩⟩,⟨⟨(R Z829 u72 72),Z4628,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1653 u94 94),Z5745,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2646,(R Z6992 u98 98),Z2646,Z2646⟩,⟨Z3397,Z7558,Z3397,Z3397⟩⟩,⟨⟨(R u85 Z1069 85),Z5088,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1959 37),(R Z5869 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2805,Z7093,Z2805,Z2805⟩,⟨Z3747,(R Z7806 u104 104),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3811,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 Z1122 85),Z5125,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u121 Z2093 121),Z6082,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2858,Z7140,Z2858,Z2858⟩⟩,⟨⟨Z512,Z4188,Z512,Z512⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5356,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2371,(R Z6370 u104 104),Z2371,Z2371⟩,⟨Z3074,(R (R (R Z7256 u10 10) u74 74) u98 98),Z3074,Z3074⟩⟩,⟨⟨Z753,(R Z4456 u56 56),Z753,Z753⟩,⟨(R u30 Z1514 30),Z5591,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R (R Z6907 u10 10) u74 74) u98 98),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3277,(R Z7453 u104 104),Z3277,Z3277⟩⟩,⟨⟨Z918,Z4692,Z918,Z918⟩,⟨(R Z1788 u36 36),(R (R Z5775 u36 36) u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2686,Z7024,Z2686,Z2686⟩,⟨Z3550,(R Z7664 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3864,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1172 u21 21),(R Z5154 u36 36),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2207,Z6134,Z2207,Z2207⟩,⟨(R u57 Z2916 57),Z7165,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z596 68),Z4260,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1382 91),(R Z5408 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2403,Z6480,Z2403,Z2403⟩,⟨(R u121 Z3143 121),(R (R Z7284 u10 10) u74 74),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z775,Z4520,Z775,Z775⟩,⟨(R u27 Z1566 27),(R Z5659 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2567,Z6932,Z2567,Z2567⟩,⟨Z3300,Z7486,Z3300,Z3300⟩⟩,⟨⟨(R u91 Z973 91),Z5021,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1888 37),Z5801,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u101 Z2740 101),(R (R (R Z7045 u10 10) u74 74) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3620,(R (R Z7742 u98 98) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4060,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1190 85),Z5175,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u44 Z2242 44),(R (R Z6210 u10 10) u74 74),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2945 121),(R (R Z7193 u10 10) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4324,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1401 27),(R Z5467 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2433,(R Z6606 u104 104),Z2433,Z2433⟩,⟨Z3198,(R Z7335 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z809,(R Z4584 u36 36),Z809,Z809⟩,⟨(R u30 Z1620 30),(R Z5702 u56 56),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2618,Z6955,Z2618,Z2618⟩,⟨Z3316,(R Z7531 u104 104),Z3316,Z3316⟩⟩,⟨⟨Z1022,(R Z5069 u56 56),Z1022,Z1022⟩,⟨(R u37 Z1909 37),(R Z5847 u56 56),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2791,Z7078,Z2791,Z2791⟩,⟨Z3668,(R Z7765 u98 98),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4132,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1231,Z5221,Z1231,Z1231⟩,⟨Z2329,(R Z6318 u104 104),Z2329,Z2329⟩,⟨(R u121 Z2978 121),(R (R (R Z7228 u10 10) u74 74) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z712,Z4388,Z712,Z712⟩,⟨(R u85 Z1487 85),(R Z5504 u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2449,Z6886,Z2449,Z2449⟩,⟨Z3247,Z7408,Z3247,Z3247⟩⟩,⟨⟨(R u65 Z866 65),Z4644,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1657,(R Z5753 u36 36),Z1657,Z1657⟩,⟨Z2656,(R Z6997 u98 98),Z2656,Z2656⟩,⟨Z3449,Z7564,Z3449,Z3449⟩⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z5093,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1969 37),Z6030,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2827 u56 56),(R Z7110 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3754,(R Z7810 u104 104),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1128 85),Z5132,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2112,Z6098,Z2112,Z2112⟩,⟨Z2890,(R Z7147 u104 104),Z2890,Z2890⟩⟩,⟨⟨(R u91 Z541 91),Z4212,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1331 u10 10),Z5370,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2378,Z6396,Z2378,Z2378⟩,⟨(R Z3101 u108 108),(R (R Z7263 u10 10) u74 74),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z758,Z4472,Z758,Z758⟩,⟨(R u30 Z1518 30),Z5602,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u121 Z2529 121),(R (R Z6912 u10 10) u74 74),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3288 u56 56),(R Z7464 u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z927,Z4708,Z927,Z927⟩,⟨Z1815,(R (R Z5783 u36 36) u56 56),Z1815,Z1815⟩,⟨Z2690,Z7029,Z2690,Z2690⟩,⟨Z3570,Z7675,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1176 85),Z5158,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2220 u108 108),Z6146,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2932 121),Z7172,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z621,(R Z4276 u36 36),Z621,Z621⟩,⟨(R u91 Z1387 91),Z5431,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2409,(R Z6536 u98 98),Z2409,Z2409⟩,⟨Z3158,(R (R Z7290 u10 10) u74 74),Z3158,Z3158⟩⟩,⟨⟨Z783,Z4536,Z783,Z783⟩,⟨(R u91 Z1580 91),(R Z5676 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2578,Z6940,Z2578,Z2578⟩,⟨Z3304,(R Z7504 u104 104),Z3304,Z3304⟩⟩,⟨⟨(R u91 Z982 91),Z5029,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1892 101),(R Z5812 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2753,(R (R Z7050 u10 10) u74 74),Z2753,Z2753⟩,⟨Z3637,(R (R Z7746 u98 98) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z4080,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨Z1201,Z5180,Z1201,Z1201⟩,⟨(R u37 Z2278 37),(R (R Z6224 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2949 57),(R (R Z7198 u10 10) u74 74),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u30 Z674 30),Z4340,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1421 91),(R Z5472 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2437,(R Z6616 u104 104),Z2437,Z2437⟩,⟨(R Z3207 u94 94),(R Z7356 u98 98),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z816,Z4600,Z816,Z816⟩,⟨Z1631,(R Z5716 u36 36),Z1631,Z1631⟩,⟨Z2630,(R Z6972 u98 98),Z2630,Z2630⟩,⟨Z3372,(R Z7541 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z1028,(R Z5078 u36 36),Z1028,Z1028⟩,⟨(R u37 Z1913 37),Z5851,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2796,Z7083,Z2796,Z2796⟩,⟨Z3691,(R Z7774 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4148,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1238,(R (R Z5273 u36 36) u56 56),Z1238,Z1238⟩,⟨Z2342,Z6338,Z2342,Z2342⟩,⟨(R u121 Z2982 121),(R (R Z7233 u10 10) u74 74),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R Z4408 u56 56),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R u30 Z1502 30),Z5508,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u44 Z2453 44),Z6892,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3259,Z7428,Z3259,Z3259⟩⟩,⟨⟨Z894,(R Z4657 u56 56),Z894,Z894⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5759 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2674,(R Z7001 u104 104),Z2674,Z2674⟩,⟨Z3465,(R Z7647 u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z5099,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1973 37),Z6042,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2833,Z7115,Z2833,Z2833⟩,⟨Z3775,(R Z7814 u104 104),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3835,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1137,Z5139,Z1137,Z1137⟩,⟨(R (R Z2164 u98 98) u108 108),Z6110,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2898,(R Z7151 u104 104),Z2898,Z2898⟩⟩,⟨⟨(R u91 Z550 91),Z4228,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1358 u74 74) u94 94),Z5383,(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨Z2382,(R Z6456 u98 98),Z2382,Z2382⟩,⟨(R u57 Z3106 57),(R (R (R Z7269 u10 10) u74 74) u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z764,Z4488,Z764,Z764⟩,⟨(R u30 Z1526 30),Z5619,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2553,(R (R Z6916 u10 10) u74 74),Z2553,Z2553⟩,⟨Z3292,Z7474,Z3292,Z3292⟩⟩,⟨⟨(R Z934 u66 66),Z4724,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u37 Z1873 37),(R Z5788 u36 36),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2695,Z7033,Z2695,Z2695⟩,⟨Z3577,Z7682,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3883,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1181,Z5163,Z1181,Z1181⟩,⟨(R u44 Z2226 44),Z6164,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2936 121),(R (R (R Z7178 u10 10) u74 74) u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z645,Z4292,Z645,Z645⟩,⟨(R u91 Z1391 91),Z5442,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2418,(R Z6554 u98 98),Z2418,Z2418⟩,⟨(R u30 Z3174 30),Z7301,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨(R u8 Z791 8),Z4552,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u91 Z1590 91),Z5680,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2588 u98 98),Z6944,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3308,Z7509,Z3308,Z3308⟩⟩,⟨⟨Z1011,(R Z5052 u56 56),Z1011,Z1011⟩,⟨(R u101 Z1898 101),Z5820,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2775 u56 56),(R Z7058 u98 98),(R Z2775 u56 56),(R Z2775 u56 56)⟩,⟨Z3644,(R Z7756 u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4096,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u8 Z1207 8),Z5184,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z2307 101),Z6246,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2953 57),(R (R (R Z7205 u10 10) u74 74) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u30 Z681 30),(R Z4355 u56 56),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1425 91),Z5481,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2441 44),(R Z6624 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3211,(R Z7372 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z825 u72 72),Z4612,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1649,Z5735,Z1649,Z1649⟩,⟨Z2641,Z6977,Z2641,Z2641⟩,⟨Z3378,(R Z7545 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z1033,Z5083,Z1033,Z1033⟩,⟨(R u101 Z1940 101),(R Z5858 u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2801,Z7089,Z2801,Z2801⟩,⟨Z3742,Z7794,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u8 Z368 8),Z4164,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R Z1248 u72 72),(R Z5294 u56 56),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2351,Z6353,Z2351,Z2351⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7237 u10 10) u74 74),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z733,Z4424,Z733,Z733⟩,⟨(R u30 Z1506 30),(R Z5555 u56 56),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2465,Z6897,Z2465,Z2465⟩,⟨Z3264,Z7432,Z3264,Z3264⟩⟩,⟨⟨Z906,Z4668,Z906,Z906⟩,⟨(R Z1733 u36 36),(R (R Z5764 u36 36) u56 56),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2678,(R Z7010 u104 104),Z2678,Z2678⟩,⟨Z3510,(R Z7652 u104 104),Z3510,Z3510⟩⟩,⟨⟨Z1108,Z5108,Z1108,Z1108⟩,⟨(R u101 Z1997 101),Z6056,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2840,(R Z7131 u98 98),Z2840,Z2840⟩,⟨Z3784,Z7835,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,Z7846,(R u1 Z5 1)⟩,⟨(R u30 Z1113 30),Z5115,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R (R Z2032 u36 36) u56 56),(R Z6070 u104 104),(R (R Z2032 u36 36) u56 56),(R (R Z2032 u36 36) u56 56)⟩,⟨Z2855,(R Z7136 u98 98),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z443 65),Z4181,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5310,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2365,(R Z6364 u98 98),Z2365,Z2365⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7253 u10 10) u74 74) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z749,Z4444,Z749,Z749⟩,⟨(R u30 Z1511 30),(R Z5582 u56 56),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R Z2484 u108 108),(R (R Z6902 u10 10) u74 74),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3271,(R Z7450 u98 98),Z3271,Z3271⟩⟩,⟨⟨Z913,(R Z4680 u56 56),Z913,Z913⟩,⟨Z1782,(R Z5771 u36 36),Z1782,Z1782⟩,⟨Z2683,(R Z7015 u104 104),Z2683,Z2683⟩,⟨Z3539,(R Z7661 u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3860,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1157,(R Z5150 u36 36),Z1157,Z1157⟩,⟨Z2170,Z6124,Z2170,Z2170⟩,⟨(R Z2909 u104 104),Z7162,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z560,Z4248,Z560,Z560⟩,⟨(R u91 Z1379 91),Z5400,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2392,Z6470,Z2392,Z2392⟩,⟨(R u121 Z3137 121),(R (R Z7280 u10 10) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z772,Z4508,Z772,Z772⟩,⟨(R u27 Z1560 27),(R Z5648 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2562,Z6926,Z2562,Z2562⟩,⟨Z3297,Z7482,Z3297,Z3297⟩⟩,⟨⟨(R u27 Z954 27),(R Z5014 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1880 37),(R Z5798 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2732 101),(R (R Z7041 u10 10) u74 74),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3613,(R Z7736 u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3922,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u85 Z1187 85),Z5171,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u44 Z2235 44),(R (R (R Z6196 u10 10) u74 74) u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2941 121),(R (R Z7188 u10 10) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z660,Z4312,Z660,Z660⟩,⟨(R u27 Z1397 27),Z5461,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2430,(R Z6566 u98 98),Z2430,Z2430⟩,⟨Z3192,Z7317,Z3192,Z3192⟩⟩,⟨⟨Z804,(R Z4572 u36 36),Z804,Z804⟩,⟨(R u91 Z1598 91),Z5690,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,(R Z6951 u104 104),Z2594,Z2594⟩,⟨Z3313,(R Z7526 u98 98),Z3313,Z3313⟩⟩,⟨⟨Z1016,Z5065,Z1016,Z1016⟩,⟨(R u37 Z1906 37),(R Z5839 u56 56),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2780,(R Z7074 u104 104),Z2780,Z2780⟩,⟨Z3663,(R Z7761 u98 98),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z4120,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R Z1223 u56 56),Z5191,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z2317 101),(R Z6310 u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2975 121),(R (R Z7212 u10 10) u74 74),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z699,Z4372,Z699,Z699⟩,⟨(R u91 Z1430 91),Z5493,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2446 44),Z6696,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3240,(R Z7403 u104 104),Z3240,Z3240⟩⟩,⟨⟨Z830,Z4632,Z830,Z830⟩,⟨(R Z1654 u94 94),(R Z5747 u56 56),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2647,(R (R Z6993 u98 98) u104 104),Z2647,Z2647⟩,⟨Z3432,Z7559,Z3432,Z3432⟩⟩,⟨⟨(R u85 Z1070 85),Z5089,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1960 37),(R Z5870 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2806,Z7094,Z2806,Z2806⟩,⟨Z3749,(R Z7807 u104 104),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3813,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1124 85),Z5127,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u121 Z2102 121),Z6084,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2886,Z7142,Z2886,Z2886⟩⟩,⟨⟨(R u27 Z518 27),Z4192,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5360,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2374,(R Z6372 u104 104),Z2374,Z2374⟩,⟨Z3089,(R (R (R Z7257 u10 10) u74 74) u104 104),Z3089,Z3089⟩⟩,⟨⟨Z754,Z4460,Z754,Z754⟩,⟨(R u30 Z1515 30),(R Z5594 u56 56),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u57 Z2490 57),(R (R Z6908 u10 10) u74 74),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3280,Z7459,Z3280,Z3280⟩⟩,⟨⟨Z920,(R Z4696 u56 56),Z920,Z920⟩,⟨Z1799,(R Z5777 u36 36),Z1799,Z1799⟩,⟨Z2687,Z7025,Z2687,Z2687⟩,⟨Z3563,(R Z7665 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3866,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1173,(R Z5155 u36 36),Z1173,Z1173⟩,⟨Z2214,Z6136,Z2214,Z2214⟩,⟨(R u57 Z2929 57),Z7166,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z608 68),Z4264,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1383 91),(R Z5412 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2404,Z6484,Z2404,Z2404⟩,⟨(R u121 Z3144 121),(R (R Z7285 u10 10) u74 74),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z776,Z4524,Z776,Z776⟩,⟨(R u27 Z1570 27),Z5661,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2568,Z6934,Z2568,Z2568⟩,⟨Z3301,Z7488,Z3301,Z3301⟩⟩,⟨⟨(R u91 Z977 91),Z5022,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1889 101),(R Z5803 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7047 u10 10) u74 74),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3632,(R (R Z7743 u98 98) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z247,Z4064,Z247,Z247⟩,⟨Z1193,Z5176,Z1193,Z1193⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6212 u10 10) u74 74),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z2946,(R (R (R Z7194 u10 10) u74 74) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z669 u69 69),Z4328,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1402 27),(R Z5468 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2434,(R Z6608 u104 104),Z2434,Z2434⟩,⟨Z3201,Z7337,Z3201,Z3201⟩⟩,⟨⟨Z810,(R Z4588 u36 36),Z810,Z810⟩,⟨(R u30 Z1621 30),(R Z5703 u56 56),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2621,Z6956,Z2621,Z2621⟩,⟨Z3326,Z7533,Z3326,Z3326⟩⟩,⟨⟨(R u68 Z1025 68),Z5070,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u37 Z1910 37),(R Z5848 u56 56),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2792,Z7079,Z2792,Z2792⟩,⟨Z3670,(R Z7770 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4136,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1232,Z5240,Z1232,Z1232⟩,⟨Z2332,(R Z6320 u104 104),Z2332,Z2332⟩,⟨(R u121 Z2979 121),(R (R Z7229 u10 10) u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4392,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u85 Z1493 85),(R Z5505 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2450,Z6887,Z2450,Z2450⟩,⟨Z3252,(R Z7424 u98 98),Z3252,Z3252⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4648,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1658 u94 94),(R Z5754 u36 36),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2662,(R Z6998 u98 98),Z2662,Z2662⟩,⟨Z3460,(R Z7643 u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z5095,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1970 37),Z6032,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2829 u56 56),Z7112,(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3756,(R Z7811 u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1131 85),(R Z5134 u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2117,Z6100,Z2117,Z2117⟩,⟨Z2892,(R Z7148 u104 104),Z2892,Z2892⟩⟩,⟨⟨(R u91 Z544 91),(R Z4216 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1354 u74 74) u94 94),(R (R Z5378 u36 36) u56 56),(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,⟨Z2379,Z6398,Z2379,Z2379⟩,⟨(R Z3102 u108 108),(R (R (R Z7266 u10 10) u74 74) u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z759,(R Z4476 u36 36),Z759,Z759⟩,⟨(R u30 Z1519 30),(R Z5604 u56 56),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2537,(R (R Z6913 u10 10) u74 74),Z2537,Z2537⟩,⟨(R Z3289 u56 56),(R Z7465 u104 104),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨(R Z930 u66 66),(R Z4712 u56 56),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1817,(R (R Z5784 u36 36) u56 56),Z1817,Z1817⟩,⟨Z2691,Z7030,Z2691,Z2691⟩,⟨Z3572,Z7676,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1177 85),Z5159,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2221 u108 108),Z6148,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2933 121),(R (R Z7173 u10 10) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z640,Z4280,Z640,Z640⟩,⟨(R u91 Z1388 91),Z5432,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2412,(R (R Z6538 u98 98) u104 104),Z2412,Z2412⟩,⟨(R u30 Z3167 30),(R (R Z7292 u10 10) u74 74),(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨(R u8 Z785 8),(R Z4540 u56 56),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1584 91),Z5677,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2580,Z6941,Z2580,Z2580⟩,⟨Z3305,Z7506,Z3305,Z3305⟩⟩,⟨⟨Z985,Z5033,Z985,Z985⟩,⟨(R u101 Z1894 101),Z5814,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2758,(R (R Z7051 u10 10) u74 74),Z2758,Z2758⟩,⟨Z3639,(R (R Z7747 u98 98) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),(R Z4084 u36 36),(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨Z1202,Z5181,Z1202,Z1202⟩,⟨(R u37 Z2285 37),(R (R Z6225 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2950 57),(R (R Z7199 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z675,Z4344,Z675,Z675⟩,⟨(R u91 Z1422 91),Z5475,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2438,(R Z6618 u104 104),Z2438,Z2438⟩,⟨(R Z3208 u94 94),(R Z7357 u98 98),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z819,Z4604,Z819,Z819⟩,⟨Z1640,Z5719,Z1640,Z1640⟩,⟨Z2632,Z6973,Z2632,Z2632⟩,⟨Z3373,(R Z7542 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z1029 68),Z5079,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1914 37),Z5852,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2797,(R Z7085 u98 98),Z2797,Z2797⟩,⟨Z3692,(R Z7775 u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),(R Z4152 u36 36),(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1240,(R Z5276 u36 36),Z1240,Z1240⟩,⟨Z2345,Z6340,Z2345,Z2345⟩,⟨Z2998,(R (R Z7234 u10 10) u74 74),Z2998,Z2998⟩⟩,⟨⟨Z724,Z4412,Z724,Z724⟩,⟨(R u30 Z1503 30),Z5525,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2455,(R Z6893 u104 104),Z2455,Z2455⟩,⟨Z3260,Z7429,Z3260,Z3260⟩⟩,⟨⟨Z896,(R Z4659 u56 56),Z896,Z896⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5760 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2675,Z7003,Z2675,Z2675⟩,⟨Z3495,(R Z7648 u98 98),Z3495,Z3495⟩⟩,⟨⟨Z1095,Z5100,Z1095,Z1095⟩,⟨(R u37 Z1974 37),Z6044,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2834,Z7116,Z2834,Z2834⟩,⟨Z3776,(R Z7815 u104 104),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3841,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1140,Z5140,Z1140,Z1140⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6112,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨Z2900,Z7158,Z2900,Z2900⟩⟩,⟨⟨(R u91 Z554 91),Z4232,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1364 27),Z5387,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2385,Z6458,Z2385,Z2385⟩,⟨(R u57 Z3112 57),(R (R (R Z7270 u10 10) u74 74) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z765,Z4492,Z765,Z765⟩,⟨Z1553,Z5633,Z1553,Z1553⟩,⟨Z2554,Z6917,Z2554,Z2554⟩,⟨Z3293,Z7477,Z3293,Z3293⟩⟩,⟨⟨(R Z935 u66 66),Z4728,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u37 Z1875 37),Z5789,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2699,Z7036,Z2699,Z2699⟩,⟨Z3579,Z7683,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3885,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨Z1182,Z5164,Z1182,Z1182⟩,⟨(R u44 Z2227 44),(R (R Z6170 u10 10) u74 74),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2937 121),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z647,Z4296,Z647,Z647⟩,⟨(R u91 Z1392 91),Z5443,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2420,(R Z6556 u98 98),Z2420,Z2420⟩,⟨(R u30 Z3178 30),Z7303,(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨(R u8 Z792 8),(R Z4556 u36 36),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u91 Z1591 91),Z5684,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2590 u98 98),Z6945,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3309,Z7510,Z3309,Z3309⟩⟩,⟨⟨(R Z1012 u4 4),(R Z5053 u56 56),(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z1899 101),(R Z5824 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2776 u56 56),(R Z7060 u104 104),(R Z2776 u56 56),(R Z2776 u56 56)⟩,⟨Z3645,(R Z7757 u98 98),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z300,Z4104,Z300,Z300⟩,⟨(R u8 Z1209 8),(R Z5187 u56 56),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z2310 101),Z6294,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2955 57),(R (R (R Z7207 u10 10) u74 74) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u30 Z685 30),(R Z4356 u56 56),(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1426 91),Z5487,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2442 44),(R Z6626 u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3219,(R Z7376 u104 104),Z3219,Z3219⟩⟩,⟨⟨Z826,Z4616,Z826,Z826⟩,⟨Z1650,Z5736,Z1650,Z1650⟩,⟨Z2642,Z6978,Z2642,Z2642⟩,⟨Z3380,Z7552,Z3380,Z3380⟩⟩,⟨⟨(R u68 Z1034 68),(R Z5084 u56 56),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u101 Z1941 101),Z5862,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2802,Z7090,Z2802,Z2802⟩,⟨Z3743,(R Z7803 u104 104),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u8 Z369 8),Z4168,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1250 u72 72),Z5301,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2353,Z6354,Z2353,Z2353⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7248 u10 10) u74 74) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z737,Z4428,Z737,Z737⟩,⟨(R u30 Z1507 30),(R Z5568 u56 56),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2471,Z6898,Z2471,Z2471⟩,⟨Z3265,(R (R Z7445 u98 98) u104 104),Z3265,Z3265⟩⟩,⟨⟨Z908,Z4672,Z908,Z908⟩,⟨(R Z1734 u36 36),(R Z5765 u36 36),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2679,(R Z7011 u104 104),Z2679,Z2679⟩,⟨Z3512,Z7654,Z3512,Z3512⟩⟩,⟨⟨(R u30 Z1109 30),Z5109,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u101 Z1998 101),(R Z6062 u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2841,(R Z7132 u98 98),Z2841,Z2841⟩,⟨Z3786,Z7836,Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3800,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1114,Z5116,Z1114,Z1114⟩,⟨Z2064,(R Z6072 u104 104),Z2064,Z2064⟩,⟨Z2856,(R Z7137 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z450 65),Z4183,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5350,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2367,Z6366,Z2367,Z2367⟩,⟨Z3052,(R (R (R Z7254 u10 10) u74 74) u98 98),Z3052,Z3052⟩⟩,⟨⟨Z751,Z4448,Z751,Z751⟩,⟨(R u30 Z1512 30),(R Z5583 u56 56),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R Z2485 u104 104),(R (R Z6903 u10 10) u74 74),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3274,(R Z7451 u98 98),Z3274,Z3274⟩⟩,⟨⟨Z914,Z4684,Z914,Z914⟩,⟨(R Z1786 u36 36),(R Z5773 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2684,Z7022,Z2684,Z2684⟩,⟨Z3540,(R Z7662 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3861,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1169 u21 21),(R Z5151 u36 36),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u44 Z2172 44),(R Z6130 u98 98),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R Z2910 u104 104),Z7163,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z565,Z4252,Z565,Z565⟩,⟨(R u91 Z1380 91),Z5401,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2395,Z6474,Z2395,Z2395⟩,⟨(R u121 Z3138 121),(R (R Z7281 u10 10) u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z773,Z4512,Z773,Z773⟩,⟨(R u27 Z1564 27),(R Z5649 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2563,Z6927,Z2563,Z2563⟩,⟨Z3298,Z7483,Z3298,Z3298⟩⟩,⟨⟨(R u91 Z967 91),(R Z5018 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1881 37),Z5799,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R (R Z7043 u10 10) u74 74) u98 98),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3616,(R Z7737 u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4052,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1188 85),Z5172,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2236 44),(R (R (R Z6202 u10 10) u74 74) u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2943 121),(R (R Z7190 u10 10) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4316,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1398 27),Z5462,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2431,(R Z6570 u104 104),Z2431,Z2431⟩,⟨Z3195,(R Z7333 u98 98),Z3195,Z3195⟩⟩,⟨⟨Z806,(R (R Z4576 u36 36) u56 56),Z806,Z806⟩,⟨Z1606,Z5691,Z1606,Z1606⟩,⟨Z2600,Z6953,Z2600,Z2600⟩,⟨Z3314,(R Z7528 u98 98),Z3314,Z3314⟩⟩,⟨⟨(R u68 Z1018 68),Z5066,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1907 37),Z5841,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2781,Z7076,Z2781,Z2781⟩,⟨Z3665,(R Z7763 u98 98),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z4124,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1228,Z5214,Z1228,Z1228⟩,⟨(R u101 Z2320 101),(R Z6312 u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2976 121),(R (R Z7213 u10 10) u74 74),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z701,Z4380,Z701,Z701⟩,⟨Z1447,(R Z5495 u56 56),Z1447,Z1447⟩,⟨(R u44 Z2447 44),Z6712,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3245,Z7405,Z3245,Z3245⟩⟩,⟨⟨(R u65 Z859 65),(R Z4636 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1655 u94 94),(R Z5748 u56 56),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2649,(R Z6995 u98 98),Z2649,Z2649⟩,⟨Z3441,Z7562,Z3441,Z3441⟩⟩,⟨⟨(R u85 Z1072 85),Z5090,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1961 37),(R Z5871 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2817,(R Z7108 u98 98),Z2817,Z2817⟩,⟨Z3750,(R Z7808 u104 104),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3814,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1125 85),Z5129,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u121 Z2106 121),Z6086,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2887,Z7144,Z2887,Z2887⟩⟩,⟨⟨(R u27 Z522 27),Z4200,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5367,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2376,Z6388,Z2376,Z2376⟩,⟨(R Z3099 u108 108),(R (R Z7259 u10 10) u74 74),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z755,Z4464,Z755,Z755⟩,⟨(R u30 Z1516 30),Z5596,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u121 Z2516 121),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3283,(R Z7462 u104 104),Z3283,Z3283⟩⟩,⟨⟨Z922,Z4700,Z922,Z922⟩,⟨Z1813,(R Z5778 u36 36),Z1813,Z1813⟩,⟨Z2688,Z7026,Z2688,Z2688⟩,⟨Z3564,Z7673,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1174 u21 21),(R Z5156 u36 36),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R Z2217 u108 108),(R Z6138 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2930 121),Z7167,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4268,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1384 91),(R Z5413 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2406,Z6488,Z2406,Z2406⟩,⟨(R u121 Z3150 121),(R (R Z7286 u10 10) u74 74),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z777,Z4528,Z777,Z777⟩,⟨(R u27 Z1571 27),(R Z5671 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2571,(R Z6936 u98 98),Z2571,Z2571⟩,⟨Z3302,(R Z7502 u98 98),Z3302,Z3302⟩⟩,⟨⟨(R u91 Z979 91),Z5023,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1890 101),Z5805,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7048 u10 10) u74 74),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3633,(R (R Z7744 u98 98) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4068,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1194,Z5177,Z1194,Z1194⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6218 u10 10) u74 74),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z2947 57),(R (R Z7196 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4332 u36 36),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1403 27),(R (R Z5469 u36 36) u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2435,(R Z6612 u104 104),Z2435,Z2435⟩,⟨Z3205,Z7338,Z3205,Z3205⟩⟩,⟨⟨Z813,Z4592,Z813,Z813⟩,⟨(R u30 Z1622 30),(R Z5704 u56 56),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2626,Z6957,Z2626,Z2626⟩,⟨Z3339,Z7536,Z3339,Z3339⟩⟩,⟨⟨Z1026,Z5072,Z1026,Z1026⟩,⟨(R u37 Z1911 37),(R Z5849 u56 56),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2794,Z7080,Z2794,Z2794⟩,⟨Z3689,(R Z7771 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4140,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1234,Z5249,Z1234,Z1234⟩,⟨Z2339,Z6328,Z2339,Z2339⟩,⟨(R u121 Z2980 121),(R (R (R Z7230 u10 10) u74 74) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4396,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R Z1496 u94 94),Z5506,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2451,Z6889,Z2451,Z2451⟩,⟨Z3257,Z7425,Z3257,Z3257⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4652,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1659,(R (R Z5757 u36 36) u56 56),Z1659,Z1659⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z6999 u98 98),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3463,(R (R Z7644 u98 98) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z5096,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1971 37),(R (R Z6034 u10 10) u74 74),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2830 u56 56),Z7113,(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3762,(R Z7812 u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1133,Z5135,Z1133,Z1133⟩,⟨(R u44 Z2119 44),(R (R Z6102 u10 10) u74 74),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2894,(R Z7149 u104 104),Z2894,Z2894⟩⟩,⟨⟨(R u91 Z546 91),Z4220,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1356 u74 74) u94 94),(R Z5381 u36 36),(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨Z2380,Z6400,Z2380,Z2380⟩,⟨(R Z3103 u108 108),(R (R (R Z7267 u10 10) u74 74) u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z760,Z4480,Z760,Z760⟩,⟨(R u30 Z1520 30),Z5606,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2541,(R (R Z6914 u10 10) u74 74),Z2541,Z2541⟩,⟨(R Z3290 u56 56),(R Z7466 u104 104),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R Z932 u66 66),(R Z4716 u56 56),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u68 Z1854 68),(R (R Z5785 u36 36) u56 56),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2692,Z7031,Z2692,Z2692⟩,⟨Z3574,Z7678,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3881,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u85 Z1178 85),(R Z5161 u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2222,Z6158,Z2222,Z2222⟩,⟨(R u121 Z2934 121),(R (R Z7174 u10 10) u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z642,Z4284,Z642,Z642⟩,⟨(R u91 Z1389 91),Z5437,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2414,(R (R Z6540 u98 98) u104 104),Z2414,Z2414⟩,⟨Z3172,Z7295,Z3172,Z3172⟩⟩,⟨⟨(R u8 Z786 8),Z4544,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u91 Z1585 91),Z5678,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2582,Z6942,Z2582,Z2582⟩,⟨Z3306,Z7507,Z3306,Z3306⟩⟩,⟨⟨Z989,Z5039,Z989,Z989⟩,⟨(R u101 Z1895 101),Z5816,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2771,(R (R Z7052 u10 10) u74 74),Z2771,Z2771⟩,⟨Z3641,(R Z7754 u98 98),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z4088,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u8 Z1204 8),Z5182,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 Z2291 37),(R (R Z6226 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2951 57),(R (R Z7200 u10 10) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u30 Z679 30),Z4348,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u91 Z1423 91),(R Z5477 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2439,(R Z6620 u104 104),Z2439,Z2439⟩,⟨(R Z3209 u94 94),(R Z7360 u98 98),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z822,(R Z4605 u56 56),Z822,Z822⟩,⟨Z1641,Z5730,Z1641,Z1641⟩,⟨Z2636,(R Z6974 u104 104),Z2636,Z2636⟩,⟨Z3375,(R Z7543 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z1031 68),Z5081,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u37 Z1915 37),(R Z5853 u56 56),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2798,Z7086,Z2798,Z2798⟩,⟨Z3694,Z7785,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u8 Z363 8),Z4156,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1242,Z5283,Z1242,Z1242⟩,⟨Z2348,Z6342,Z2348,Z2348⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7235 u10 10) u74 74),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z726,Z4416,Z726,Z726⟩,⟨(R u30 Z1504 30),Z5529,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2459,Z6895,Z2459,Z2459⟩,⟨Z3262,Z7430,Z3262,Z3262⟩⟩,⟨⟨Z898,(R Z4660 u56 56),Z898,Z898⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5761 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2676,Z7005,Z2676,Z2676⟩,⟨Z3508,(R Z7649 u98 98),Z3508,Z3508⟩⟩,⟨⟨(R u30 Z1106 30),Z5103,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u101 Z1995 101),Z6046,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2837,(R Z7128 u98 98),Z2837,Z2837⟩,⟨Z3780,(R Z7816 u104 104),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1147 u94 94),Z5143,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6114,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨Z2903,Z7159,Z2903,Z2903⟩⟩,⟨⟨(R u91 Z555 91),Z4236,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1371 27),Z5388,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2388,Z6460,Z2388,Z2388⟩,⟨(R u57 Z3118 57),(R (R (R Z7271 u10 10) u74 74) u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z768,Z4496,Z768,Z768⟩,⟨(R u27 Z1554 27),Z5636,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2557,Z6920,Z2557,Z2557⟩,⟨Z3294,Z7478,Z3294,Z3294⟩⟩,⟨⟨Z936,Z4732,Z936,Z936⟩,⟨(R u37 Z1876 37),Z5790,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2700,(R (R Z7037 u10 10) u74 74),Z2700,Z2700⟩,⟨Z3589,Z7685,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3888,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨Z1183,Z5165,Z1183,Z1183⟩,⟨(R u44 Z2229 44),(R (R Z6186 u10 10) u74 74),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2938 121),(R (R Z7182 u10 10) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z648,(R Z4300 u56 56),Z648,Z648⟩,⟨(R u91 Z1393 91),Z5447,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2424,(R Z6560 u98 98),Z2424,Z2424⟩,⟨Z3179,Z7308,Z3179,Z3179⟩⟩,⟨⟨(R u8 Z794 8),(R Z4560 u36 36),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1592 91),Z5687,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2591 u98 98),Z6947,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3310,(R Z7522 u98 98),Z3310,Z3310⟩⟩,⟨⟨(R Z1013 u4 4),Z5057,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1901 101),Z5826,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2777 u56 56),Z7068,(R Z2777 u56 56),(R Z2777 u56 56)⟩,⟨Z3647,(R Z7758 u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),(R Z4108 u56 56),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u8 Z1213 8),(R Z5188 u56 56),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u101 Z2311 101),Z6296,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2956 57),(R (R Z7209 u10 10) u74 74),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z686,Z4360,Z686,Z686⟩,⟨(R u91 Z1427 91),Z5489,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2443,(R Z6628 u104 104),Z2443,Z2443⟩,⟨Z3233,Z7383,Z3233,Z3233⟩⟩,⟨⟨(R Z827 u72 72),Z4620,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1651,Z5737,Z1651,Z1651⟩,⟨Z2644,Z6979,Z2644,Z2644⟩,⟨Z3382,Z7554,Z3382,Z3382⟩⟩,⟨⟨(R u68 Z1035 68),Z5085,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z5863 u56 56),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2803,Z7091,Z2803,Z2803⟩,⟨Z3745,(R Z7804 u104 104),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u8 Z373 8),Z4172,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R Z1251 u72 72),(R Z5303 u56 56),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2354,Z6355,Z2354,Z2354⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R (R Z7249 u10 10) u74 74) u98 98) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z739,(R Z4432 u36 36),Z739,Z739⟩,⟨(R u30 Z1508 30),Z5569,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2477,Z6899,Z2477,Z2477⟩,⟨Z3267,(R Z7447 u98 98),Z3267,Z3267⟩⟩,⟨⟨Z909,Z4676,Z909,Z909⟩,⟨(R Z1735 u36 36),(R Z5767 u36 36),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2680,(R Z7012 u104 104),Z2680,Z2680⟩,⟨Z3514,Z7655,Z3514,Z3514⟩⟩,⟨⟨(R u30 Z1110 30),(R Z5111 u56 56),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u101 Z1999 101),(R Z6064 u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2850,(R Z7133 u98 98),Z2850,Z2850⟩,⟨Z3787,Z7838,Z3787,Z3787⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33284 ok33284)
