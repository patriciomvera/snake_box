import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s36534 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 7674728330355460833316) (lf 57349)) (node (lf 22542605918217) (lf 8264952076524132401176) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448521) (lf 14765416540) (lf 14027448521) (lf 14027448521)) (node (lf 16980484301) (lf 9445471633052583362572) (lf 16980484301) (lf 16980484301))) (node (node (lf 13490004101) (lf 3449251) (lf 8560289163674697580624) (lf 13490004101)) (node (lf 2023615) (lf 109963645501480) (lf 2023615) (lf 2023615)) (node (lf 14832853147) (lf 1044942877702815812) (lf 14832853147) (lf 14832853147)) (node (lf 16980549813) (lf 8707583856803861233678) (lf 16980549813) (lf 16980549813))) (node (node (lf 101165808427158) (lf 125357412614184) (lf 101165808427158) (lf 101165808427158)) (node (lf 4362592315) (lf 1035945575461994582) (lf 4362592315) (lf 4362592315)) (node (lf 70925010329693) (lf 8559928836122088685576) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513900345131196) (lf 114359947362336) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 105014166282395) (lf 123158725681248) (lf 105014166282395) (lf 105014166282395)) (node (lf 128106595131529) (lf 846753703746043916) (lf 128106595131529) (lf 128106595131529)) (node (lf 8707908163813707907236) (lf 8707854069482969071624) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293455) (lf 7231862351899992031258) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1138823) (lf 3424599) (lf 8781641061171104284708) (lf 1138823)) (node (lf 1342130966965370914) (lf 7896161310237346398232) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 5704933445) (lf 882803943590625306) (lf 5704933445) (lf 5704933445)) (node (lf 17248936173) (lf 8560181039900245147660) (lf 17248936173) (lf 17248936173))) (node (node (lf 1216014783430647814) (lf 83572212219928) (lf 8781713150650979549278) (lf 1216014783430647814)) (node (lf 16711622809) (lf 136347495432236) (lf 16711622809) (lf 16711622809)) (node (lf 12839366271999406669852) (lf 1044949474772582480) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8658034745) (lf 8781496933888400261134) (lf 8658034745) (lf 8658034745))) (node (node (lf 102815008792731) (lf 126456924258348) (lf 102815008792731) (lf 102815008792731)) (node (lf 70922862534689) (lf 9150593984532266614870) (lf 70922862534689) (lf 70922862534689)) (node (lf 8657838113) (lf 140746616209416) (lf 8657838113) (lf 8657838113)) (node (lf 9408965512754617893054) (lf 140748495257636) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 53328528793629) (lf 1008923977362178134) (lf 53328528793629) (lf 53328528793629)) (node (lf 1925325) (lf 1112518859728715788) (lf 1925325) (lf 1925325)) (node (lf 131407143297191) (lf 6936615359831718608908) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211553) (lf 8781713113267584204826) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630814725) (lf 3277151) (lf 7674737355146901635140) (lf 4630814725)) (node (lf 11142328850567594819598) (lf 837755296490553372) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 122609976631495) (lf 882793495881351200) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153052362330144976) (lf 8707863078881247084556) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1319053) (lf 107212853215260) (lf 1319053) (lf 1319053)) (node (lf 35738222026805) (lf 1116994970222805038) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811344028) (lf 1153042459476590643) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980598971) (lf 9445669792535699652622) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569883) (lf 109964250480692) (lf 51131384569883) (lf 51131384569883)) (node (lf 1459221260487139394) (lf 12013600776) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15772459235) (lf 8707583853505326350344) (lf 15772459235) (lf 15772459235)) (node (lf 17249067261) (lf 130855037943876) (lf 17249067261) (lf 17249067261))) (node (node (lf 15100813471) (lf 1035953271707844708) (lf 15100813471) (lf 15100813471)) (node (lf 15906480325) (lf 1112492471583473678) (lf 15906480325) (lf 15906480325)) (node (lf 15638257865) (lf 120955675049996) (lf 15638257865) (lf 15638257865)) (node (lf 3326251) (lf 8560172043696106668064) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10134610055) (lf 3309933) (lf 8781587036667273412678) (lf 10134610055)) (node (lf 9002857885867424759972) (lf 8486511165991677591580) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120967193) (lf 1044925280483172388) (lf 8120967193) (lf 8120967193)) (node (lf 1728691) (lf 120955809267726) (lf 1728691) (lf 1728691))) (node (node (lf 10268893331) (lf 878304192522305566) (lf 10268893331) (lf 10268893331)) (node (lf 33538661785629) (lf 9298167918430513791028) (lf 33538661785629) (lf 33538661785629)) (node (lf 105785658228184424664121374) (lf 7674476113383164837896) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 114852675792889672658419772) (lf 87971265249306) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 990879889489084556) (lf 13423370304) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127007486189767) (lf 1071955126732570632) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076773038304280612) (lf 8781496930589865377800) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3383707) (lf 127558113624156) (lf 3383707) (lf 3383707))) (node (node (lf 55528894341157) (lf 900805697581842456) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731087) (lf 12013830180) (lf 7449731087) (lf 7449731087)) (node (lf 1126030764565946594) (lf 7674566187574735667212) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3506491) (lf 9445723845626832846880) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155655) (lf 3342663) (lf 7674737337554715590692) (lf 155655)) (node (lf 57728185999369) (lf 8264979098121896673304) (lf 57728185999369) (lf 57728185999369)) (node (lf 1843409) (lf 16577790056) (lf 1843409) (lf 1843409)) (node (lf 69826438291503) (lf 8707709956493916209164) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1171595) (lf 3219847) (lf 8707908152260916215888) (lf 1171595)) (node (lf 9076653869361316282518) (lf 136352864600104) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14698569883) (lf 936857579513495603) (lf 14698569883) (lf 14698569883)) (node (lf 9298276040562678857908) (lf 7305649321597894688782) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1269787) (lf 139651063988264) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 1135030264822464608) (lf 4228341807) (lf 4228341807)) (node (lf 6510338081) (lf 84671522357256) (lf 6510338081) (lf 6510338081)) (node (lf 2089087) (lf 129753110380576) (lf 2089087) (lf 2089087))) (node (node (lf 87421577519247) (lf 136352864755832) (lf 87421577519247) (lf 87421577519247)) (node (lf 1044945627757707400) (lf 891789700019830796) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1892455) (lf 8781650052977196253192) (lf 1892455) (lf 1892455)) (node (lf 3162395) (lf 8707601877799440515098) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 3440987) (lf 9445732855025110859812) (lf 1204363)) (node (lf 4094009357) (lf 9150548914451132366872) (lf 4094009357) (lf 4094009357)) (node (lf 1098999269653364932) (lf 1112503467505221658) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248936145) (lf 8117504218126684389388) (lf 17248936145) (lf 17248936145))) (node (node (lf 13892837519) (lf 109964250251288) (lf 9445804950002544263272) (lf 13892837519)) (node (lf 4094124059) (lf 126457259802668) (lf 4094124059) (lf 4094124059)) (node (lf 139103053766869) (lf 1071971067906097203) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153058410315284664) (lf 8560172033800502018062) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 120409073901723) (lf 139651063988268) (lf 120409073901723) (lf 120409073901723)) (node (lf 11806492703664705601568) (lf 9372081019704308629600) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 123710025212065) (lf 8117261021547782684680) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023841345) (lf 120958896275516) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 35736342732825) (lf 1144031962425442390) (lf 35736342732825) (lf 35736342732825)) (node (lf 1925327) (lf 1153019920293822476) (lf 1925327) (lf 1925327)) (node (lf 9076870067985174806694) (lf 8190993956846249820172) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195173) (lf 8117306070738196004896) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3375461) (lf 8707800059272789360708) (lf 11074117765)) (node (lf 417827) (lf 6862999529118679597084) (lf 417827) (lf 417827)) (node (lf 1108003719927611542) (lf 1044923082466983968) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007267) (lf 8781695091172493295628) (lf 2007267) (lf 2007267))) (node (node (lf 1712265) (lf 963877533110681628) (lf 1712265) (lf 1712265)) (node (lf 33539064504365) (lf 136352864600110) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 1062977067421630568) (lf 1826911) (lf 1826911)) (node (lf 16846250171) (lf 8781641049076476379150) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569869) (lf 1116991671687995444) (lf 51131384569869) (lf 51131384569869)) (node (lf 125908377215173) (lf 1112477078017802248) (lf 125908377215173) (lf 125908377215173)) (node (lf 8634112179769926238370) (lf 7231862342004387381256) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 17249050873) (lf 122059079008326) (lf 17249050873) (lf 17249050873))) (node (node (lf 15100813465) (lf 1135032463510175844) (lf 15100813465) (lf 15100813465)) (node (lf 15906480269) (lf 990890333842407438) (lf 15906480269) (lf 15906480269)) (node (lf 1117020816129425608) (lf 130851279847436) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375413) (lf 7674737335355692335136) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 8781641079862801956934) (lf 13356032135)) (node (lf 516153) (lf 9150611967044938924060) (lf 516153) (lf 516153)) (node (lf 1794139) (lf 1112518861339328548) (lf 1794139) (lf 1794139)) (node (lf 8121131061) (lf 130851414065166) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671546515) (lf 1008893187278503966) (lf 10671546515) (lf 10671546515)) (node (lf 95509714816837451367415836) (lf 1035937877941076026) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 140202833862815) (lf 8707493781512778776584) (lf 140202833862815) (lf 140202833862815)) (node (lf 139105067180221) (lf 108861986488346) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 18144022454295) (lf 123158389325888) (lf 18144022454295) (lf 18144022454295)) (node (lf 7896134315035445444742) (lf 12013633548) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307497681093) (lf 8560172030501967134728) (lf 130307497681093) (lf 130307497681093)) (node (lf 3260681) (lf 127558247841886) (lf 3260681) (lf 3260681))) (node (node (lf 125906229436549) (lf 810731499300388888) (lf 125906229436549) (lf 125906229436549)) (node (lf 16040714439) (lf 16577429564) (lf 16040714439) (lf 16040714439)) (node (lf 68726792478765) (lf 8707583855704349605900) (lf 68726792478765) (lf 68726792478765)) (node (lf 3375425) (lf 8707908125872637149216) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548883) (lf 3293515) (lf 8707755005684329529380) (lf 548883)) (node (lf 10920940896786378424328) (lf 954873082366558232) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 14430150867) (lf 16577822828) (lf 14430150867) (lf 14430150867)) (node (lf 13503584176538449985582) (lf 8191237151226128269324) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 147337511018500) (lf 3359103) (lf 9445804936808404729936) (lf 147337511018500)) (node (lf 8120639541) (lf 837768490630152236) (lf 8120639541) (lf 8120639541)) (node (lf 53332555816989) (lf 1062958370958917683) (lf 53332555816989) (lf 53332555816989)) (node (lf 974935) (lf 8707601871202370748430) (lf 974935) (lf 974935))) (node (node (lf 50029859659795) (lf 102263909990444) (lf 50029859659795) (lf 50029859659795)) (node (lf 8523341871) (lf 1144039663100477540) (lf 8523341871) (lf 8523341871)) (node (lf 6510321745) (lf 107761266884616) (lf 6510321745) (lf 6510321745)) (node (lf 115457138711701987074490430) (lf 107763145932836) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 122608365592719) (lf 139651400097918) (lf 122608365592719) (lf 122608365592719)) (node (lf 876623) (lf 990890333708189708) (lf 876623) (lf 876623)) (node (lf 108203214782563847118798886) (lf 9445777875628221857800) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326235) (lf 8117459189826991996954) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597603) (lf 3195229) (lf 7305793462074738245692) (lf 1597603)) (node (lf 59927477723173) (lf 9298275989428408090648) (lf 59927477723173) (lf 59927477723173)) (node (lf 1098999269653364932) (lf 999897533902471194) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1941737) (lf 8781587004781436207116) (lf 1941737) (lf 1941737))) (node (node (lf 14026924173) (lf 1008913529116033048) (lf 14026924173) (lf 14026924173)) (node (lf 105016045559963) (lf 1117015860944044076) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709890928797) (lf 1153035862406725683) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523849851) (lf 8117459183229922230286) (lf 8523849851) (lf 8523849851))) (node (node (lf 8043618171440365453450) (lf 123154631229486) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 135802974158899) (lf 581699) (lf 581699)) (node (lf 1153045214564942032) (lf 8781343808202534502408) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70926889590881) (lf 130854501072956) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10625612834976808796184) (lf 1035951072684589152) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1925339) (lf 9530433550) (lf 1925339) (lf 1925339)) (node (lf 66527500754985) (lf 9445372553860781031436) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375401) (lf 8781388857392947822624) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1105927) (lf 3424615) (lf 8781641078763290329156) (lf 1105927)) (node (lf 1466531) (lf 8264979100320919928860) (lf 1466531) (lf 1466531)) (node (lf 8120885333) (lf 1112496871106445348) (lf 8120885333) (lf 8120885333)) (node (lf 2023651) (lf 9445804899425009385484) (lf 2023651) (lf 2023651))) (node (node (lf 10109185075051814371347) (lf 1116999920441557020) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 68723570860077) (lf 8264979113515059462196) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701911) (lf 5239505895649074839560) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889607277) (lf 8781650056275731136526) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 103914386186381) (lf 107214866481210) (lf 103914386186381) (lf 103914386186381)) (node (lf 7822338331541218279556) (lf 936823494652878856) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930162520133) (lf 8191093033839028895752) (lf 59930162520133) (lf 59930162520133)) (node (lf 1157564759124410592) (lf 140750776959046) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 319523) (lf 1135033563021803622) (lf 319523) (lf 319523)) (node (lf 6376005711) (lf 1153019920428040206) (lf 6376005711) (lf 6376005711)) (node (lf 8255299691) (lf 8117261023746805940236) (lf 8255299691) (lf 8255299691)) (node (lf 3359031) (lf 8191291205416773091360) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740061028098481635332) (lf 3391859) (lf 8781695123058330501190) (lf 9740061028098481635332)) (node (lf 1515687) (lf 6862999530218191224862) (lf 1515687) (lf 1515687)) (node (lf 6376087635) (lf 1112519960850972708) (lf 6376087635) (lf 6376087635)) (node (lf 7852564565) (lf 8559982882616152113166) (lf 7852564565) (lf 7852564565))) (node (node (lf 1253401) (lf 1144001176099864606) (lf 1253401) (lf 1253401)) (node (lf 139100906021021) (lf 123158724870208) (lf 139100906021021) (lf 139100906021021)) (node (lf 8265145767599913156766) (lf 5682236760618164142088) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224653533) (lf 127553684439066) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 18144022421519) (lf 136348770959424) (lf 18144022421519) (lf 18144022421519)) (node (lf 114912455614661) (lf 693631316415168524) (lf 114912455614661) (lf 114912455614661)) (node (lf 134705812644037) (lf 8707754990291166740488) (lf 134705812644037) (lf 134705812644037)) (node (lf 3244301) (lf 130857453863016) (lf 3244301) (lf 3244301))) (node (node (lf 1026919682161262724) (lf 109961363685400) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16040714383) (lf 16577495108) (lf 16040714383) (lf 16040714383)) (node (lf 1639378441399517228) (lf 7231862344203410636812) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3547567) (lf 9445795903220870905888) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 8560226089090658467876) (lf 1138821)) (node (lf 7181131821) (lf 1035937875659374616) (lf 7181131821) (lf 7181131821)) (node (lf 14430134419) (lf 17181892736) (lf 14430134419) (lf 14430134419)) (node (lf 17114718415) (lf 9445615748240659480588) (lf 17114718415) (lf 17114718415))) (node (node (lf 918820095354028164) (lf 3211649) (lf 8707908158857985982556) (lf 918820095354028164)) (node (lf 8120639529) (lf 102258876825644) (lf 8120639529) (lf 8120639529)) (node (lf 53332555767837) (lf 990906273405468723) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023639) (lf 7305757407988951777294) (lf 2023639) (lf 2023639))) (node (node (lf 10404369013426501156891) (lf 13422911532) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 17114325151) (lf 1144052857240010876) (lf 17114325151) (lf 17114325151)) (node (lf 53332555735073) (lf 122054918258696) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445881521099734106334) (lf 122056797306916) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8191210140077751713934) (lf 1117009268907638868) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1486246157188972610) (lf 1044933529236733964) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 131407277777095) (lf 78074720927756) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440927) (lf 8781587012478017601562) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483101701) (lf 3342685) (lf 8781532987974186729532) (lf 2483101701)) (node (lf 4228243471) (lf 1026906483658653724) (lf 4228243471) (lf 4228243471)) (node (lf 6376054855) (lf 1071955127940530202) (lf 6376054855) (lf 6376054855)) (node (lf 17248886993) (lf 8707854071681992327180) (lf 17248886993) (lf 17248886993))) (node (node (lf 14027071631) (lf 1144021517937393688) (lf 14027071631) (lf 14027071631)) (node (lf 9224227824150620029082) (lf 1117018059967332396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 999920075568562268) (lf 139103053717661) (lf 139103053717661)) (node (lf 8255135803) (lf 8781541969884674048014) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537319477275) (lf 136352529055790) (lf 33537319477275) (lf 33537319477275)) (node (lf 1630403) (lf 806221308240166920) (lf 1630403) (lf 1630403)) (node (lf 1153045214430625952) (lf 7305631303900850290696) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 14167680482238421467232) (lf 120959433146436) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 10625756967207516209176) (lf 1135030264486920288) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 14027432133) (lf 1112477078420455438) (lf 14027432133) (lf 14027432133)) (node (lf 1621361843598311464) (lf 103363488743436) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3162411) (lf 8781496943784004911136) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764803079) (lf 3178861) (lf 8117504250012521594950) (lf 4764803079)) (node (lf 11363716799950966136882) (lf 1008916278163537948) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120885273) (lf 936847139790258212) (lf 8120885273) (lf 8120885273)) (node (lf 2056403) (lf 103363622961166) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 107212987269150) (lf 1237015) (lf 1237015)) (node (lf 68723839311925) (lf 1116991671687970868) (lf 68723839311925) (lf 68723839311925)) (node (lf 52232909938719) (lf 6051162634893771505672) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926889492541) (lf 9445777878926756741134) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 121506840682637) (lf 1116994970222878778) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 1044933528968298504) (lf 1630279) (lf 1630279)) (node (lf 59930430971941) (lf 9445471630853560107016) (lf 59930430971941) (lf 59930430971941)) (node (lf 3252619) (lf 129756331606096) (lf 3252619) (lf 3252619))) (node (node (lf 1351717) (lf 1144050654123114616) (lf 1351717) (lf 1351717)) (node (lf 7449731143) (lf 10737836064) (lf 7449731143) (lf 7449731143)) (node (lf 15906726115) (lf 9445426597056309575692) (lf 15906726115) (lf 15906726115)) (node (lf 3522871) (lf 8191345248612301635616) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1188972293469052934) (lf 3539315) (lf 8560280156475442823248) (lf 1188972293469052934)) (node (lf 1466535) (lf 123151745122344) (lf 1466535) (lf 1466535)) (node (lf 104576584825608357357961242) (lf 891820490371940420) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114389) (lf 7231844330904412749838) (lf 16712114389) (lf 16712114389))) (node (node (lf 2214797321) (lf 13086752808) (lf 2214797321) (lf 2214797321)) (node (lf 1135011022429913244) (lf 1135030259721961536) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 9371950412022486253726) (lf 7305550239107557474312) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139104664527037) (lf 90170691190816) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 52228882915343) (lf 139651063988288) (lf 52228882915343) (lf 52228882915343)) (node (lf 114912455614601) (lf 806234502648332300) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307497435301) (lf 8707800026287440527368) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162383) (lf 140753461313646) (lf 3162383) (lf 3162383))) (node (node (lf 6912548903) (lf 109961363701784) (lf 6912548903) (lf 6912548903)) (node (lf 22549241934) (lf 13960110160) (lf 22549241934) (lf 22549241934)) (node (lf 16980484331) (lf 8191093036038052151308) (lf 16980484331) (lf 16980484331)) (node (lf 3260741) (lf 8117414159328276348964) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 8117450188125295378468) (lf 155653)) (node (lf 57727112241161) (lf 900822190256504856) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101206735) (lf 14899634270) (lf 15101206735) (lf 15101206735)) (node (lf 1135037413930598604) (lf 7231970430594467725324) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13490135177) (lf 3473785) (lf 8707863116264642429008) (lf 13490135177)) (node (lf 1368215) (lf 123158724870184) (lf 1368215) (lf 1368215)) (node (lf 14967070931) (lf 1112516664463523908) (lf 14967070931) (lf 14967070931)) (node (lf 16443547861) (lf 8781370833098833657870) (lf 16443547861) (lf 16443547861))) (node (node (lf 101165338640520) (lf 136348770959400) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362592303) (lf 1144031966519083094) (lf 4362592303) (lf 4362592303)) (node (lf 53332690051105) (lf 8707502788712033533960) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445872513899808129212) (lf 120957017227296) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 122606352326811) (lf 125357748478052) (lf 122606352326811) (lf 122606352326811)) (node (lf 1044949476249747652) (lf 882803942651101196) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9003056068993060733092) (lf 8781641045777941495816) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326223) (lf 7674584209669826576410) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204359) (lf 3211609) (lf 8560289139485441769508) (lf 1204359)) (node (lf 4094009381) (lf 8265096191712208519192) (lf 4094009381) (lf 4094009381)) (node (lf 6241820741) (lf 891811142845382682) (lf 6241820741) (lf 6241820741)) (node (lf 1958125) (lf 8707754992490189996044) (lf 1958125) (lf 1958125))) (node (node (lf 1216014783430770703) (lf 83567380381720) (lf 9445804944504986124382) (lf 1216014783430770703)) (node (lf 136351858458776) (lf 138546787123244) (lf 136351858458776) (lf 136351858458776)) (node (lf 12839492374438441861148) (lf 1044949470746050640) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 113643749955258445950943288) (lf 7305793436785970806798) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 102814874558611) (lf 136348770959404) (lf 102814874558611) (lf 102814874558611)) (node (lf 11806208975238779568160) (lf 9150621006130030886998) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 70925010214945) (lf 6051225685288554807304) (lf 70925010214945) (lf 70925010214945)) (node (lf 2105473) (lf 107764756545596) (lf 2105473) (lf 2105473))) (node (node (lf 35736342749209) (lf 1026938372113596502) (lf 35736342749209) (lf 35736342749209)) (node (lf 1679499) (lf 1071933684510515212) (lf 1679499) (lf 1679499)) (node (lf 9076870068535266394310) (lf 7231763265011608305676) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244321) (lf 6936714450018637217824) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 8560181070686570725444) (lf 9463472261)) (node (lf 1466419) (lf 85766202294300) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 936836688792412192) (lf 122609976533143) (lf 122609976533143)) (node (lf 111830139851395718072385586) (lf 8781650055176219508748) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14027071629) (lf 109961632899100) (lf 14027071629) (lf 14027071629)) (node (lf 35738222026797) (lf 13422297134) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811278492) (lf 1044957171353976926) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17114816747) (lf 8191345238716696985614) (lf 17114816747) (lf 17114816747))) (node (node (lf 33537319477261) (lf 1008913530995081268) (lf 33537319477261) (lf 33537319477261)) (node (lf 1459212463387459588) (lf 9127780360) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15369789603) (lf 8781370829800298774536) (lf 15369789603) (lf 15369789603)) (node (lf 141304359002337) (lf 140750642741316) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10805813401) (lf 1117018061242564708) (lf 10805813401) (lf 10805813401)) (node (lf 13758931085) (lf 882803942785318926) (lf 13758931085) (lf 13758931085)) (node (lf 16712016101) (lf 122055186694156) (lf 16712016101) (lf 16712016101)) (node (lf 3359023) (lf 8707745996286051516448) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3342701) (lf 9445669823322025230406) (lf 11208351879)) (node (lf 1098981675520925874) (lf 9298167905236374257692) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1549291054145634328) (lf 1044933530847346724) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9224480056518695862450) (lf 122055320911886) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671562903) (lf 107212987432990) (lf 10671562903) (lf 10671562903)) (node (lf 68723570810925) (lf 1008908577555349562) (lf 68723570810925) (lf 68723570810925)) (node (lf 105785658228184424395685918) (lf 8117197971152999383048) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 114852675792889672658288700) (lf 90170288537626) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990895282853224602) (lf 116561319460928) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 127008023060679) (lf 806222408020246540) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678058756990325784612) (lf 7674728314962298044424) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3178761) (lf 129757136912476) (lf 3178761) (lf 3178761))) (node (node (lf 88255274378863047984037892) (lf 8264843990133075312664) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027448519) (lf 16577232932) (lf 14027448519) (lf 14027448519)) (node (lf 1941613) (lf 8117288045344570212364) (lf 1941613) (lf 1941613)) (node (lf 3195197) (lf 8707863089876363362336) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 286727) (lf 3162443) (lf 8117459195324550135844) (lf 286727)) (node (lf 10920724715757726105608) (lf 9150422813661565763608) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 6107603027) (lf 15838576691) (lf 6107603027) (lf 6107603027)) (node (lf 69826438094895) (lf 8781496932788888633356) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1269899) (lf 3375485) (lf 8781695128555888640080) (lf 1269899)) (node (lf 1515577) (lf 139651399532584) (lf 1515577) (lf 1515577)) (node (lf 16846119067) (lf 936857586157355078) (lf 16846119067) (lf 16846119067)) (node (lf 991351) (lf 8117306060842591354894) (lf 991351) (lf 991351))) (node (node (lf 32437673631771) (lf 13086605356) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341791) (lf 1144037464077221984) (lf 4228341791) (lf 4228341791)) (node (lf 70925010329681) (lf 87970057289736) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023726687) (lf 130852622024736) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 105014032031887) (lf 136352865214584) (lf 105014032031887) (lf 105014032031887)) (node (lf 1044949476249747592) (lf 1112497969007476748) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 57731273482311) (lf 9445732839631948070920) (lf 57731273482311) (lf 57731273482311)) (node (lf 3195163) (lf 7231970438291049119770) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3473755) (lf 8781713118765142343716) (lf 1335435)) (node (lf 7315365933) (lf 8486511163792654336024) (lf 7315365933) (lf 7315365933)) (node (lf 120960574963908) (lf 990876586591281178) (lf 120960574963908) (lf 120960574963908)) (node (lf 2105583) (lf 8191291194421656813580) (lf 2105583) (lf 2105583))) (node (node (lf 927828394254614662) (lf 954870333587488792) (lf 9445804952201567518828) (lf 927828394254614662)) (node (lf 4228341787) (lf 136352864600108) (lf 4228341787) (lf 4228341787)) (node (lf 121510733455517) (lf 1071971072536854608) (lf 121510733455517) (lf 121510733455517)) (node (lf 1121531563521933496) (lf 8707745986390446866446) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6862900449933387776138) (lf 13086752814) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11806492703664705568800) (lf 135798813253640) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 141302345490641) (lf 8191047997842755108872) (lf 141302345490641) (lf 141302345490641)) (node (lf 70927023808609) (lf 122058407919676) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 53328528777241) (lf 1026943869671735392) (lf 53328528777241) (lf 53328528777241)) (node (lf 1695883) (lf 1153057303689166860) (lf 1695883) (lf 1695883)) (node (lf 1908841) (lf 8559928838321111941132) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 8191093047033168429088) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3391845) (lf 8781587035567761784900) (lf 13221601413)) (node (lf 417811) (lf 810733699129049116) (lf 417811) (lf 417811)) (node (lf 1108007568553853078) (lf 1071944679626792992) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007251) (lf 9445777877827245113356) (lf 2007251) (lf 2007251))) (node (node (lf 1712289) (lf 1008892084880957468) (lf 1712289) (lf 1712289)) (node (lf 33539064504349) (lf 139651399532590) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690034775) (lf 1071984262045827123) (lf 53332690034775) (lf 53332690034775)) (node (lf 16846119099) (lf 9445723835731228196878) (lf 16846119099) (lf 16846119099))) (node (node (lf 10478164998020239958042) (lf 1116999922052169780) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 117111478853765) (lf 846751500763291656) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 7305649318299359805448) (lf 1876069) (lf 1876069)) (node (lf 141304224751841) (lf 127556637229126) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1008894837821505688) (lf 1144039659006836836) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8707854109071898083468) (lf 1044933529370951694) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1925227) (lf 140746884644876) (lf 1925227) (lf 1925227)) (node (lf 3391797) (lf 8117459193125526880288) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7305658333200028598407) (lf 3309935) (lf 8707863110767084290118) (lf 7305658333200028598407)) (node (lf 93696104730989123072213014) (lf 9150620974244193681436) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376104027) (lf 1071946878650048548) (lf 6376104027) (lf 6376104027)) (node (lf 8389566565) (lf 140747018862606) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429642899) (lf 1026907585788018718) (lf 14429642899) (lf 14429642899)) (node (lf 95509714830349899516968988) (lf 1117002671233892410) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 122610245099679) (lf 8781280757807751200776) (lf 122610245099679) (lf 122610245099679)) (node (lf 139105067049149) (lf 114359544709146) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 18144022454287) (lf 125353654517824) (lf 18144022454287) (lf 18144022454287)) (node (lf 8486430125394151096454) (lf 9396215820) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307497681061) (lf 8707745983091911983112) (lf 130307497681061) (lf 130307497681061)) (node (lf 3326217) (lf 129757271130206) (lf 3326217) (lf 3326217))) (node (node (lf 98967120789636) (lf 109961363652632) (lf 98967120789636) (lf 98967120789636)) (node (lf 13893165199) (lf 13153894451) (lf 13893165199) (lf 13893165199)) (node (lf 68726792429613) (lf 8781370831999322030092) (lf 68726792429613) (lf 68726792429613)) (node (lf 3408193) (lf 8781695102167609573408) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548899) (lf 3342667) (lf 8781541981979301953572) (lf 548899)) (node (lf 3154485283) (lf 963880281621315608) (lf 3154485283) (lf 3154485283)) (node (lf 14698586323) (lf 15972810803) (lf 14698586323) (lf 14698586323)) (node (lf 16040943847) (lf 8560172032700990390284) (lf 16040943847) (lf 16040943847))) (node (node (lf 147337511141389) (lf 3383707) (lf 8707863122861712195676) (lf 147337511141389)) (node (lf 4362543145) (lf 98960341893164) (lf 4362543145) (lf 4362543145)) (node (lf 68725718605909) (lf 1062958375723958342) (lf 68725718605909) (lf 68725718605909)) (node (lf 2040055) (lf 8781388847497343172622) (lf 2040055) (lf 2040055))) (node (node (lf 50031738740763) (lf 107214866432044) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341855) (lf 1117019164847833190) (lf 8523341855) (lf 8523341855)) (node (lf 8657838173) (lf 108860778528776) (lf 8657838173) (lf 8657838173)) (node (lf 141304358887647) (lf 108862657576996) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 7010483411371519295630) (lf 963886881576763476) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 745539) (lf 990868891822161932) (lf 745539) (lf 745539)) (node (lf 108203214755541699262988326) (lf 8781713103371979554824) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375389) (lf 8117504225823265783834) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3244381) (lf 8117450201319434911804) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 711654505984540700) (lf 59926403915789) (lf 59926403915789)) (node (lf 134155184283844) (lf 1044919782925033498) (lf 134155184283844) (lf 134155184283844)) (node (lf 17248919761) (lf 9445669791436188024844) (lf 17248919761) (lf 17248919761))) (node (node (lf 1171593) (lf 1026904287253135384) (lf 1171593) (lf 1171593)) (node (lf 138001394393243) (lf 1135030259721961516) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218701) (lf 1153035865829670992) (lf 139103322218701) (lf 139103322218701)) (node (lf 8389615707) (lf 8191246159524894654478) (lf 8389615707) (lf 8389615707))) (node (node (lf 8043618172539877081226) (lf 123151745310766) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 680003) (lf 135803645329459) (lf 680003) (lf 680003)) (node (lf 1013431976714698912) (lf 9445426594857286320136) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 70926889590849) (lf 140750105870396) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10625756950164884652056) (lf 1117015862219309152) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1794187) (lf 16577052686) (lf 1794187) (lf 1794187)) (node (lf 66527500738601) (lf 84671790792716) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408169) (lf 9445471644047699640352) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1006706695) (lf 3457383) (lf 8560289157077627813956) (lf 1006706695)) (node (lf 1466515) (lf 9371783744745506291740) (lf 1466515) (lf 1466515)) (node (lf 5839167513) (lf 891811143516471332) (lf 5839167513) (lf 5839167513)) (node (lf 2023635) (lf 84671925010446) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 1135014318951071772) (lf 10403111059) (lf 10403111059)) (node (lf 68723570860061) (lf 9297996781644673400884) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690001951) (lf 76974940848136) (lf 53332690001951) (lf 53332690001951)) (node (lf 68727732019261) (lf 9445732842930482954254) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 121506572230797) (lf 1008913531397734458) (lf 121506572230797) (lf 121506572230797)) (node (lf 8412634141899923931268) (lf 936847137911209992) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930162520101) (lf 8560027915313891016712) (lf 59930162520101) (lf 59930162520101)) (node (lf 3162371) (lf 120960238452816) (lf 3162371) (lf 3162371))) (node (node (lf 11208532131) (lf 1144040762276560998) (lf 11208532131) (lf 11208532131)) (node (lf 7449747535) (lf 10335182874) (lf 7449747535) (lf 7449747535)) (node (lf 909419) (lf 8559982881516640485388) (lf 909419) (lf 909419)) (node (lf 3408183) (lf 8560226086891635212320) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1188963496369373188) (lf 3424627) (lf 8781713137456840015942) (lf 1188963496369373188)) (node (lf 1515671) (lf 900822190659158046) (lf 1515671) (lf 1515671)) (node (lf 8255168603) (lf 990895278289027123) (lf 8255168603) (lf 8255168603)) (node (lf 7852564533) (lf 8707556835206096961550) (lf 7852564533) (lf 7852564533))) (node (node (lf 18143619768329) (lf 1144021518340046878) (lf 18143619768329) (lf 18143619768329)) (node (lf 139100905971869) (lf 136352864600128) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918371161194654) (lf 5903597689503081414664) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224653501) (lf 129752707727386) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 34636831121423) (lf 136352529055808) (lf 34636831121423) (lf 34636831121423)) (node (lf 128106595147973) (lf 720652909616037900) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474179749) (lf 8781541966586139164680) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260685) (lf 140753058660456) (lf 3260685) (lf 3260685))) (node (node (lf 1026919682161262724) (lf 1008889885857513496) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1712209) (lf 13289021510) (lf 1712209) (lf 1712209)) (node (lf 13429788191944845590572) (lf 7305649320498383061004) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3178821) (lf 9445804910420125663264) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3260753) (lf 8781587017975575740452) (lf 1204357)) (node (lf 1342130966160048162) (lf 1117002668952191000) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 8043744303020015894674) (lf 738675004706947098) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773485287) (lf 7674737324360576057356) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1171471) (lf 3277185) (lf 8781695135152958406748) (lf 1171471)) (node (lf 8120639513) (lf 1135009369000722476) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057693) (lf 999913472794427443) (lf 68725987057693) (lf 68725987057693)) (node (lf 2039929) (lf 8117414147233648443406) (lf 2039929) (lf 2039929))) (node (node (lf 10404369013426366930962) (lf 13423370284) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738356260897) (lf 8265105231896812109908) (lf 35738356260897) (lf 35738356260897)) (node (lf 70925010313249) (lf 127552476479496) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445881521099734106302) (lf 127554355527716) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1318945) (lf 1135023667417153620) (lf 1318945) (lf 1318945)) (node (lf 1695949) (lf 1044912087350706188) (lf 1695949) (lf 1695949)) (node (lf 131407277777063) (lf 5682236762817187397644) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490079) (lf 9445669799132769419290) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3162463) (lf 9445615774628938547260) (lf 4630585349)) (node (lf 7449468943) (lf 1035913683047612444) (lf 7449468943) (lf 7449468943)) (node (lf 6376054807) (lf 1153006175592538138) (lf 6376054807) (lf 6376054807)) (node (lf 2105577) (lf 8781641047976964751372) (lf 2105577) (lf 2105577))) (node (node (lf 1712271) (lf 878288799225069596) (lf 1712271) (lf 1712271)) (node (lf 1126003273486450842) (lf 1135043453861691436) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103053652125) (lf 1044956071842349148) (lf 139103053652125) (lf 139103053652125)) (node (lf 17114833147) (lf 9445624756539425865742) (lf 17114833147) (lf 17114833147))) (node (node (lf 51129505521691) (lf 138551552344110) (lf 51129505521691) (lf 51129505521691)) (node (lf 1728707) (lf 1112466082901360648) (lf 1728707) (lf 1728707)) (node (lf 6913040483) (lf 8117288043145546956808) (lf 6913040483) (lf 6913040483)) (node (lf 14167680482238152835136) (lf 122058944790596) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 123705863954589) (lf 1144037459983581280) (lf 123705863954589) (lf 123705863954589)) (node (lf 14832771277) (lf 806234502782550030) (lf 14832771277) (lf 14832771277)) (node (lf 15638257893) (lf 107761535320076) (lf 15638257893) (lf 15638257893)) (node (lf 3195179) (lf 7674728328156437577760) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1543626759) (lf 3195245) (lf 8191291226307494019142) (lf 1543626759)) (node (lf 11363716797751741530148) (lf 1035937875927810076) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8120967253) (lf 1112503468176310308) (lf 8120967253) (lf 8120967253)) (node (lf 2056371) (lf 107761669537806) (lf 2056371) (lf 2056371))) (node (node (lf 2080579607) (lf 86870747103262) (lf 2080579607) (lf 2080579607)) (node (lf 35738221912093) (lf 1135006070465888308) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825364451359) (lf 6936606350433440595976) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889361469) (lf 8781713106670514438158) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 121508719763613) (lf 1116999922454822970) (lf 121508719763613) (lf 121508719763613)) (node (lf 12027736550504854511682) (lf 1112516660436992008) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 57731139018789) (lf 7305757404690416893960) (lf 57731139018789) (lf 57731139018789)) (node (lf 3318163) (lf 130855843250256) (lf 3318163) (lf 3318163))) (node (node (lf 29140078370853) (lf 1144050657881211000) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302181903) (lf 12013797408) (lf 5302181903) (lf 5302181903)) (node (lf 16846266603) (lf 6051252709085342334988) (lf 16846266603) (lf 16846266603)) (node (lf 3359035) (lf 8560280130087163756576) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188972293469052932) (lf 3252619) (lf 8707854109065387671632) (lf 1188972293469052932)) (node (lf 1466519) (lf 125351036813352) (lf 1466519) (lf 1466519)) (node (lf 14967087323) (lf 1112497972765573188) (lf 14967087323) (lf 14967087323)) (node (lf 16712114357) (lf 8117288046444081840142) (lf 16712114357) (lf 16712114357))) (node (node (lf 3825410057) (lf 13423370280) (lf 3825410057) (lf 3825410057)) (node (lf 138551150198940) (lf 1144037459110920256) (lf 138551150198940) (lf 138551150198940)) (node (lf 1843297) (lf 7674485120582419595272) (lf 1843297) (lf 1843297)) (node (lf 139104664395965) (lf 103364830920736) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 86441664369572614550798358) (lf 116561655914580) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 128106595147913) (lf 738667312688955404) (lf 128106595147913) (lf 128106595147913)) (node (lf 134705543946405) (lf 8781587002582412951560) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211535) (lf 6051252716781923729434) (lf 3211535) (lf 3211535))) (node (node (lf 6912598055) (lf 1008889885857529880) (lf 6912598055) (lf 6912598055)) (node (lf 184724396580942) (lf 13959618640) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104127639781) (lf 8560027917512914272268) (lf 139104127639781) (lf 139104127639781)) (node (lf 3293509) (lf 8707709969688055742500) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 8707745998485074772004) (lf 286725)) (node (lf 31338833158153) (lf 7822257240352062128152) (lf 31338833158153) (lf 31338833158153)) (node (lf 15101206729) (lf 15570722920) (lf 15101206729) (lf 15101206729)) (node (lf 1957999) (lf 7305757406889440149516) (lf 1957999) (lf 1957999))) (node (node (lf 900803497552822404) (lf 3539321) (lf 8781650092559614853200) (lf 900803497552822404)) (node (lf 2023591) (lf 125357748158504) (lf 2023591) (lf 2023591)) (node (lf 16846151899) (lf 1062957276212330564) (lf 16846151899) (lf 16846151899)) (node (lf 16443547829) (lf 9445453619753585475598) (lf 16443547829) (lf 16443547829))) (node (node (lf 828750302635278472) (lf 136352529055784) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362592287) (lf 1035951073020133472) (lf 4362592287) (lf 4362592287)) (node (lf 6510338129) (lf 8781289765007005958152) (lf 6510338129) (lf 6510338129)) (node (lf 9335178535360133824700) (lf 122056528871456) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 122606352326799) (lf 125357748936804) (lf 122606352326799) (lf 122606352326799)) (node (lf 936859236700815496) (lf 891789696731340812) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9003074083391570215076) (lf 9445723832432693313544) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391763) (lf 8191093043734633545754) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1335431) (lf 3227993) (lf 8707863092075386617892) (lf 1335431)) (node (lf 3020201997) (lf 9150539907251877609496) (lf 3020201997) (lf 3020201997)) (node (lf 121510330785989) (lf 936833390257528858) (lf 121510330785989) (lf 121510330785989)) (node (lf 17248936169) (lf 8781541968785162420236) (lf 17248936169) (lf 17248936169))) (node (node (lf 9961593105864873598982) (lf 878300893584719896) (lf 8781713156148537688168) (lf 9961593105864873598982)) (node (lf 1531963) (lf 139646432968748) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441811996) (lf 1112516665268830288) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1153058410315284712) (lf 8117450176030667472910) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 102815008776339) (lf 136352529055788) (lf 102815008776339) (lf 102815008776339)) (node (lf 11806492703664705601592) (lf 9298276029010826690656) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 123710025212113) (lf 6936669400828223897608) (lf 123710025212113) (lf 123710025212113)) (node (lf 70927023841401) (lf 108864268189756) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 53328528793625) (lf 1117010368419266646) (lf 53328528793625) (lf 53328528793625)) (node (lf 1695939) (lf 1071955127001006092) (lf 1695939) (lf 1695939)) (node (lf 9076870068535266394278) (lf 7305550241306580729868) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277089) (lf 7231862355198526914592) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074084997) (lf 3342687) (lf 8117504248913009967172) (lf 11074084997)) (node (lf 434227) (lf 837755296490569756) (lf 434227) (lf 434227)) (node (lf 1108007568553951430) (lf 936847139521822752) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023669) (lf 9445732841830971326476) (lf 2023669) (lf 2023669))) (node (node (lf 1712269) (lf 109964250284060) (lf 1712269) (lf 1712269)) (node (lf 35738222026781) (lf 123158724870190) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298154428528259072156) (lf 1062971569863491678) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114816731) (lf 8560280120191559106574) (lf 17114816731) (lf 17114816731))) (node (node (lf 51129505521677) (lf 1026919680415924276) (lf 51129505521677) (lf 51129505521677)) (node (lf 1459221259480481796) (lf 16577003528) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15772475619) (lf 9445453616455050592264) (lf 15772475619) (lf 15772475619)) (node (lf 17249067257) (lf 114362497499206) (lf 17249067257) (lf 17249067257))) (node (node (lf 123705863938201) (lf 1117018065000661092) (lf 123705863938201) (lf 123705863938201)) (node (lf 15906611405) (lf 891811142040076302) (lf 15906611405) (lf 15906611405)) (node (lf 15638241481) (lf 127552744914956) (lf 15638241481) (lf 15638241481)) (node (lf 3440943) (lf 8781532972581023940640) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355835527) (lf 3162479) (lf 8191345269503022563398) (lf 13355835527)) (node (lf 1098979476296319140) (lf 9371954881531346681884) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1549304248956272664) (lf 1044925281490239524) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8389599349) (lf 127552879132686) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893319) (lf 109964250300446) (lf 10268893319) (lf 10268893319)) (node (lf 68723570810909) (lf 1135009369000771642) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862871) (lf 8190984947447971807240) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224768189) (lf 103364428267546) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 990895282853224588) (lf 117660831105088) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 127008023044231) (lf 1112467182681440268) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108474425541) (lf 8117450172732132589576) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211529) (lf 130856648556636) (lf 3211529) (lf 3211529))) (node (node (lf 88255274414894044026257412) (lf 6862900447727854010392) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14966989007) (lf 12616958003) (lf 14966989007) (lf 14966989007)) (node (lf 68726792478821) (lf 8191075021639542636556) (lf 68726792478821) (lf 68726792478821)) (node (lf 3309885) (lf 8781650066171335786528) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 548871) (lf 3195211) (lf 8191246171619522560036) (lf 548871)) (node (lf 10920940896786378440740) (lf 109961363849240) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 6107619411) (lf 15839158380) (lf 6107619411) (lf 6107619411)) (node (lf 13503584176538450182222) (lf 7305793435686459179020) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1155085) (lf 3391869) (lf 8781713142954398154832) (lf 1155085)) (node (lf 4362543157) (lf 1144037459110920232) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956933029675162) (lf 936857582130823238) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1040503) (lf 8191093037137563779086) (lf 1040503) (lf 1040503))) (node (node (lf 50029859676187) (lf 98965375057964) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341883) (lf 1035953272043389028) (lf 8523341883) (lf 8523341883)) (node (lf 53332689952801) (lf 90169080578056) (lf 53332689952801) (lf 53332689952801)) (node (lf 115457138711704186634747966) (lf 140748226822176) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 122606218076303) (lf 138551888470140) (lf 122606218076303) (lf 122606218076303)) (node (lf 1044949476249731208) (lf 936847138179645452) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 61029942616135) (lf 8707908112678497615880) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277083) (lf 8117450182627737239578) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3490139) (lf 9445795905419894161444) (lf 1335443)) (node (lf 7315234829) (lf 9150593950447406153752) (lf 7315234829) (lf 7315234829)) (node (lf 134155184283858) (lf 990890334647713818) (lf 134155184283858) (lf 134155184283858)) (node (lf 1958097) (lf 8560226075896518934540) (lf 1958097) (lf 1958097))) (node (node (lf 9597722761) (lf 963877532842246168) (lf 9597722761) (lf 9597722761)) (node (lf 8254873627) (lf 139651399532588) (lf 8254873627) (lf 8254873627)) (node (lf 123709890928845) (lf 1071971068510322768) (lf 123709890928845) (lf 123709890928845)) (node (lf 1153058410315186360) (lf 8781532962685419290638) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8043492070650799079562) (lf 13423370286) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11806492703664571351072) (lf 2023475) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 123709890896033) (lf 8559982879317617229832) (lf 123709890896033) (lf 123709890896033)) (node (lf 70927023808577) (lf 127555966140476) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 53330676293661) (lf 1026943867054456899) (lf 53330676293661) (lf 53330676293661)) (node (lf 1794243) (lf 9529876494) (lf 1794243) (lf 1794243)) (node (lf 66527500755045) (lf 8707502790911056789516) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309861) (lf 8560027928508030550048) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221798021) (lf 3359079) (lf 8560280149878373056580) (lf 13221798021)) (node (lf 1482931) (lf 8264952078723155656732) (lf 1482931) (lf 1482931)) (node (lf 9076798001593970114710) (lf 846766893926080548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007219) (lf 8781713105571002810380) (lf 2007219) (lf 2007219))) (node (node (lf 936836692953890952) (lf 1008913529384468508) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 68723570860085) (lf 1117015860944044078) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701915) (lf 1071984266676387944) (lf 69825498701915) (lf 69825498701915)) (node (lf 9372081034554964132026) (lf 8560289127390813863950) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 103914654638235) (lf 1135014320561684532) (lf 103914654638235) (lf 103914654638235)) (node (lf 125907571875973) (lf 882803942382665736) (lf 125907571875973) (lf 125907571875973)) (node (lf 59930430972003) (lf 7674584199774221926408) (lf 59930430972003) (lf 59930430972003)) (node (lf 17249050849) (lf 129755660517446) (lf 17249050849) (lf 17249050849))) (node (node (lf 1335331) (lf 1144039662764933220) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 1062947927880466446) (lf 1695823) (lf 1695823)) (node (lf 7449976939) (lf 6051225687487578062860) (lf 7449976939) (lf 7449976939)) (node (lf 3424565) (lf 9445624766435030515744) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3482023) (lf 8781650087062056714310) (lf 1122313)) (node (lf 1515699) (lf 837756396002181150) (lf 1515699) (lf 1515699)) (node (lf 8255152219) (lf 1071955128611618852) (lf 8255152219) (lf 8255152219)) (node (lf 8389566549) (lf 5903651735997144842254) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429708439) (lf 1116999920575774750) (lf 14429708439) (lf 14429708439)) (node (lf 103916399665309) (lf 1144024268998164538) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699579551) (lf 9445363544462503018504) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224719069) (lf 120956614574106) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 34636831121435) (lf 125357412614208) (lf 34636831121435) (lf 34636831121435)) (node (lf 8486466154191170060422) (lf 16577036300) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 125909316706469) (lf 9445615746041636225032) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178765) (lf 130856782774366) (lf 3178765) (lf 3178765))) (node (node (lf 125356406513826) (lf 1026904284635398168) (lf 125356406513826) (lf 125356406513826)) (node (lf 16040845519) (lf 13154803780) (lf 16040845519) (lf 16040845519)) (node (lf 1639378441399517284) (lf 9445453618654073847820) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3440961) (lf 9445777888822361391136) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 9518817198302440767492) (lf 3178833) (lf 8117504231320823922724) (lf 9518817198302440767492)) (node (lf 3959808045) (lf 1008916277895102488) (lf 3959808045) (lf 3959808045)) (node (lf 14295916691) (lf 15973376110) (lf 14295916691) (lf 14295916691)) (node (lf 17114718443) (lf 8707745985290935238668) (lf 17114718443) (lf 17114718443))) (node (node (lf 1206988891270258692) (lf 3473791) (lf 8781650099156684619868) (lf 1206988891270258692)) (node (lf 8120705081) (lf 1008905279020367916) (lf 8120705081) (lf 8120705081)) (node (lf 51133398294557) (lf 1062958371697426502) (lf 51133398294557) (lf 51133398294557)) (node (lf 2089207) (lf 9445471634152094990350) (lf 2089207) (lf 2089207))) (node (node (lf 10404224882845128286226) (lf 4496818220) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12819325087) (lf 1144040762612105318) (lf 12819325087) (lf 12819325087)) (node (lf 6510321697) (lf 114358336749576) (lf 6510321697) (lf 6510321697)) (node (lf 140204578824415) (lf 114360215797796) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 8191210140627843104918) (lf 1008922877850550356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 876611) (lf 1112511163147206668) (lf 876611) (lf 876611)) (node (lf 131407277777123) (lf 9445795890026731372552) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490077) (lf 8191291202118238208026) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3277149) (lf 8560172059089269456956) (lf 1089541)) (node (lf 59927477723149) (lf 6641539521041959993372) (lf 59927477723149) (lf 59927477723149)) (node (lf 1761367) (lf 1062947928685772826) (lf 1761367) (lf 1761367)) (node (lf 2105581) (lf 8191345237617185357836) (lf 2105581) (lf 2105581))) (node (node (lf 14026924169) (lf 1116999920173121560) (lf 14026924169) (lf 14026924169)) (node (lf 855787295844221082) (lf 1144037459110920236) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709890863261) (lf 1153057308252569680) (lf 123709890863261) (lf 123709890863261)) (node (lf 8389615675) (lf 8560181040999756775438) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 125353654517806) (lf 1286173) (lf 1286173)) (node (lf 811075) (lf 135805256138803) (lf 811075) (lf 811075)) (node (lf 9445746397716005126304) (lf 6936696422425988169736) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 70926889394241) (lf 108864805060676) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 10625756967207516225564) (lf 1117015860944044099) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1925259) (lf 806229005224329230) (lf 1925259) (lf 1925259)) (node (lf 1621361843598311524) (lf 87970325725196) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3457321) (lf 7231970441589584003104) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1543577607) (lf 3539303) (lf 8781695121958818873412) (lf 1543577607)) (node (lf 1482805) (lf 1008892084880932892) (lf 1482805) (lf 1482805)) (node (lf 8120967255) (lf 1112497970618089508) (lf 8120967255) (lf 8120967255)) (node (lf 2023603) (lf 87970459942926) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 1144021518205829148) (lf 14161240211) (lf 14161240211)) (node (lf 35738221977645) (lf 954862082686713908) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701855) (lf 5682227753418909384712) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889558125) (lf 8707908115977032499214) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121508719730843) (lf 1026922978950807610) (lf 121508719730843) (lf 121508719730843)) (node (lf 8412670170696942895236) (lf 990866690986631176) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 64328745951333) (lf 8707601867903835865096) (lf 64328745951333) (lf 64328745951333)) (node (lf 3195139) (lf 122059750096976) (lf 3195139) (lf 3195139))) (node (node (lf 15235063971) (lf 1135043453861691459) (lf 15235063971) (lf 15235063971)) (node (lf 5436465167) (lf 12013748250) (lf 5436465167) (lf 5436465167)) (node (lf 1007723) (lf 8707556834106585333772) (lf 1007723) (lf 1007723)) (node (lf 3424567) (lf 8707800039481580060704) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188972292462395396) (lf 3473779) (lf 9445804931310846591046) (lf 1188972292462395396)) (node (lf 2023609) (lf 1144024267119116318) (lf 2023609) (lf 2023609)) (node (lf 6376087579) (lf 1044938474622779443) (lf 6376087579) (lf 6376087579)) (node (lf 16980582645) (lf 6051252710184853962766) (lf 16980582645) (lf 16980582645))) (node (node (lf 1677910025) (lf 13086588968) (lf 1677910025) (lf 1677910025)) (node (lf 103916332548252) (lf 139651399532608) (lf 103916332548252) (lf 103916332548252)) (node (lf 9371954918371161129118) (lf 6936615357632695353352) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224522429) (lf 130852219371546) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 52229017165839) (lf 138551552344128) (lf 52229017165839) (lf 52229017165839)) (node (lf 110514274869385) (lf 720652914179440652) (lf 110514274869385) (lf 110514274869385)) (node (lf 134706081079493) (lf 9445624753240890982408) (lf 134706081079493) (lf 134706081079493)) (node (lf 3293453) (lf 130857722298476) (lf 3293453) (lf 3293453))) (node (node (lf 125356406513796) (lf 1116976278525018136) (lf 125356406513796) (lf 125356406513796)) (node (lf 184724396580942) (lf 16577511494) (lf 184724396580942) (lf 184724396580942)) (node (lf 1639378441399468076) (lf 7674584201973245181964) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3195205) (lf 7231970443788607258660) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3293521) (lf 8191345250811324891172) (lf 1335429)) (node (lf 1342130966965370924) (lf 1135017067461705752) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1744981) (lf 806234503587856410) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983758) (lf 8117459182130410602508) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 25840603750407) (lf 3309953) (lf 9445777921807710224476) (lf 25840603750407)) (node (lf 12416622745) (lf 1144016568389681196) (lf 12416622745) (lf 12416622745)) (node (lf 68725718556701) (lf 999913474472263760) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034805) (lf 8560136005003482988558) (lf 8658034805) (lf 8658034805))) (node (node (lf 10404369013426501148690) (lf 125353654517804) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738222010401) (lf 9150548947436481200212) (lf 35738222010401) (lf 35738222010401)) (node (lf 8657838161) (lf 129751499767816) (lf 8657838161) (lf 8657838161)) (node (lf 9445881521099733975230) (lf 129753378816036) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 18144022470681) (lf 1144030866671910996) (lf 18144022470681) (lf 18144022470681)) (node (lf 1679555) (lf 1112516660705427468) (lf 1679555) (lf 1679555)) (node (lf 128108608413863) (lf 5903597691702104670220) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522847) (lf 8560280126788628873242) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483134469) (lf 3211615) (lf 8781541995173441486908) (lf 2483134469)) (node (lf 61026049777679) (lf 1116978477548240924) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232641470535) (lf 846764694902824992) (lf 52232641470535) (lf 52232641470535)) (node (lf 1908945) (lf 9445723834631716569100) (lf 1908945) (lf 1908945))) (node (node (lf 1155209) (lf 878300893853155356) (lf 1155209) (lf 1155209)) (node (lf 1126004372998078618) (lf 1144050653250650156) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298167940976811344076) (lf 1062970470351863900) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980599019) (lf 8560226076996030562318) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537051025421) (lf 878304193998700596) (lf 33537051025421) (lf 33537051025421)) (node (lf 1859779) (lf 806222407751811080) (lf 1859779) (lf 1859779)) (node (lf 7181492323) (lf 8191075019440519381000) (lf 7181492323) (lf 7181492323)) (node (lf 14167680481138641207360) (lf 127556503011396) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 10805829785) (lf 1144037463741677664) (lf 10805829785) (lf 10805829785)) (node (lf 14027432077) (lf 1112479277443743758) (lf 14027432077) (lf 14027432077)) (node (lf 136904835916005) (lf 108861046964236) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244331) (lf 8117450185926272122912) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764852231) (lf 3244397) (lf 8560226107782356140102) (lf 4764852231)) (node (lf 103916265447589) (lf 1117002669220626460) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510256153) (lf 990882084149420068) (lf 6510256153) (lf 6510256153)) (node (lf 1859795) (lf 108861181181966) (lf 1859795) (lf 1859795))) (node (node (lf 5838725143) (lf 837756401438113822) (lf 5838725143) (lf 5838725143)) (node (lf 68723839311917) (lf 1008916279774150708) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825364418591) (lf 7231754255613330292744) (lf 69825364418591) (lf 69825364418591)) (node (lf 68727329366109) (lf 9445795893325266255886) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719730829) (lf 1135014320964337722) (lf 121508719730829) (lf 121508719730829)) (node (lf 12027664488512300269574) (lf 1062947927477813256) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 64328745918533) (lf 8117414143935113560072) (lf 64328745918533) (lf 64328745918533)) (node (lf 3326211) (lf 140751448047696) (lf 3326211) (lf 3326211))) (node (node (lf 55528357437477) (lf 1144052856904466556) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449862223) (lf 10738393120) (lf 7449862223) (lf 7449862223)) (node (lf 16040943843) (lf 6936696424625011425292) (lf 16040943843) (lf 16040943843)) (node (lf 3440955) (lf 8707854082677108604960) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13490004103) (lf 3408249) (lf 8781641085360360095824) (lf 13490004103)) (node (lf 1564839) (lf 126450682658856) (lf 1564839) (lf 1564839)) (node (lf 14832853203) (lf 936856486645727300) (lf 14832853203) (lf 14832853203)) (node (lf 16980549861) (lf 8191075022739054264334) (lf 16980549861) (lf 16980549861))) (node (node (lf 828750302635278472) (lf 123158389325864) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1135011022429913244) (lf 1144030867007455316) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 6510338141) (lf 8117206978352254140424) (lf 6510338141) (lf 6510338141)) (node (lf 139104127525053) (lf 107762877497376) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88521357615255) (lf 117661167542358) (lf 88521357615255) (lf 88521357615255)) (node (lf 128107132035269) (lf 846753699786547212) (lf 128107132035269) (lf 128107132035269)) (node (lf 9003074085041039229124) (lf 8191345235418162102280) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244303) (lf 8560009910810986151962) (lf 3244303) (lf 3244303))) (node (node (lf 15503515811) (lf 810731500105793560) (lf 15503515811) (lf 15503515811)) (node (lf 184724396580942) (lf 16577593424) (lf 184724396580942) (lf 184724396580942)) (node (lf 16980484325) (lf 8707601870102859120652) (lf 16980484325) (lf 16980484325)) (node (lf 3342661) (lf 8781496945983028166692) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 8781532974780047196196) (lf 548869)) (node (lf 57727112224777) (lf 7896044216647034552344) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712329) (lf 15570231400) (lf 1712329) (lf 1712329)) (node (lf 69826438324271) (lf 8117414146134136815628) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1155211) (lf 3187075) (lf 9445732879214366670928) (lf 1155211)) (node (lf 2023575) (lf 126457259802664) (lf 2023575) (lf 2023575)) (node (lf 14967070875) (lf 1112519962998456388) (lf 14967070875) (lf 14967070875)) (node (lf 16443416757) (lf 7231862345302922264590) (lf 16443416757) (lf 16443416757))) (node (node (lf 101165808427144) (lf 138551552344104) (lf 101165808427144) (lf 101165808427144)) (node (lf 8523358271) (lf 1117015866312949856) (lf 8523358271) (lf 8523358271)) (node (lf 8657838175) (lf 9445372551661757775880) (lf 8657838175) (lf 8657838175)) (node (lf 9445872510601273245884) (lf 127554087092256) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 122608365609119) (lf 126457260564582) (lf 122608365609119) (lf 122608365609119)) (node (lf 8560226109437932765320) (lf 891811141905858572) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9003074085041038983332) (lf 8707863076682223829000) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277079) (lf 8560027925209495666714) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3277145) (lf 8781650068370359042084) (lf 1597575)) (node (lf 7315234853) (lf 8265105198911463276568) (lf 7315234853) (lf 7315234853)) (node (lf 134705007206597) (lf 936833392875012122) (lf 134705007206597) (lf 134705007206597)) (node (lf 1958121) (lf 9445624755439914237964) (lf 1958121) (lf 1958121))) (node (node (lf 10671480967) (lf 107212584779800) (lf 9445795942803289505896) (lf 10671480967)) (node (lf 4228358203) (lf 123158724870188) (lf 4228358203) (lf 4228358203)) (node (lf 123709890978005) (lf 1062963873282097232) (lf 123709890978005) (lf 123709890978005)) (node (lf 9445854497302812360888) (lf 8191237152325639897102) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 120407194820755) (lf 138551552344108) (lf 120407194820755) (lf 120407194820755)) (node (lf 96718788228421268288241696) (lf 9372063005305799114848) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 141302345490653) (lf 7674539163777948139528) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023841377) (lf 114361826410556) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 53330676293663) (lf 1135024766928781398) (lf 53330676293663) (lf 53330676293663)) (node (lf 1794255) (lf 1071933685114978316) (lf 1794255) (lf 1794255)) (node (lf 9076870068535266164902) (lf 8117206980551277395980) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326241) (lf 7674584212968361459744) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 8560226106682844512324) (lf 13221568645)) (node (lf 483379) (lf 1008892084880785436) (lf 483379) (lf 483379)) (node (lf 1108007568553951382) (lf 1044923081459916832) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056437) (lf 8707908114877520871436) (lf 2056437) (lf 2056437))) (node (node (lf 1319049) (lf 954870333855924252) (lf 1319049) (lf 1319049)) (node (lf 68723839311931) (lf 125357748158510) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976408625308) (lf 1071978764487606323) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17114816699) (lf 8707854072781503954958) (lf 17114816699) (lf 17114816699))) (node (node (lf 51131384602653) (lf 1026927929504596020) (lf 51131384602653) (lf 51131384602653)) (node (lf 11953940565910645915652) (lf 806229004821676040) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15504007331) (lf 6936714436824497684488) (lf 15504007331) (lf 15504007331)) (node (lf 17249067233) (lf 120959567364166) (lf 17249067233) (lf 17249067233))) (node (node (lf 15100813469) (lf 1135032459752079460) (lf 15100813469) (lf 15100813469)) (node (lf 14832738445) (lf 936847138313863182) (lf 14832738445) (lf 14832738445)) (node (lf 16712016073) (lf 129751768203276) (lf 16712016073) (lf 16712016073)) (node (lf 3457327) (lf 9445615759235775758368) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355901063) (lf 3211631) (lf 8707854103567829532742) (lf 13355901063)) (node (lf 1098981675319574692) (lf 8486529180390187106332) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1549304248956256280) (lf 1062947929356861476) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8121131109) (lf 129751902421006) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429659287) (lf 963857191004717086) (lf 14429659287) (lf 14429659287)) (node (lf 95509714830349899919622172) (lf 1008916280176803898) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123710025162911) (lf 8559919828922833928200) (lf 123710025162911) (lf 123710025162911)) (node (lf 139105067180253) (lf 107762474844186) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1302559) (lf 123154631229504) (lf 1302559) (lf 1302559)) (node (lf 8486466157489772093634) (lf 9395658764) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108474425509) (lf 8191237149027105013768) (lf 128108474425509) (lf 128108474425509)) (node (lf 3227913) (lf 140752253354076) (lf 3227913) (lf 3227913))) (node (node (lf 125906229436579) (lf 83565836828696) (lf 125906229436579) (lf 125906229436579)) (node (lf 14966972615) (lf 12617932860) (lf 14966972615) (lf 14966972615)) (node (lf 59930565189677) (lf 8560009903114404757516) (lf 59930565189677) (lf 59930565189677)) (node (lf 3350935) (lf 9445732852826087604256) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3260747) (lf 8560181053094384680996) (lf 286739)) (node (lf 89464347826474012186542088) (lf 1008889885857677336) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 6107586579) (lf 15838666860) (lf 6107586579) (lf 6107586579)) (node (lf 13503516619794991923246) (lf 7674728317161321299980) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 147336437276676) (lf 3416479) (lf 9445795929609149972560) (lf 147336437276676)) (node (lf 3825639465) (lf 136347495284780) (lf 3825639465) (lf 3825639465)) (node (lf 1810525) (lf 1112503470458011718) (lf 1810525) (lf 1810525)) (node (lf 974951) (lf 8560027918612425900046) (lf 974951) (lf 974951))) (node (node (lf 50031738724379) (lf 107214463729708) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228243487) (lf 1117018065336205412) (lf 4228243487) (lf 4228243487)) (node (lf 70925010329633) (lf 103363220307976) (lf 70925010329633) (lf 70925010329633)) (node (lf 115457138711704186634616894) (lf 103365099356196) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122606218043535) (lf 139651399639166) (lf 122606218043535) (lf 122606218043535)) (node (lf 745551) (lf 990868890009886732) (lf 745551) (lf 745551)) (node (lf 61029808365639) (lf 8781695088973470040072) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293467) (lf 7674737332057157451802) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597587) (lf 3178845) (lf 9445804912619148918820) (lf 1597587)) (node (lf 33538124849165) (lf 9298167903037351002136) (lf 33538124849165) (lf 33538124849165)) (node (lf 134154714497220) (lf 999883785980239898) (lf 134154714497220) (lf 134154714497220)) (node (lf 17248919785) (lf 8707800028486463782924) (lf 17248919785) (lf 17248919785))) (node (node (lf 1171597) (lf 1008889885857701912) (lf 1171597) (lf 1171597)) (node (lf 94905178124558541550665754) (lf 1008922871206674476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218709) (lf 1112519963803762768) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056315) (lf 9445615749340171108366) (lf 2056315) (lf 2056315))) (node (node (lf 8043618172539944263818) (lf 117657073008686) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 565315) (lf 135800692301860) (lf 565315) (lf 565315)) (node (lf 141302345474209) (lf 8707556831907562078216) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023611969) (lf 129754989428796) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 53330676293657) (lf 1026943873429831776) (lf 53330676293657) (lf 53330676293657)) (node (lf 1925315) (lf 12013649934) (lf 1925315) (lf 1925315)) (node (lf 57731273498665) (lf 8781289767206029213708) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326245) (lf 8707601881097975398432) (lf 3326245) (lf 3326245)))) (node (node (node (lf 882795696314450053) (lf 3408231) (lf 8707854102468317904964) (lf 882795696314450053)) (node (lf 1532083) (lf 837755296893321244) (lf 1532083) (lf 1532083)) (node (lf 6510272597) (lf 882803944261713956) (lf 6510272597) (lf 6510272597)) (node (lf 2056439) (lf 9445795892225754628108) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 1026906486276390940) (lf 1204243) (lf 1204243)) (node (lf 33539064438813) (lf 837768491032854580) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690034719) (lf 1071984262649856104) (lf 53332690034719) (lf 53332690034719)) (node (lf 2072701) (lf 8707863079980758712334) (lf 2072701) (lf 2072701))) (node (node (lf 121506840682651) (lf 1144021519816441908) (lf 121506840682651) (lf 121506840682651)) (node (lf 8412670172896167502018) (lf 891811141637423112) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731139264581) (lf 8117306057544056471560) (lf 57731139264581) (lf 57731139264581)) (node (lf 17249018081) (lf 130855172161606) (lf 17249018081) (lf 17249018081))) (node (node (lf 303139) (lf 1117019164512288870) (lf 303139) (lf 303139)) (node (lf 5436465223) (lf 1071955127135223822) (lf 5436465223) (lf 5436465223)) (node (lf 893035) (lf 7305604284502109274124) (lf 893035) (lf 893035)) (node (lf 3473717) (lf 8117504229121800667168) (lf 3473717) (lf 3473717)))) (node (node (node (lf 22541666164743) (lf 3359091) (lf 9445732873716808532038) (lf 22541666164743)) (node (lf 1564857) (lf 109961766338590) (lf 1564857) (lf 1564857)) (node (lf 6241869851) (lf 1071946879254511652) (lf 6241869851) (lf 6241869851)) (node (lf 8389566517) (lf 6936669404126758780942) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429642887) (lf 1135014319085289502) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021045) (lf 9298167921729048674362) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161194702) (lf 78074452492296) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224719037) (lf 122056126218266) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 52229017165851) (lf 126456924258368) (lf 52229017165851) (lf 52229017165851)) (node (lf 8486466157489704943750) (lf 693631311851765772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307766132933) (lf 8117459179931387346952) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195149) (lf 129757942218856) (lf 3195149) (lf 3195149))) (node (node (lf 125355399856260) (lf 837753097467297816) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972559) (lf 13154312260) (lf 14966972559) (lf 14966972559)) (node (lf 1639370194860933164) (lf 6936714439023520940044) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3522881) (lf 8781713116566119088160) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 8191291207615796346916) (lf 1106053)) (node (lf 7181033517) (lf 1026930676404617240) (lf 7181033517) (lf 7181033517)) (node (lf 14698602707) (lf 16577839214) (lf 14698602707) (lf 14698602707)) (node (lf 17114718439) (lf 8781532961585907662860) (lf 17114718439) (lf 17114718439))) (node (node (lf 10537246853) (lf 3539327) (lf 9445732885811436437596) (lf 10537246853)) (node (lf 3825541145) (lf 1135006070465789996) (lf 3825541145) (lf 3825541145)) (node (lf 68725718605853) (lf 1071965570347876403) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023655) (lf 7231970431693979353102) (lf 2023655) (lf 2023655))) (node (node (lf 10404368998033204142098) (lf 13086752812) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 17114325179) (lf 1144050658216755320) (lf 17114325179) (lf 17114325179)) (node (lf 70925010313297) (lf 120955406614536) (lf 70925010313297) (lf 70925010313297)) (node (lf 140203773386943) (lf 120957285662756) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8191210140627843072142) (lf 1026937272601968724) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 876635) (lf 1044912086343639052) (lf 876635) (lf 876635)) (node (lf 128108608643271) (lf 9445804897225986129928) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359007) (lf 8560226083593100328986) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3293533) (lf 8707746011679214305340) (lf 872488965)) (node (lf 3154436111) (lf 109961632088092) (lf 3154436111) (lf 3154436111)) (node (lf 5839151175) (lf 1071941381091909658) (lf 5839151175) (lf 5839151175)) (node (lf 1941713) (lf 8560280119092047478796) (lf 1941713) (lf 1941713))) (node (node (lf 1319055) (lf 1135014318682636312) (lf 1319055) (lf 1319055)) (node (lf 1126004373065261234) (lf 1035953265466703916) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103322218653) (lf 999920069864292403) (lf 139103322218653) (lf 139103322218653)) (node (lf 8523833403) (lf 8707754993589701623822) (lf 8523833403) (lf 8523833403))) (node (node (lf 18143888236557) (lf 125357412614190) (lf 18143888236557) (lf 18143888236557)) (node (lf 1614019) (lf 135805658841139) (lf 1614019) (lf 1614019)) (node (lf 1153045214564843680) (lf 7231844327605877866504) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 70926620958785) (lf 114362363281476) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 10625756967207516225560) (lf 1117015865977405536) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8634058124478226382986) (lf 1112473779885522958) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1621353597059760168) (lf 90169349013516) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3522857) (lf 7305757417884556427296) (lf 3522857) (lf 3522857)))) (node (node (node (lf 2617319431) (lf 3309929) (lf 8781713136357328388164) (lf 2617319431)) (node (lf 93091568025198314593337380) (lf 1026906483658850332) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510272537) (lf 936838887815667748) (lf 6510272537) (lf 6510272537)) (node (lf 2056419) (lf 90169483231246) (lf 2056419) (lf 2056419))) (node (node (lf 945853788618670227) (lf 86870747086878) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35738221977629) (lf 1008905279020466228) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825364451415) (lf 5903588682303826657288) (lf 69825364451415) (lf 69825364451415)) (node (lf 70926889492573) (lf 8781695092272004923406) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 103914654638221) (lf 1116994971498381370) (lf 103914654638221) (lf 103914654638221)) (node (lf 8412670172895966150788) (lf 999873890375589896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930430971973) (lf 8781388844198808289288) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227907) (lf 127557308317776) (lf 3227907) (lf 3227907))) (node (node (lf 1017911383462019235) (lf 1135043458626453624) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 6375989319) (lf 16577151002) (lf 6375989319) (lf 6375989319)) (node (lf 16040960235) (lf 8781343810401557757964) (lf 16040960235) (lf 16040960235)) (node (lf 3473719) (lf 8781587015776552484896) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9740061028098481635332) (lf 3506547) (lf 8191345275000580702288) (lf 9740061028098481635332)) (node (lf 1564851) (lf 3087368232) (lf 1564851) (lf 1564851)) (node (lf 8255135771) (lf 1071960072789655603) (lf 8255135771) (lf 8255135771)) (node (lf 16712114405) (lf 6936696425724523053070) (lf 16712114405) (lf 16712114405))) (node (node (lf 31338296188937) (lf 107214463729704) (lf 31338296188937) (lf 31338296188937)) (node (lf 138551150198964) (lf 1117015860944044096) (lf 138551150198964) (lf 138551150198964)) (node (lf 9371954918370892693662) (lf 7231763262812585050120) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139104664527069) (lf 140747824168986) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 17044242358287) (lf 139647305891904) (lf 17044242358287) (lf 17044242358287)) (node (lf 128107132035271) (lf 738667308125552652) (lf 128107132035271) (lf 128107132035271)) (node (lf 134706081079461) (lf 8560226073697495678984) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326221) (lf 140753327095916) (lf 3326221) (lf 3326221))) (node (node (lf 3154452519) (lf 1134990677302935576) (lf 3154452519) (lf 3154452519)) (node (lf 184724396580942) (lf 13959299123) (lf 184724396580942) (lf 184724396580942)) (node (lf 15906726117) (lf 8117306059743079727116) (lf 15906726117) (lf 15906726117)) (node (lf 3227973) (lf 7305757420083579682852) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 8707854084876131860516) (lf 1597573)) (node (lf 1342130966965354530) (lf 1144024266716463128) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6241820755) (lf 846761396367941658) (lf 6241820755) (lf 6241820755)) (node (lf 16040960233) (lf 8191246158425383026700) (lf 16040960233) (lf 16040960233))) (node (node (lf 1216014782356905990) (lf 878287699444989976) (lf 8781713149551467921500) (lf 1216014782356905990)) (node (lf 16711622837) (lf 123151745286188) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861204) (lf 1044949469739221043) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658034793) (lf 8707709957593427836942) (lf 8658034793) (lf 8658034793))) (node (node (lf 87421711769747) (lf 125357412614188) (lf 87421711769747) (lf 87421711769747)) (node (lf 70922862567457) (lf 9150593983432754987092) (lf 70922862567457) (lf 70922862567457)) (node (lf 6510223393) (lf 130851011411976) (lf 6510223393) (lf 6510223393)) (node (lf 9445881518900173848766) (lf 130852890460196) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 35736342749213) (lf 1008923973604081750) (lf 35736342749213) (lf 35736342749213)) (node (lf 1794253) (lf 1062947927746248716) (lf 1794253) (lf 1794253)) (node (lf 131407143526599) (lf 6051171644292049518604) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178785) (lf 8707854079378573721626) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630618117) (lf 3244383) (lf 8560280145480326545468) (lf 4630618117)) (node (lf 61027123585039) (lf 810733698323677212) (lf 61027123585039) (lf 61027123585039)) (node (lf 103367511432038389123694614) (lf 882793492458659872) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2105553) (lf 8560289126291302236172) (lf 2105553) (lf 2105553))) (node (node (lf 14026907785) (lf 878304192388087836) (lf 14026907785) (lf 14026907785)) (node (lf 1548349) (lf 1144052852273938476) (lf 1548349) (lf 1548349)) (node (lf 8265136760400524181660) (lf 1071977664975962163) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980599003) (lf 8707800029585975410702) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237069837) (lf 107214463828020) (lf 51129237069837) (lf 51129237069837)) (node (lf 1613893) (lf 9127223304) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 8560009900915381501960) (lf 15504023779) (lf 15504023779)) (node (lf 141304359002361) (lf 129755526299716) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 123705863954585) (lf 1035953267949748324) (lf 123705863954585) (lf 123705863954585)) (node (lf 14832738501) (lf 846775145766289422) (lf 14832738501) (lf 14832738501)) (node (lf 16712016103) (lf 114358605185036) (lf 16712016103) (lf 16712016103)) (node (lf 3309867) (lf 8191237162221244547104) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355786375) (lf 3260781) (lf 8707800060372300988486) (lf 13355786375)) (node (lf 134702859460773) (lf 1144024266984898588) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120868889) (lf 999897534573559844) (lf 8120868889) (lf 8120868889)) (node (lf 1859763) (lf 114358739402766) (lf 1859763) (lf 1859763))) (node (node (lf 84023517438318590189256710) (lf 837756396606275614) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 68723839311901) (lf 1144024268595511348) (lf 68723839311901) (lf 68723839311901)) (node (lf 105784551419033653416149022) (lf 7305541231908302716936) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 68726792364093) (lf 9445804900524521013262) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 846764701413228684) (lf 1144021520219095098) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12027736546106338197510) (lf 1071931485487259656) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 59930162274341) (lf 8560136001704948105224) (lf 59930162274341) (lf 59930162274341)) (node (lf 3547567) (lf 122060555403356) (lf 3547567) (lf 3547567))) (node (node (lf 55528894308389) (lf 702645109048705048) (lf 55528894308389) (lf 55528894308389)) (node (lf 6375989263) (lf 16577200160) (lf 6375989263) (lf 6375989263)) (node (lf 16846282987) (lf 7231844329804901122060) (lf 16846282987) (lf 16846282987)) (node (lf 3473723) (lf 8781641058972081029152) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10268778629) (lf 3424633) (lf 9445723872015111913552) (lf 10268778629)) (node (lf 1564823) (lf 139646432804904) (lf 1564823) (lf 1564823)) (node (lf 16846135515) (lf 999906881429028932) (lf 16846135515) (lf 16846135515)) (node (lf 16980549845) (lf 8560009904213916385294) (lf 16980549845) (lf 16980549845))) (node (node (lf 87971199107208) (lf 125353654517800) (lf 87971199107208) (lf 87971199107208)) (node (lf 138551150149788) (lf 1008923977697722454) (lf 138551150149788) (lf 138551150149788)) (node (lf 53332690051153) (lf 8190993954647226564616) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872513900345131228) (lf 108862389141536) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88521357615247) (lf 123158724870211) (lf 88521357615247) (lf 88521357615247)) (node (lf 114912455598217) (lf 846775145632071692) (lf 114912455598217) (lf 114912455598217)) (node (lf 9003074085041039229092) (lf 8560280116893024223240) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260687) (lf 8707583863400931000346) (lf 3260687) (lf 3260687))) (node (node (lf 126455045701766) (lf 900818891721572376) (lf 126455045701766) (lf 126455045701766)) (node (lf 22549364817) (lf 14764703795) (lf 22549364817) (lf 22549364817)) (node (lf 15906676941) (lf 8781388846397831544844) (lf 15906676941) (lf 15906676941)) (node (lf 3162439) (lf 7305793448880598712356) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p36534 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x146c25151e98db21b7c76551e7816239a2428c88110a147962088662a35346a42f8487190e2190a8f1c02503dd1e6e423879aa3c304e477551df8a9617ba3b4c8690ed1477601f85570eb1476e28a84a0a3b303e403c51d782de475628491d381f206ca8e8c38f08460ffc8e7c4a1239b20c440b485b90b6222440b51cb8eee1f9c40f9170a38b1074262407b877e471203cc07b000201e28e4c4232275450e87785572285471619b91c50979471e21384252381471621384252385208644387f28f3f220441042b7849e0ada3c4c789110e1e7a8b1c47b22c51e9e3f387a6a38747041db513f8d3244fa8e0c5df0bba198a8dfd1bd20c20f7482d51bd87a60f4483651bb88f6468489084f48e2f1c5c27a51b98d820ada8dbc33d0cc51f8e44487e2a36b140425151b3a1e621628d8c7e70eed3d261e88f48a35f21a43d24831911220c2224c699089146b640b91ab8a3e0ffa8d4c85f21d6128a8d3c4fb07fd469623d84f4a34311ec38991a0a34711ec8d0c52709e9467e29183fea33b051c251519b866e0f0c025857306a5466640b9194a32f00dc8c851958a3a0ffa8c9c037012146461c89180a31f1a6434a84f8a31b1a6434a84eea31709e432f85a4a31300dc03a478d90d21e326efc51f1bbd461e2888da68ddf011c04246e58dca1bbc331518580be0dd41b55183943e118458b5181a2f602428bfc6df046a05242f890c1012520de4308836a2fb094c1288032a2f743042f851798a22147c7ec51778a2238d28bac59906e60daa0c2c18509e1421e40f883907ee0e3c25045138a26421c2828511212d421e289907f09fa421a289c5070a3a144c83b40298052006c1e48098a2e707e485651718a320ffa8b7d0c10bdd21864218860a2db0f0c04c44f7809a0d52279c4f7074e13ca8b5c3a9076213c230cc6190c2a0eda8b4c0eb088d0a3e34a8317051d1c7634a871ca2cf093414e8262856b093c15a516580e61de63bc88870ec5458e29484c2a2c3014c8afc0910ede22243b280729027204c1cc515d865e00fc1fb834322b71fd440b5159807e455e048915587ee1f6e3bb87e7103d0ad618a82b48d531a4c35447938fb6224c3c9814a91b7455446d476790f61d9a356c6930d59455646b821511b9454e444885aa1ab1a4c86a5151854243528a7c0e302010abe123810b055d453612382aea297022c044914984e609bc0c94891912622428a3c47502f2045a3fac8890fe945163ff8858a28721741a25141a18a1db289dc32f007e44ec047513f8822112289ec32f012244ee1a191398eee1f9c3fe5137900621ec3be51359076221c40a47cd91021f32899c8930fb544c609f8ee6a25f022c17790fea25b1fac191512b9dfa36ec09b8ee6a25319f42fe86fe92cf07845f0471192ce1c42867c20d12ef09ac86787b0912b05ec13588950f31259e4b38976a24f05247965123862e448a12cc24504b1449634a86bb0e3121b60bc8ee08f6b21b43da51238116093c36382bc92ef25dc39b89ba90ff220443f4267849a099a4b3c72b0e5a259a890c6bb0e01220e3da886d1105447e09b8ee490fb1f2c43e511d83661dbc44487a0a237195c37f47ef9dca04fc794475f8ebe1fba88cc22d1e113e767ce8e37026e3f6a88bc53f0af9214e436885290df1a4c33d829f0d4d1d863b0886f0c851f2e44787ca851f1b1c38e425b851e0914103820321a2096a3e8c7610fa209aa88acf170a2e3c52889c1451dc144463f48322a21f44346da813b1b81443609f81371e0542de12790b6a217093c34a86c70cc5243648681dd03b62512486c91d03be2432130c24d04c109961268264a16f1b1c85b510983ba0832426c84d11261ec2883c22d0b9e17c2882c6bb0e35440e0e981fea20310442174707890204b2381c7070c8e1c0a87fc24f0d820aea87ec69901ce104422350fb849e0ad287bc67f0e0942ce181832b865609ac86787e894531a4c87b4a278d2e07f42a385a48b0f191c32c842c8b0316043248586820f108c73040ff820e09cc07f48578d0615f23adc75b10ad276687790f110bb21743fbc87b0fed26ce3fa8889104525c602590b28f8b090413587c5112b22043ea436b86720daa388c9d913661cbc4b84433944e09fc38f442b8856192c21943118d1a0c443888241112a1f1e43687c6944f1a5422386590e3128965138a251452113c51650f985421ab287bc2a10d55289e5108a2708a2288a510c45508b6288287ac6770d4943ce44387b8a1e30cbc2ab803b06891d6604887710eb21fdc1a250ef8aae17ba876c77321d721a441a50e9865e157c1a250e7865e157c0208344a1cb00e410380748f7f1d6c3df50e38bae0eda870c041065e0d140f290df8ff61eb642187aca1bb1bdc33147bb91121eea86dc0a12187430c3dd50d9890e0eda85fc03d217e024286bc05900e9435633a86a8a1a7223c43847ff910e1ffa3d4c7a911121d92868c26b0f92433e44987d0a19b1ee4443876ca19701740504aa98b1a2aa285cc3190d7642e2864c76d218f221c3bc50c5910e1e22861c8890ef5430643088430ee942fe0f190bd8ee21eae43d87aaa17715642f750b98d2a13a43a1871ca16f0c5c15e42b9862e1b1c15c50b587e202aa859c3c306a542c6146824503c20b5412b50af81ce111a591c68f0d222c8a560c30106062b02856c53b0b21) (ReplayFast.packedGroup 6 0x27a864c05d07b605ac09b809f2192023a964c5cd0bdd4b1e2eb90d981164362962c31510d14b0e10390d6a56303e491250ad807e155c156d2b1011d0aae1f490ac83db0aac15681eca5830f2495fc04901314af62eb921aa57719ec94d52b9878215bc90e52b388724aca580c58d16014ade1ef817901454ad629784c2a5670f642c6835aa56344e41a252af8ede0242956c5db0bb2198a955c225247d4aa621c835ca47f174c0e7923ea54f46c440950dd878a0edc26185db21b94a968fe86630bb60eda951c5d30fa94a862a58344a53f0cdc1e083b6a52f0f0494b528987be4a2294ec1d50b2e152294dc29f0d514a6601681eea52f15e481d5295853e098a949d19323ea462290fc037040e49a490f9188a5230f042b48575069247f426285fb076d4a3e2448662a51b47d404851f3a3fa47cc331528ba3ea464a944c179013d224e3ba876d0f7e431c449528787820dd42bc921ca50b1dec3b78092a50743cc940c76d012949fe026857906ad49f618b86c70e4149ee29f85a4a4f30f8411d91bca4ef104422352758c62160a939c78d073149c63439166a4df11bc08d526d88d61282929c46b24a549ae8d8808ea4d3156c1a2484183ba0d12402c4df10822012933c7ff0ec5499620a80d6a4c71c4c277526182ce1fcc92fd0c7013d49763c6877f013d496e36785f2a4b3073c10d52578b320d9a92ac5590b6d494e27e84a0a1b30fb486c52518d0615fa927c05f0065493606b8032a49743f41b45249a43e0d12923c7630ffe0d72922c7c11025490e09f80928b2b07542ca524190ca213a91fc23b043548f601f923b88460d0a91cc46f023148de2cf8548a46b0e5c25152338ada15ec331522fa18a11bc9178116a4634314237811b245f00443c3522d8b1a0d7a915c35f2453183c913c86b100d48960298072a44700dc0475211807e0d0a8eec43911394746029809ea37f0fa41b445958ace16542a451bd80a602828ddc3eb00ca02aa8dcc0912343000405051758d8e0c5c15b514782f2451c8b9c009013d42b62cc836a94430194407489d80ba0d7244dc0530eda431c05048938142002c10d488f877e4872446c037242122261f691ba910f14448e84881879e482243dc3cf07f121e619791dc8eb30cbc3ac471787da1c5a43bc68f22e521d6343842e88671a54219487388c22882438c68f2159164e34785928b231a3c2c84343865e0d0a1a3c32f068d0d061978340868b0cbc1a2443f8d2210fa351c68b0d451c3e346870e8e1b1a34386435b86620d6a1afc33106bd095e122825686bb0cc41ae4869849e46e2423d1bf079e46f2407c3e922e91fc61f691a08f6f1fc43db479d8fe21e723f3c881101d1e1644087848ebb1f9c3ae47c18fce1f023d7c7e70f5d1e463f387908f071f9c3c147d591121f5200ac8890029202e423880a8f2b211c3ca4865911e21c2068c88f01a1212e447888c9087223c42547c391261f0a3cbc8930f2d20ee421889c8fcb210c3f240df90d2037a416c8691135209e43488268eaf21ec3ab482590f62092401c87b10051e1e44387868ea7221c3a9482b910e2192414c8871075190e43c8642902321dc321480f90e6190a406c8750c8511e64158478901720b423c47d7905211e21ccc80f07311f5640683988fa720441cc478790160e62135c7d704d51e163ea826a8eab1f4c13540df8f0e037a068c78501a100563aa80148ebb1d7400a47578eae00523a9c7530029432e1ed90caa43b011c1a951518d2645428b6c08722d945a620c9168a20b1a5488244f7866e13da383c08b0e0d43e634990f8a1eb1a4c87a412f811604ba095c08b025504c604581308267022c099436f86720dba1b3c33906cd42d604490b48157022405547198d2a1c6215ec24f05790aee12782ba8e431a54390471b8d2a1c6a096c08b0259106e19d841a8133021c04c46ab8d261aaa353c6930d4d1a9634986a486a30cdc1a8471f8d2a1c7a06bc25301ad098e12682628b531a5c2d445a38d2e168a858c6732161169634b85a48b4f1a5c2d3436d86720db21b4c33906d1152619e8548869f0cdc1a74357866e0d5a1aac33706a90d4e19b835283af09440eb50af8d3242ba222c6990889113634c844c888f1a64223444b8d32112a8c5c3372439195632a918a96471a2c5914971866e25c2910c41d097d21064348840a43f1fd43b2521d809a0efc213857b06ad486e1f483b6a3fb11fc8fe521987360e9c25f486b908621aa90bc5650ae2198a90ac3bf066e0e2c1a952138e1618420c2c3ef08f614a40c24759807e08cc2af8758a4234624039920f852e433a2dac58d0b6948361f6847b0a5213c2426c84d0419482e42e85eea40f00fc9035209806e481a3b5c7e70ed5481e04787778eee1f9c40f83f8a40b19f438052038dbe128a900c0592311434e07c8515037107d602c91ec83db09ac32190d30fa500760fa801d03d947fe0c48288a3fb11f433151fb807e1d628dfd1bf07ae0f648424837906e17ca8fcc7bf0f1d1f6613587f10fb11e9629c84f48f1722243c547698ed21e928fbc33707720d428fac7650edf22243b751f386760eda81dc337009a0d4a819d0330dae40ea15cc24f057147c64b489790e5625ca41ac83510d21fe2410c6df0be11ee641087b8a3df1dbc444876523db03e403951a987220e3c36f91a8a3d7)) (q (ReplayFast.packedGroup 6 0x502e1ea916580a64594050540982b61bd42605407902a0fe2a02c55f0ab2384a8a3d0c5218e0f7c8a354038f1a206aa00c55706894ffe029805d19bd0ab601f82aca7fb01749dc53fb8b3e0dba9fcc68704c937ee6fd855f1c8d4fde1ea80a2a7eb14149f9c3d107f94fc61ea83f8a62f456c1fc4a63a2b60d02528ca4d14a20b34531513d8cd24c5a590c03f22792c7e0298074963b019c1b54b1b80a64ee2512c3ad076609ec035917c90e728944398b1b08ae114c58f4b1b963a1174590487388be21cc22c8b1aa7df17341e98786a4bf014c92f876ca7db205c9b653eb82ce10d427153e9a6e60fea9f3c16709e14f9609f846f022d43b687684a0a7c711bc25153e1902e4f729efc46b07a21f52263c05d06bd1306260839f098d4f7628883f6a7a31dbc86393d1011d4f6e01f9394a2f745ec04a53d9829e1c1a41ac343106a12829ebc03727ab014c8de809f231201cc18780db03ee22329e9c7750f0202449e8c001013d4f3e2e7821ea79b01641ae53cb8a22108c1fb93c9a2b60d0a9e3c03f011d4f160f581ef0b8621ba9e1c487025d1afe35e86bf076d4f062d6887085570dec02f82aaa77f0cdc1df83b6a77b00f42ac934ca3f70cbc8fd47438d761d0c37f46b78d6e4532336c66d093a1b8a386c6b10e194eee7f48fed0dae3f6a193c729060e0c9a589c6170e3d2c3e30c871a961b0ee490e4a8985e6459a543cb0d15122a1c2d68a84961b2c3c2d985b116192c3e58985af161d4ee61ea83f926ea02829dbc6bb0e3946d623591b4a66f05e423a9337013d4b9e3b8876f0fee43a49738344a76b11ec1f683b6a42b013490a53b3807a08cc04853b18002023a9d7c3d307f14eb602c93aba74e48b22dbc5b727531d6c40353a7a6b221ea9d2c14526ae4db29d1c51707e94e8636784bca2d70ea48b584ef06321c6a0e8c1d103f6086a973c0590eca2004039807506be0a5c97347b38f6a1f3a2b0c20d0f661582421c14f090212fa3d9c8430f653a6674c8d0ea73f149c9314e999d320e129bed37507ed3a661c5937d1d323c9479383cf0096066c9cf939100723ca4787851926da03e42b9801d03de207c1ab80990d0e00b43d38587026a058c21682630366104c1378167056e04ca9cfc3cf0096147c1fb80af0132205472c8153218e47440b58ee4a73b147c9c591eca7374e5c9ccc7db26d94df6793937d1d314e5e01b9395828a023a9c9c76703e94df6792937d27230f3c9c7c51f271b07d49c5d36707ed4d8e24081309d334d8c74c526387da498a9c4d25f0ec54c6e3dd876f0b9e08b43ea809108d2001498d8130821f1eec3b785cf045a1f540498091021e001410f4e999d32343a9c1c7570ee13a66792838b1e4e3a649c15309a4a611ac98453878cba17829c2c04d0ae60d5a9c1d37d1e4e36e477d85ab016e21ec02c88150ffe0d7c3478be51cb2016440b881510321dbc86387ff0ece02448de809f06ba089411b823901ba22329bdc76f26f6205c1fb53818bb61764213937f884a198a9bdc0590eda1dc43ff876726f54df601b8db8a6f701cc22b835ca6f314640b5937787aa4dc41fb53758f06207a9b9c78710294dc640a90c723a11ebe11387aea6df05ac04f536d8a320fda3d7c5cf0ab217bc0f187af10c54dae40a83f4a6d300e4961887b26cf1dac40f50878a32421a9b2c0d10ea94d169a2835ea6c7030477d5361844a3c3a9afc207044a42fa9aec6f109794d6e2bc801ca42b15e490a4e9987aa3a620f1c1cf03c54d664018818a6af1f6c0475355a39a12929a9c3ef09e14d462f7885b10f54d3e01b934d8bde4304048534b806e4d2643d93478fb602427dbc46f0fa93a661e78fb7016e3a629a2c5af21ad150e19c85430a7e00cc1b6836b07ce45a29a1c52709854d061f390fca63f0ce498f47b980821ee4874533f87ce0daa99ed0c710654cee2438196a67300ec91d53378f06204a99ac3450ff61ff43d6876b03c6002c03a5333801247b2998d27302354cbe1c58970a65b10e426f50dfa1be078a995c3090f894a8e1ec92a2a6531214241930c868f01042af8346a64f173c3c3483380ba0f6c04f41fd83fa20bc41990c50fee045c0018342a64b1e0c96551db81f2476a991c5cf0fa94ae61c092b8a643137c21a8368a63f0fa48e1531d8b9e086a98dc2a5043d4b1609892c502594c6636b851b09494c5e14886a2a62b08ec8655313898612fc33f86bd0cc54c4636383170e354c3e11d90db247d12262458489261b15a42ba8662a61710d438984f8a61343ac1cc5307a4da4b2c3c18838a60b48fc86190caa5af05ac8e851db80a64b5a2a3c57303e107f621191da83af07f42a381d6a60703b422549b3868626cc231530187ba1e1a97fc18f03220a2297ec419089149b6281926ca5f707b410f52f9a5ea07d2923c1f500b20f5c21c9246a5ef11ec25e52f58eca1dbc91152f382ce02aa978c44108354bbe0b78475022d4bb62e9821aa5d701840318288a45b0f6491651ff831647fa974d2ad076d4b9e0fc884d10ed1e26237816b022e1e240d952e580a647ba92ec46f02d6497408b52e3a3824362970c5bb0c394b7e2e7822d043e433404952dd89f213c496dc7130a714b668fa81f4a57b0ce495e52d782ea142496592d583664b4e8d7877ea5a31d8c86392caa59f011404252cd80d20a22965c3df02ea) (q (ReplayFast.packedGroup 6 0x1d9c508837103ea3d3a508cf0b00da4b347ad80ff01f228542908a10a15b3c2c9668f5b01620eec09a813702863bd4798848109861b3c37e8f75045a46421bbcf0b259a3d6c05883bb1e820ddc7a783d71eda11ec29290ad1b9200fc8e28d1f00b247b43b2876f0fea023c1a191e7826a48828e2c3771e9e0f6c73492cd016a3d6a856d2cd1eb60ddc7a783db23cd0dde1bb88279b924b340628f5a877b1ff43b5807886ef3c2c1de8d1f1e8203fc1bb46398a4a3db41ef80bb1cd10dde07c92cd1eb602c41dd839106ee3dc431f86371ef23dd4290869f215a43c42ab8135026e1fec3fc8ef510c2209c24085ed08ce1b3c8e2437786ee18e47bc80bf881202e62908a1481634b347ad8f65017e3d3c1ed8e69016a02c405c8d1f1b923c2ca21c037028a4be2508c63f1ef10d1e0768446817f02fc7b683df1cd24b3405d8f5a81870ee41b88350817f3d94a218f75289a0d1c05f8dc901860ef696680c91eb5030e9668f5b01860ef48fb8f40877b030c211945081874b347ad83711e82108ca2940bf868e3dd49668f5b017e347c061837706e23dc47a090f108461fe4413944681874b347ad83bd06a23d040618423142149ae251926b10710d1e01a8f75068e108c7a0804b009a3724a258f1e868f3dd49668f5b289e010c0258049068e0ddc0618a10868f3dd478f8f41068e1fe441392cd1eb63dc4a23c0c3288d513e6e4944f1e3e01347a09453845a2c82a28d2cd1eb6032c508544f9b9200d4a25c233259a3d6c1c8944aa89b510c7ba8f65259a3d6c1e6839108560ee41b8944d06d21104216868306a625c401a804d1b923c7c119944ba3221b5c9de944aa89b4b347ad842b06e20ee41e6801700d20d4c341842d0cba11041b385bb0b49512e7b886391ef1512696680cb1eb5511e68f8f0b01fe145407c8a2308ce14ac34f8f7894233c2c68f80ff01f22842a22c0d50835510e96686371eb5510633f842ca59b0f5473492cd287f02bc6e452d3a282023a966c3d51cd20fcc05980b725a63c2c01b83cf1e9e0f54734806507e60f4496683cd0a3e0ffc40b876f011e04dc77a943d831a02aa9aec47b0a4e4d72a1dc0b31a3d43b68768092a6574cac10f541d86e640ea9c5c4e714294b4e68a83d31a3d4b367aa83d31ed9495e01b9438a437019c9664ad987860d4256ac18d02652956385860c87fb14741fe42e188f60f9c277407f8dda1a0437b867f0cfa1bec03f82e115aa00fc79780cb1eb2147490d8a5495ab3cfc1df8a4106ae00d456a80cb0a3a3d6256acf2f1e3a08bc52a8aaf81963d6252ac0910ede205c1fb83d5140302dc733452d80960d5a170c6f715aa01fe37b86ed05c201fa25dc0570fa10b862908f0880ff1bdc37d8f2f0cea1bec33e867f0dee1a04376807f05c212ec52a852d14023c245578ad9243708bc00e8f1c95b304d46e38153015e1f8c0628ef31cce3d641ea816b23a24b4c0da4aaf9562117c5574a019402283c16a89f294ab04d40788f2f14aa054c7848dc7063e06e43d0876f278e3cfc52083571e3a00d4a0e4a5594aa057c04b94351e7d29560788f2f026a14b478481b90f421e8c8d7876f0ece206c9e383ff1eb2031406480bb19d236b44efc03b25611f8e05e8d1c8a5b0c7c78442e18df619fc37b86ed00fe0b82259c81b07ed0b8625982e1097d12ce7848f2f063e11ec2408f6b1de6143c09c8a5485c33c24797831f07760f1c7ac8dc70a46050c52a407f8dee19fc33e86fb09f612cc03f942505c23c247978f3f017a03240598dc71eb2399c0a187e285c3031c03fc67f0d0201fc27d86ed0dee19f437d867513be14b42948f2f1a3a3d647b583d105c22b560608dc693fb0ce490d42e1806e0fdc40b876f011e024417082db15aa2b6422f89fc93bf12dc259925706ae012c7848f2f1a3a371c18f814313bd495e92b8f091e5e347418f89df81f2277a92bc4fb1e7e3c247978d1d0286371c07c80c5015e3d64733805307aa4e2ca074e9f826e4f1a704c06507d60da252bc3e924ad01fe37d867d0dee1a0437684b709661b3c03f81c901fd100e073844885d70da420183e70a6d01fe0e48f090106487403f80f109f6295c70482eb08123c9a704cf2f0286371c05f8f5894af295c7978143017a371a52bc083243a01fc07884fb05d640dc05e80b31c123a7c3f1d3c707aa4552175c31f03721e843b787e3146e295c1758099003a37f49e3900485d707740ef82eaa873014c1ea9437a71601ca8afc053006e457aa1ac3bf06ad50ce1af935907f150c60b390b4a85f0f3ca16c51f07ed50ae01681f0a85314341fb5427877e50960238356a8470f6c44e542187aa0fdaa0fc17923a150761178094a8370efc1a746ed8dee1bb47bb54198dfa1bec2be5417895e19fc37f541589d23b5618c871e9d1f3b547438e8f0aae3a4276ad4150ab6157c76a54159d561564754443389ca1d1c219862d0a6d504e1e3815d01314cfe224933f088d0a6e345829b01b61e12924c44710e5290e9198a41809a0d5a167c2db05c20b3c5674a3f94822a4c51f82c114852a4e52082c505962a4a54cc053271201d2548c50507ed29065208a9105ae2a6254dc15b05f52a5e9248aa3152e0b0454d5249a4922a641668a92a4930b1c16c8a9081cb00ec924940e81c303940708032a823456c1fb540f807601caa06c3d50141) (ReplayFast.packedGroup 6 0x121c0a6812ca99f125c3c354c985421aa2a63d36d0fb6523aa62c81729870f549ee54c187a650b2a40c3e306d1514e1f383b6a7db0f549f65429878a12fa9b8c3d128514d7e21a8464a663014c96552d180a247b2954c1452391222e0e7855b26bd1b8e3b0888b0dc549fe1db91b7867646da91dd4810ee1470e02992d123d9450e01d93caa25f0e3c1fb47af80721eba896c6790d49437e19b8425094e470a817c37d0ae640ea816c33108d60f5c3c347af840e1eba4e5c76710324f724e3c05911d512ce25083d121d612ca4e1d2230ede4f824dfc3c124fd26ae023837506a1268e103803928c1265e1ea937126d9260e86f834492d71fd491d484582ea0f7c281846b108925561ea936c928b1044222493588d64c0248ec32f228521f6a63887d227924361e4809891ff0aa42e9933091d70f5c95448cf8b060f042bf48b381ce0402448c28f05f5096633982588e1b199c2d982990d4510ce3ba80908537433498e426191fe10cc48688cf13560a6c4a289c30532247413083b5074610244b589350606530419287ed0fd221fc44894cf12aa448c89789cb138e180c332870d0d4618142d5864088670a6c00c802b03de2474130808913063a54311902f047624d214dc019005607bc4a289c305321a2c48e8261076a0e8c21986230c0618dc4b589350e6e1cb418181f71356272c85c9123224a4414475895509ca09bc12382c313460a6c06e85390eaa1bf43e594c3299110ce4a289c305322474130896b126a1ccc39b872d060607dc4e389ab139642e489186bb11d62554a0b82470586265c14d843308a2268a14dc9451386066c0e4832311660a6c3f64983810e40b41168e00928b098495d8945123a021c04488ff12d624d4149890d05aa0c0c0fb8983138e19bc12b87cf0f961ed43f5820d04160c8c19285ab00da066ca62862d0199260e13086750d4a171c4c148cf84c24aec4e1845508c2260c4d188b301ce020ca2946ab8f9644b2130d4cf12aa1aac4b5891d011643fc4e382dd29a2533c4aa808b0d560aec32390fb04de00ac00c81ef04c11aaea6994cf12aa0bb446782bf0e46448c4e5912f138e1ac44b5830711fe0a4c19287eb109619b44cb86870fd22244a5884c90e1a24d4304863b0c7e26fc35589c30ea21994371848f130614cc0e080c711d60e2c26e83631345534ea678955057e53464b5912313960c1c3918945051a0c943f687cd11fe2434a648257138619bc3a489c6a99f247410a8934a99b07dc10654cb8cde0962a64c299128a2434a63c66904ad531639487331396270c35286ad0c8e09bc38d54c38d020982082d14b01c60412a60c2dd0586271c89789549cdb39dc1548e6ca97f089c6f454bd8112399aa5dc02b003207baa5cc6750d4952de3e68258a96b393c1138e00a9671ad48a654b18e521c3e358870ea95f00ac00c94ada57607c292fc3d524be488aa38c3e128e152ae435881d07f542f604890bd03c952a61fd8817102a1dbc86391b8a94f1bd426154a5806e014c97a8074a9471a1c88054a18fb6024aa4fc67b0d570a7c355549d853e19ec130549b844a455aa4cc85b0be1525e00680a0a92b08b404a48e789a21354473549386720cec2014845908a137aa48c89d10294cb6235932ca91f0514049548d808a09740f5548b82ba4afaa44c153013105c60b884628b3b167488154878df6198a25dc055097552168639406a83f0f7ca0f5483a6ce0ffaa40c76723b1517e02c945f10f54bce032881d25e621ac1cb860ca8e351c4050547f80ba48b2a3ec2a90ba648c2a3dd1cd094551e61d7803282e3209440c405b80b605c404f5389a71201caa3bc053006e0fe440b881510321dbc86387672446027c039813528eb059c07881caa06f38541149036a8e71cbc57951e3802e478aa38c78110d61842a37c025144e0daa961c039258551b61ec80b4a4530f6491480b4a8d71c2c593546980ba48b4404878307c20282a33c3e306f2519602f836aa8c714fc2d14845908a1e0c04f4077a4ce01daa30c3d500a60fe4a2fd36700e951761fc93672311480643d93672401435e237816b02311e3e18187c4872b016486b9267245900461c98011072a5164154878f28b71efc10f54598552050408d417d81a605f40964a558ba62952979c3eb102a20a497984e0a7e713fc9f954578476502aa2ac04706a9514e14e81028b2714ec2c953458076205c40a88190fea1ffc3b39345068951461e983fa913b0f6c44e544f8a3e03e4a1c503b877240eaa00d317280151360f7801d03aa097c33147d38b9e08ac15483990fa61e343df811b2897003c9e750e9808243a43fd87bf10c2157c0e782270b9e43849e785f304aa0a9436782fca64b477402e93251011201602c8439100a0d72a24c46f0276045aa23c1470a0611ac901532182860252966c3fb243f216c2f751c580760d0a8c8c381243942b61dc8371069d28462358829218e140c965817500a24c8244ec7ff218e017444e809f086a4f9a413c05327ae07748c441d183a221c231cc053243d0dde1e283b10bf2131205ac05906bd02c6a2492cd1eb602c41dd83cd06ee18e468f804706fe0d4c05a88271e9d02d69668f5b0c72347c1ed80b51cd1209e02f836b0a7e16ec2d2828304e204043774639a59a3d6c0588639104e0ddc78592cd1eb600dc856808f0ee2)))) (q (q (ReplayFast.packedGroup 6 0x18d400e886f007e2cdc0558c73078a180c1d885d9182610cc1e98a3504e2098c3438377097a04d427d8a45a2aa023a51ac33f0b4a21a4445c38d06d521a619f8c75070e2a1a305c869056e2cdc36480ab0c060f1463945ff807e3134445822908660f3604882f187a61dda0f2c01f006207aa094c6350c6e188c318947d007e0cbc05b8bd905e2152c2fb85fd0bfe07942b58c1303fe31ac09482fb026a05549c18bd3146a01441f780aa825300fc2a581ff18d60ac409441ff865e545c09b8b4a8253152c6098089007e0cfc09491bb070e168c0ff9517015631ac1e683a5074e0fbc159950f2a022c3c64f8cb1193616343858b1483ff090c00b802500c2018c0f5825d165904a62a58089007e02a4053951718d60624090812904ba079c1db8b2b03fe0ce4a3141e597b202244458b35148a0ce41f591bb2a2e0edc0f2812916610bc65ec860b05e2304c5aa91e32a2e02ac5e98191062a28d437e82fa8c17182c1788a4d84ba0072178c88b148a545c1788b5e948b092c124803f065e008c02880a70eae4e0c3b88819026a04dc0a28091184a1c1c1128c5c8c170224123803f065e29345978c1316aa2d5c03181d32a2e02ac0f78bd3003e0bec30085f90dfa44141db8bff14a611a40478a450c16181c9534b5784862d5a5e9c03f026a023c3b78817184a06340aa8a34965f222c59780632a2e2d7e59880ab16ab0fbc59b86fd14692cc644581e516be063417d81551855293660d80632a2e0bc400e82ef05da304c59b80ab17a606340948b31146b00fc5ff808f0ede205c5aa8bf685e3545c122888b03ca30cc64c80ab07de2cdc37e82f10a6a2ffc5268a4b034e28d264cc88b03ca2d7c0904c3385de0bb459b80ab031a04a46158b31878a2cc260dc243165e00741778b3716af2d44596cb2d05112d460309517015606245e94b3787360ea43014b2f848600fc4458b2f05122cdc09a808f0eea1efca8d8b56966f0184a8b81e50312034c05583a70259079661981e518352cd65a8888a96670ab40a18c7729d63c9a598c53709852cae121927b18ae0a241b78b2b166a2cdc59993ad166131aea788c3698af1a64076828896a353846358b51193e081c62b4c6b807e53845a88c9f072a3222615c03f1856023c3ba876f0f7e205c5aa8b5696bf222c01f86fd0de630ac04787750ede1efc40b93af16ad048617b812105fd222e5af8ccb111631aa5a5c05127050ba61238245007e42f4a8a808f0eea1efc3f28b4b05d231da626c247049200fc63b8c4d0ba608948664c7382ce092c123803f217a545404787750eda1dbc3df90c5102e045464c8b4b87a62d2c9cd94fb18e52d2ea7d8b4a992f325c02c8b5e993332a465f8c37031a4fcc6634c2b826a30ac0a2818d197e326462e8cc1196e224429a82250a461c2c55a4b5798ae0894a844b5587a62d541fb939b0a4633025aacb5727e62d52a8dc3d3240d2ffe0a28bfeaa33156ca7555178496091c01f8137011e1db43b790c5102e0454977816701560fbc66393af193554560a1814518e530ae0a28137185507961248245007e08942ad81e52a11544e1e286fd02b6458a941c82b1029484e1ee9212a17b00fc7938ca91932310c11494fb028a4a0a597cb2f217a2cd20f2c7bd0f56079263acc75188e54460a19206886700fc2198f26aa1f00fca80803f29de21ea816d02d10292f965f28baca9c300fca7542e984520ba2219d4fb045210ca612d3af184951f65f280b317594cde1c894e0930701044c14651828251f22a1c6510a854c961ef9336a4bb04ec92e478982761e22448d125112146e61ea91b8900b0f5c4024a9387b64c9252ac3dd14a90b3e1678a92aa1b0f3c9b653bd84664ef29d1c3d3274552be01d91ec90fb0a4443e545988de516286bc13b21ad004e87a94ae8023004c00851dd87b64772990c0372641289613c8a24a4d3010493454b1807249a2068c24b01a1502618394b0898f0f6c26353fb87d24fea35bc52f28110c3618686b690ef16bc43b520ba4160d12a45c3c7291545463a5915095b3012c56c452d878614b29fcc29d27f12a263408a88aa17039c89f45958bba16528b4c69922d142f62ad90bcaa13091c12495078ba6087aa82c4fb098542f601f8249048a089485e550387aa53faa80cc8929ff53bc1fc54fd84c60072a7dc5d329cd53e624089fca19b0244866821ea9e353ac61254efa2b60d12a2dc7750ba6516aa73c247049208a410f54e58902053c2614be5a9ce2cfc5f280c917ed2f96a788bd929ca2ffca778be529ef205ca7ac51f28412f961e2803f0ede1fd49e38343028604dc20e8be517a653ce37e94d2a9e3539c0638b3ea9df302c116803f048e0924048877529db1efc9e754eb868a53a68ad93aea9cf0cbc01f824b0492014c3a9876d23261d5c3be94e7045a302aa73d2790c46304aa72c03f065e092c124923d0fe61d4c0298b3f239205140638bd88927124c2f654e388d6137aa70c46b09fe181c9f99135a26a1382a6fc6850af949be125824724dd4e0e1258249007e4e0c9e354dd808a07baa6dc47b0a5212fa908c3d5279513de2b984f6a3cf48448f393c68ebb0f54197824b0492014c01d83f90eba207a8b6c04b22d953661ba921c88671efc2194b0d86fe2c32a6bc47f2619503e02c940ea9ab0f3c05a54d38902055426254d18306) (ReplayFast.packedGroup 6 0x31c065803f2b1200fc048877510d647ec3ac85ab1a2a189c35b8f5b0bca0f84abe8bf7111935ee2118d4e9aa711ec44e4c9f8f76086a35bd1930eea21848834495818e18ec24a86b7193e032c01f9019068a1fec430862b24c235dc6a68d531af5498601f83450ffa46c43fd88610fe60cbc02991930eb20ab411a901b24c217341f090150f0e125c2f64c9f8d6e125431d862b0c7e00fc64f85570b9e08b49054ca3845a464a64fc1d9007e327c6bb8ca321165654446c3e100a61db43b890c70ece027c050888d00e54f560658f569aa708cc2e690ee8d6f08b443c86b6999f17344ec46b78c76399224ac63b007e564c1ea9401092a1adc1198d530c56333a35bd58b2b251256ac9863b03b218ac9ea8235007e0f54a00832f199e363c6af85cd27e2205c3b787f50faa023c1a18495083a1adc6bf4ccf807e0f54a0093f10eba205c40e881510321fd443590c70ece0d149eb85e72afa333a9eac63b2b2618ac0ec803f07aa500404887710ece1db486383d5079a304c6c78ccf27a956662cf8662ab2f205c9f855938c7618ac1169592ab2b08b4048559390f200fc1e68ed6a47b1444a08923cab230f84ac7c23b1127224c048558d910e04ca9e4d3c907f1562e01f958987aa30ba930c52f1e4e406c0ad86f50d6e0bfc1f0841d27f20d0c93081caab0f059c0e5488d81b60c3c11e888ca5cf00fc97355858ede1fd48f3558380ca0da28f5c6d723d5317601f84bd0986107409a8c5cab03108c781557f88122852abec68d0d1e1832abdc48102aa130a97bc3bb0a4a4bdaabcc137036555de1e88f6aaaeb0f442829158aae71bd429b55718f6a0832599cf5516663baaab7c14f220955b63ac8f14a5df47fc8dd52d3826e4b4c977556b867a075401950198abe155c80c5569826e3d540c68eeaaacf097414445d18ba211cc3c35565890204ca977c13725dd13362e680910eea1db43b7886b27de205c30684cd07f5558e33e858485470974151555587a65552ab0c3d318654b9e1e792e6aabf043c40b555d87a24282aadc1371e115566005931c96670f7459955578a5211ec38b55558b9a183aaa9c3d32795554621a816729c54dae288952107a64daaaa7d35911d5553642d83f4aa970f4c6c45549a646205aaa3c81927e917d642d85f4a96f11bc3e947dda96e1f72aa2c34510ba17caaa1c1f51e8920462e683d90fa9202e405881090ef00eca00484d90ee07e407b884caa83173c11592a4aa7f1b2415d553d82de11d4270538d8a3e00ec1e7938caa7716841b7553982720aa45965537884614444345535902e1fd48e288190ece20543ff83cf279a114ca075533807654c61e793ca88171f642058642aa5f07542a449b381f226caa18c051286149062069240aa5b14441ff552b89fe34f29a1c47b26850b9e15282e6aa5317342f855278e2a1b32a92c7f523891ee63dc9488aa471c2430e552188de4fbaa8fc55f13053eb62af85571f5926ce21189b290fb0b6443e547d8abe51f2a8ec7bb2639220e44186a2aa2f000ca24551580824f2aa87c5d30c1d540643d915b24d153ee14194f984e20402a78c27d0329538687383cf262d52262e7822724b151f62e6920aa8b7205c3fa9383a1ce36da0fec42308de04ec0fe534788de05043e9530182ce46ea976c02d03d54a9e0c891ba992f0fac64b52a58db217c294cd16900651286237813b0941029e0118153014e1c1a947c3c7291149b60c890b4a3e711bc9b691b5a7de205289cd36d245e20522cdc59b2205447e0b7847509bd444e09c87d2a21b054c882c481025d433698983b6a17b487c9b85097878e53e27f3c51b036b0c7c0da4f7b82863c02665d10d22263bb2663c01b25313306126825103e532de5758cb7026132fe0a1911e996f03549564cb1828605247e74c9b88de04fc2514c998452358264bc6970d3201941b74377878a0ddc3014c7782863ca263acf0302923bea639c13d1a1131ae1e983fc98bb025489c8342989b00fc09e82a928b60252625c22504523ff2621c46f08d634aa61dc3d307a2425261bc3d3079e35ca619c03f185f4d1c1fc4c2b9fe6142c7f24c2589fe145c7f34c1f8d2e0dba60dc1cf25d92ffe1e292a497cb05149364bd387b24f325afc3cf16af01649a24b55a9de4dc25a8c2251f592d2e1129018966b0f44599c4750f0d2cc623585d326012cbe02c922c965b11d40b78118965744bc2514b0f849a093c17e4aeb84a6093c0984a9d87a602c2540cfa9027e3dea529c50d0a46425a51ac4231641221e245928e90d30d0c305d15b07fd17fe1e893ca8b4f0e7c1d8860288674f6c0a2876f102e221c9b642e9902e4fca142d0eb236907fe34f8466815302a45f241298d02098a054d47d0c62188c31b81290bfe18d412380b7050a07fc174854b003a02a4437827d0c1610cc1e985a723760c540c583190322307c61d8c2f04521c2c54e45a78b4e21a2305c32f18ee30dc0a1818b270646ec64b42e9807e2cca142cc3d1896310ca7d8243a75e1f0440f40a98c6218d4a3e86230c6e04a42ff801d10de478c05b8247067e182c52986cf0c0217e417486e7182610cc1e980a9237631d41c3950f15d616cc54040a987a60074340886f23c6022412180a9161e28d414291f2961f022419e83b7090211ec5a8819494a751f43118637025202dc31885ff23c6)) (q (ReplayFast.packedGroup 6 0x399c68e86391e391ade0b59173289102a6413948101522c842118f6081535824a409605104e02a22f2c0c91a3502a67b080a925523c1a054d3d51ec21f6c78380a9018e3d843ed8f07180e0f5401f8d1b0d6e17941fb8135093257eaa40c8272c0a582401f86371eae56249f888170ede023c09a95dd04523cb235bcd1b180e1ada1bcc05f06f25202b04c8271cc9581e1a2834306ef152c20e8376ac0b209c43c8f6eac070f3c1fb5601801223aaaffc1451e514d861149360abfb484468b45e5807e1792afdd58706851ade01f86b7102d57e61148d0e904f18c441355f584523962957c2251cad209e41380c9104e57ccafc8879007e3c247ac83d50fb63d8ca7a8817255e21e401f8817102a1dbc3fa90c7011e0d140a181370a963cbc77982252bea3c747ba87c30556059c4198f4cabeb089411d8f1d2bea028aafcc0c7104f209c31e8c60a3cf03e478443bb890247b41dd87650ec61dbc3fa90c723ce4b2c2928f6a904f032c41395f32b6721e47ac88792b663472413c8272be557de43c82291e5d561e02987f30ffa1fdc863876b1032561a413c8791eb221e401f83d527e2205c40a88190fea431c3b38827068957d60b387c2904f34746058c0f104d57ce43c8e669aa70f942928d52abe30e3c1c895ef8236003c10f55ed87a656c2a83c2a52a0d4dee1e7937aabd70ec426255e987a63b42ac8c5d32b2156ce590803f22c20f54ad955e7902e50b2af2c3df24c13e7e09b8f9e9ff708947fd55e3844a31a2af0cfdd027e3dfaaefc16b2891577601f95050a96540aaedc225203d57661bd8368a023089480854a5844a3eba305c60b06891796156808f294a1dbc0ee85e4abaf1ff4aeac76b23d906ae0d081ab24c1574e2488786ab0f48941ea9421013e03c427d9586aa0b1bf41e295d12b9e0ec420e950510d1574637e83c50c05573e37e8376ab9b050c79855cb886e202aae3c1751065571695d86a90cee07c210ed0c30439113e2279422a29f050c72c4f7b9ef63c9a43cc759016621e2599c2a1229d21e611687591666571406488791ead571611695c52b922ccc11688791cc92cce3ac822d2b8a571c06495cb0b9e564459955cb845a572601f809129ef1dbca7b55c78eb20324ae2822d007e02443b788171cbe467c31d8e6aab8b571424a8759019208b401f95891e01571624a8e54ab2300fcac855c3857a0bdaadec24d04a207aaadcc167106556be258842aa3f71fdc40c94f48fb725543ed93da8d43190c35087d88eb31d648fd556d8286343aab0c41d25ed47ee8fd831b1a35550e0a28d16a5f7050c0a28d5c86371d6418d4f87840e078a4efd0d50d5219e4262431b863602ec8fd822d1f0e00fc04887710ece277c73252e7828a3c5a8fdc63d0635408e8f7808ea01f03e4930431b86361d66116887886371d6418d8f568eb30c6c3ac822d10f2346a3acc31b045a56bc811803f01221dbc40b900f26e21d643b690c50eea1efcab0887925ce47ec2a591e3216a059c97d8f2d1ed256ec0c68ef0a5f729346028c091e963da463292fea047558443c8f70a01f21e47c3c4951e0d319603285a12205318604680cc96571b7c5954759807e02443b788172ac221e497391fb0aa215743ac84950bc60cfc7d68c6518c2403c9b890230b9e542474791bb02ce063497d8f86aa1302443b788170eda431c1ea916123a2539e0d29420993b00fca274c2787aa500218dd5b9063634523e1c155198e1c1a18dd5af2b7a08b4ab695b9063646ec01f80910ee21d9caa1431b807e02448fd854b0b560c6c3e18f2702ce00fc0488773235e1dc43b387750f7e173ca7387592b863274ae247c38eea21ac3b6832f149a18ec8f1801d049a3d743e18b338c4e3d6a3e1cbfd1eaa173c59991ff14aa1624881431b807e47ec2a580910ee21d9c0c68167013616acae38f27028600fc0488773235e1dc43b387750f7e1d6407c94af23b257240d8800b00ae0a4c18d820d0f621f0c1209509189a309cae255c7ab8e478c2ce9542ab9300fc04887710ece1dd43df9559295d571e526801d049a2ff497f556dab7255b297dc137007e02443b991af0ee21d9c3ba87bf164203e4a5791d9084206c4005805500ae0a4c97d55c5828603e4a5791d90362015402b82930636433aae1c14323a957062a58a4cab7f1ffc3b655bdab721254780459b80c6166aaddc13d2b6d56e611695b90c4e147c54e9158ab7308b4313803f079a125478555b785524f3c0078114a36b43148da80aaab6b54d443d55b388ba4562ad8c51f22b156be0468495019956b63b79198892b02dc24a52819662052494055ab8d9e0bda5afcb5f10f556a636c9528ab4f5554435881d275d217642e9592ab4b157caa255a38a160fd28b7d1930b9a45ba142d19302920a143b955a187be1e1aacfc6d72a5156760b393c2a2df157c8b7559b8d0a459a6bbc05f06d92d6e2a58cc6892b08b443c80cb16b608b424a803f018e566cac48d76ab37464c3b7881727e23d5a5adc4951cc92d665ad8b590511564e2e685eca24f449c7b053898abe4e22ac5c6d70bd94e262ab8f1aa4c3014c9c44c9b8a2e326a8dac167022940668da93ae911b431c3b393d6892b08b424a46b78fea205440c8345218e1d9c41345e58eca1dec9eb4495807e179435b849501221dbc40b91951cd51ade0658e5e8bcb) (q (ReplayFast.packedGroup 6 0x15cc8f7431b81660c6c2e84477902e0fe218dcce10b26338423b83d3016600ec18d94011b8911de05984770ba33444059887919a511de670807708ee164e6dd84d7806e58c223bc3d30b9a02cc01d831b29d20fe440b87f5068a15742a88db716ce00ec1e983f9102e1fd41a2854b103a21acabe91c5103e1e9c40c88250ece205419785ab0a3e03e4a57842100f2015c02a878708d2358c09a84d71b86164c6d9810d08ee06dc40682932ae1164e0c68cc70259135e3c3957d0ba2203442987b50b260834306829909ae11926b1c1b903660a4c18290ce877b0ef48784ce1816656fc67088791ac556fe0598dbf06363cdaab6c861103a4f72a82c03d274949cea318a2703dd0f3611983cc905b0e9c262473d8e7a20b440d4b2d88ea49cc59653a18a964cba9a9d3df05d11d6668682272bf5158e9c68f3e80ef02bc2b18dbf0ac602cc68a87590ac602cc03b831b1eae3d6459788010ede4d4c9e383770dfa3dea9a9cf0122e64f1a03bc03700b21d642b1807701664d4c9d08f57165e575440453a186b23eec7e98b2f1002454c90a8fd50b9a4e3c2a5822d0bdd4e3e1c591eea6a71d642b18f011eae3d4c59795bf272d1d662b180b30eb234528f7c04d077e0d4a3acc759006e01642b186311eb208b48f780908eb33c042b1c7590ac602cc9a9956d19ad4d4e2b1938d0eb236d25a1c487031a4d4a3acc56307b202cc01f875916864e3cb2193a11a36584ca7592072bf2152c09a9504a7430f64aa19206a71f58ec5a1c03f07b24e3c5a14bd38dfa0dda5a1d3ad1e0d1d662b180b30eb22d0c3188d1c968700fc1ec938f01661d6459fc6311e11158e0598b3f0ac6334c9d68dc48ac72cfcb1c8b3f00ee36ec31885ab03b20cc4026857319822db46e38b6716d6173443d9547102e20544088dc322a61ffc1f794d517a616242c784370ac608ac8f18db92206293497f80aa90930accac64761877e462c02694350a9615b42f691fd2741158e96485f10d6619ac3b088490ac52cfe03b80b32c5a590459f8d111686590e68d8d1d045a584a5a1c3592b3d2cfe1ec833101662d0c59f86311a3a08b49cc848f275e0f3440b88150002454c951810f0ffe0d7c1ae9107259223ac2c784370d66202e335880aa733550c68b9399012559061ec963f806e4e3ab16d63b2c5a00dc7849631845a0f32b16d3ad00ee0d6405986311f82567e1c59296aadb4e3466953a3878a55b203bc0771e2a02cc6868db707b200dc9c78ef880ef58b4b18807690b74e8c42d959ea9af11f4a6b5631ac6258fc1128db4ac7f58fc6da5547aa8e271ab1fc03926f60242b18c0392c6101de03b8f0096971b3ca694077ac5a00e407c80772c7e36fc07c80b301fe0d64318838b169627c2b1fcdbf2c423d62b1ec6350a7158b6b1696398166334ab16d6392c5958ee0598d0aac730f64b1bc03d044a30bab1ac233185d58ce2b7834eac630f649c7562f890e0634096562d816634521cac039072958ae237813b23d50e561038394ac4300e4b1056298dae564aa36c00f044116de2c682070ab216dca36407780b2081c03b922cac4f48b48a2d1450bdd589636f84a4ac4721e477e562183ea08cc946561f8f76001498e561da55a5742ae0d5c11f694b3611385cf0ab24b32b0dc337008e45f2b0cc137011e1dbc40b9370a49b1694513865d249951ae34f946aac2f205c9d75615aa8e4acaaf3d5e70121551e4019546ac270f4c617800127555846113822d1be1583e48781df123d583632c8700ac0308a41128ff4abcf1dbcaf3511f90b64b2241fc43902de447c23a8139107a20fc3c588032c02045ab05c22b2b6d47e68fc8114ac131c2c6e5560598223034144551980825462a74d4e921cd57ee020947cabef0114ade55f38a460fd2aeec22316fd572628c84ff1bc956ce1a18ab98846370255bc3d307a2390a53dcab714f616c455c4f9f828a3e7a540c1451501048617f812102c11fbe3f7813d02923bb2ac3c1371de5319e1128c6686ef00fc3b787f5011e0d141a1813506ed31de0a28c76aaf70894631556d8dfa55eaa43c4e7088d52063759486a02308b48084a538a32294a9eaceff026e3ba28b9c1451ea52abe1168aae8bf717ec25e4ffbaada342a64ec2291a6918e66398d0e87770eec06486388233045408c800f072e087a31cc6392be60eec43c80c71e1257247ac4c61828a3d8a1ddd5f31ff631841f988791a3a0eec64e4c6198c23fee31c95f3019656ca557c2291ff518e631c95f3155e45cc01f808f0ede205c43c93f127a945ce43c917328933c240a18f2ea2e721e4aad81351e123bcc0a28f63044a3c748b993d581923d628b9c879181a30441ea8045090200fca7a851f102e45743fa841d068a152c3e194dd149a331c0e9813105660c54a268c5708352abe0638638904f089478e463990f218e4af98827155e347464ec03f011e1dc43b3887900a6301e8f68f08955f18e4af9882710f2347455783bb80a6556c01f8f591e123bcc0a283bb1ec52abe43c86392be6209c68e8c9d1e11209e413803f011e1dbc40b93f1155d209e43c8d1d2bee209c557c879155d2c861f09260904f04d443c803f104e48447b14827807e561c1a2854b07aa014c43c93f1102a20648638767013e48940b380f10f86072c779852902f23daa0c0c181056255ba31cc0a910f2) (ReplayFast.packedGroup 6 0x30024f6c037289d259e07e8bdb017a27b45a08c0312ce3004538d30117a9259e6018b0f04ee09ec0848193180600ec128824f049a2ebc60083d502d64b5c940877b17ce1fd415481eb068a29b44b38a70961f09dc13d824f00922ebc6008be125022f9c111930103262f540b58b0e9807300c5ea9379175d300e1278253175e265c0b38175179f04cc2438c02961f0aa453649ed93da2fb250bc24f04a6059c0b581751842020463f49ed93da0f541e98623179d27b605e8b41175e09e413d80bd0096021c19b917d00d601448b683c913da474496b92cb0142059c50b8767103225545158153186211ec11d92bd187128ae1278253185a020465c4a178096021c19b917d00a209348f6803926b62f824f6c77f218e46bc40a8955180204d40a980f917aa147c0b581b293cf431c402c81527b9151e01d9210869b0944126854681fb2f6c0598805015e2c3c5a083370112094412992d300ca00cc0268be1069a1464059827b04da0cdc044825104a64b4c032803301fa198407c89e706e63824515844693cf279c60249e987820dccb19434d816609ec13683370112094412992d300ca00cc07e804d07d6093460180f913d22f844f3834d180a0dcc50b89ff03be27aa1a6c3c1066e0944129803304f215bc1a68cbb06d611ec95e927a93cf093410389e7069a27aa4f4c3370112094412992d300ca00cc07c80b304f609b407e804d0cbe1934126935f0afe4e645f089e7840e27a44f681e113cd4e66602935f980602cc13d826d25a603f41b9851f01f228aa969cbf328b22da45c3c3cf2c7d2c3e057880501662c3c5f68bf3271a2ce443c92d316b92c3e5878b6917da02cc43c8c0d168230049cd862315392c3e6018bed161e303443c8b68961f11ec04480b3170e2da460a8a9d2bda147c114935f17ce04d458752d387e6188c9f74b87878a4af25a7c2a917cd20169cc80af04ee09ec2648195016602241f9825104a62f544028b39169e4fbca83833900ca00d40194b4f8a1a0f4405991bb169e0cc431183fb2abe2d72402c47502de143481191bb100a2e1a811c03725a604dc0049022aa0f586459c53ef81662d8403b8b4ea73302cc9cc8c0127e6205c3b793ef015e2da2a2cc0b316814fbe9cb8b40a73302cc94c813502a614341e8935f96822da48aad1552445493e12882530672493a980c15325310206243813280fb01f4040917ca5331204575528182ba2c3e37e8b0ea4b700fc1148095189a1db400790c528b1493611492809f2304dc7c8522184664ecc86092c89ac701941f583390112358a89cc0f9221f081c03c4d63ab0651bc94c4ce1827644e24fac00727dd133600693ee8977152c92d84bc8637051cb1241b180ee02cc18d8d13063606c403b84d71b790e4e1c58350863706c418d80b309760e4c66983d3016613341169398899b325c0598b410a3e514440b876f2766343426681351ff604dc684818d27861c1c15987c301aa48ca49ac3730b250e4e25d81b1063602cc1c98cd289bf33849df43938b9a02cca608817102a1dbc68c83931a2e550c49a8007011d0e4e05994c1102e1dbc28f8d190f76178c1c984cd026a3fec26f86f5045a565417d80052a0d137e3028640899b08b4049439380ca0fac1e983730b260dac26f8d0d0b120e4c01e82330999137e1f59583086a0f4c40a88292602137a25dc06507d606c41e9831b0b9a178c30280b313ea03fcab4851f01f20fdc40e881910d61d9c412807914560dcc6e28d63097618343849221221e46ec0c68db2a44304d4515837307d60efc23d91bb244213bc293864094574d7c8dd49f5836201941f583d30636173405980ff0a3e514440b881d102a206443588290ece2094ab48dc301f201e4aea8dc5040e36dc6b1860d09761c2c09a91bb1b9627d42998dc1115e4f7a4fac3d3009a02cc07f806507d60cdc2f1860501120efc4fa8a2b06de289c01980e92bf2065413e924cabf30efc19b8481277e15142f086bf098a0d246634a2b82ce10d41b180ed09be28ac93b84690e9a1312aeac3732b7f285431d8536aad3147ca2888170ede328a9c5c817270f1dbcaca482b9056035a910c47b086a139c9108462a6bf0fac9c595829ac716242d8935f06dd33862238659270d27d603283eb066e178c30280892b0651bc8b48033009a33842e8c347237512eea28881f0f4e358a0d8c0770ba23d146df89f5016634547ab80f9099200dc5fb8bfb2376059cab4818d011e3bac3ba876d0ee21dcc3df90c50ece46bc8ec91ed036606c410480090a42045418084bb0fd20c9411a95b693eb3d547ab85cd0166345401b85e30c0a03fc07c8509045a56544f987750c821d3c43089f513ce16cc2f75571a4ee13128e2c5450b493386325865d082215fca0d45d18166345418d80771e8a36fc01b85d101f233848b98f53011e1454867c773235e358a670c373099233842c98f15046602443b991af2376059cab481b299c3148486745d180ee3d1403283eb06e60dac2c48f5519c245cc7a985d1219f18ec7ae4ce180ee3d1403283eb06e60dac2cb9583066e178c3028089077e433c09a81371dd612049df85e10d7e1b242628ce10261433e03b8f451eaa142401b808f0ee646bc07c8d63a60206ca670c0d324ed20ae32c85e0901b1a1433145d188d60f742e6870b23d61834415882e8b27))))) (q (q (q (ReplayFast.packedGroup 6 0x368a6fdcdfb0aae156c6fe52bd97ca0514983883900024ad68d89394a53353641ba805f0a86319a940d54f07ed49960a9804b0131477628283f726b2477292fc6f1256949462a5852ca46b00eca2752298a8215fa602c5db0752017c4d58c0508220da28e3c0b700ed46f60b293c2a373121c045833928a546b686182208d6f1e2c86386b6a1af4e049df4ccd802e01a493d8352997b060c9ec4cbb831a13d264dd339190b00ec02995d698f3471c5f94c6da3be14b2633d4d924a226aa631c0f901fe2852629c13f244530e61e993dc986b00dc04a4c2d82a24afa611c3c526b930860b58832983b024c3ba877310c243ac2f9d2350be5293e05980a890fb1ccc43e420f84ae1ecc1074a4b8b7e1a943568649149309c42d24a3f827a394a167ca3f059e293c52482c31495293e16a82c9149d03a6074811f24c9306ea8e877a980b4c34a6c4c018dae46025f9c337077e4ed25edd37507fd2f567838f61028a37125e8c579009a07ba5e7c13f011d2f361e7939a8833106407580d697931e443e095ee978b00f4ac44bbfa74e53525d7c9110bc601f432d864d049e09344f6815b0dfe0bda50bca17175d2ed642c800521e64f3a5c8c3d5021e1dec2e7822d2b2a024c0028001000e027c085810d248a4f3a1a6c04d0699285e1ea891127e2205c40a8b91021e01f450b8bd49723454c3b7891104a62e445da8bbb8ede0f5411695950126001c09a931a976b0f544888c2d045a173caca80930be2001ca674b9187aa2444087c76f2b2a001c0874b61807a08cc9de8391185d2d3e03283eb06d52ba657482152451259e8618c1a9223259c4888bec94db0f548de4967981a259c5f38c0d14da08a4536803f01221dbc40b93af0c4630524b3ca6d007e01f44f68135011e1dbc40b877321d64fc405b8966968f02dc0544b41818201f259ed375262929ce63192ab1999285e0a792988baf175c1e293b493db093c12682f492233034318807d13da244453780c11682308401c81d907aa285c5cc957b185d285e4f6891114de30840ec8b4100a643943b38819275e285a536ca6d00f929c601b958894df031c03e4a2b878228aa488c8e1122129b60608b68922327b45e6891118062eea488c07d01822d8c19b825104a600f411280910ee21dcc3b7876721d6205c4b38bbf122200cc536805f10f62f12488c225049e022c5da82a9122129b659e83c104f209ec028806b21ca2f2c515c56f06e60d4a4b3c07d049e09344b382f705ea2f2436786f3029a2f4464d8bb4942f188c5b08c6d134633324f6c04b16d201345f088e1175e00d411280910ee21d9c4f68053142e43946024a1793da00d411280910eea1efc00b92ab182a203c9bd8bf293db011c5a04967849e093437e815b05f9238605b807c906b205c40a876f218e46e23d4c38f26d9078e1c7883481fb01d43d481e2813b012c601407d81fa2f6c03e809c91bf021c19b804b22f9027604e8bae8f1b0124ade4399806e30ba04ec3d5073202740b5813729ea04ae40b93d1102902761cc809d00ba1e340958a1711c22d1a095c78d073253dc46f8093026a04aa470c3d5025604d4049876d0ede431c40b809f2596059c4b3936d14551e361cc878d045a2d74afb8c668f1b02341f9806d019902761cc809d0f1a27b45a3478d813a0e64095813511c21db4863878d045a2d0450bc0372a111e365ae805324be4b2c0b3878c91c304d49118b40813b0e6404e876d11be022c0958135011e00d401e924f2bee314a46fcc35276657dc60e409d813a237c1cc88e117aa259e12782532ac9238602f827704f6064c045961b07762fb246fc09d218e0e641ea824f04a6308c04584810266059c04f80512c360eec63c409da18e0f5404e809f2596059c3c68a2b07320f5446dc22d298d1e361278253186a0204662409d80a2000404e8cbd186a022cb0d921119090276028800b21e60e6413b827b049e1e34b0d808b032608b498e809d11b51e361cc887917d90e665b480bd0f1a0f541cc88df00a62d0246fd0c7049e094c04f92cb02ce2f3a1ccc39917a91e363c6881512aa30023c6cb6914e20e661ea83990f1a2e4446ccc3911af20544aa478d817a30049bc8b40894720549b6439984ee09ec084819304f209b45b4960507320574a45916d17da43a45f04399969e05ac1278be7045629b203ecbdb01fa09dc13d824f049a259c50b8109032623845b1816b18fe0e6403e86fd05ed01f65bf82a900f90e66afb8b7902d60f545c885190732235c46c439988de05ac12795dd0946435c46f878d0efe0e6410b80a2894711bc09d816b049e093410c922f105e56ac25148e187e629bc06681372bee2eec01e808f11bb1dbc8d6407d849e237453988e100f929be13b827b0212064c5378c7e997353dc0494a6fabee05ac1ea8137049e32e43b690c7218a028c04f800911b6045410a88d991b201f45374cb9811e00f45f04c7f87e6033261cd0c7218a1ada50bc96717b603f450b412b84ee09ec127825302564cec5754c318452564250bca17078a093c1298b69175e2f541ea808b2532120409a815502662f9c0b3822901261db4863883301462fcc11d92bd18292c3e99e876c942f2c3c5d78b6918020f544aa8145102e20543b790c7011e000401a803d013e285c610cbe118070944126857903e52c3e5d78b690fb6) (ReplayFast.packedGroup 6 0x333c353965103b249d4a3e863714f63282a3ec26d2ca2193466786a701fa195460a947d14f7156c53d547d808251f46645651999e03f4b2886370f1a31625aecb530c6e2d72b28c0c50c81333e60a863f0c6a2d4c6508ccf194d2d0603e80c114de2d0460a891100fa594424a8b3916c646660298cc184764ee25a0cb41182a244403e8a171982152c88f4cc1818233045bc4b41942e2d0460a8a6f16722d8c4d18b990c762ea48cc87bb247d594e8a992c8aca3285c5c14c1581fa3052281c50329c5040e0818872ac9f16bc58f48e18b1a261a07ec62301fa18b465340fdac9e2384313862d2ca201f45a98ca10b9e276463e804b2b7a237c0288ca118b200e4103855901f9594606088e0ac9f02f4470564b821e11da952d0c328192386b25862d0c46329c47086270c564a94653964f142e21e463e564f994e285c6508b530b9e593c8c9564b8c5a188c470862b2c96329c952cb8d16c60f54952564b8c5a329c2e786270c5a329c4708a1719424ef4afb8c589983013466048e18c5a02cc4708623194e189cb258ca1171a21e401b85cf18fa0244b27d3bd0eea3164430804d0bde152c660564d8bc624445fc52a58b9e2ea428e83f5102e2ebc8a992a516fd28b650d84051459592e3168b52abc313b418c80ed0e3a1964226432b8076014c1ea83f92772299ca30881503ee0a5c863832b013e1ec4aadc30f01b61f42974c57525d13eee28b851b1f7548a62fb9228a23344641168f62a233051488c54bf845a3dfa540ca81147a04ec6e682271ba949d693a85849eff556cac38f7e9f97101429b4a81844a2a027c8cfcb1f223872a52cf9d1b7551e66658f9f1b815166329842ca2e73bf409d8ee69f3f36d409d8db29f3b3ce40a28efc9efb3e7caf04a69845a5292533c3d528b129761da9478947b52fc6ed48c59f3a23146e981451ef923164628f9c947745cc78048c5827604fc6f3470f873a0ebc30144d587820d5a157c30b055d0c4e26a83130e1d230e46188c5006528e651c8a3d14d128e652e8a390b5a28ea52ec5b10b66299a51bca3714b9592624084bc905b0e6c41651798a0a45e2b23c39b073e13d2b22cf331e56142c793553b80d20fa4a9d56439d5e02a46d85641816636ac5278ea883a7074c0f74d3980ee34e29e8c3e10b9a4f42af5c3a12bd540ce6bb836907d2289a52dca5b20663cba52dc6db0db2413a51bca370b62296ab1fc22b1c0529ae43c8f2e947b29ac2d78a3c8937127424d8994ac7708d436f8c1ca6b321ec9ac9422942300dc50856338bbe0eda95ad2b5107158b601e915682e3108c0b893dca23f447c9d75625831a46ea4c1c55b040e260a2fdc3c7270217ec296537782f24dda422c3df10894f9e8638787013e11a49f355e582ea57924ddc05d137648b2b0dcd530ec558661ea816b11af027c86388d6ac270f543f987f7218e1ffc40c88332846134c1fb56059e4621e46dc55fb8d861c620f1c42303c64f2aaabc3c508f61bc461184c3083a555aafcd2331486198c34381f2a1c702241f890e2a6ab14649aa936cabdf157c2ac904cab6f1e2c3dd95b6907f0f5c41f52278476489aaf6cff505523e021b2c3651f81577657082c115f1575e2739302891b197432b848c8be720c48a985f29f0f00e47c355ab9e5e0aa47bf4fad867e3eb41b28fe8ab4b0104ad2516981c6112e274819486cb0d947d7855b1f850d962ab85591f4903be8b4803306ca03bc225532983be3c6a974c33726524ba23c4cbc910711da63c4816b000606cc3b492b091b30f5446c444fa2761dbc22795aaabab20cc9ba9602ab57205cb01527f8dce17e437b927eaaaf04d489d54b1807a08cc8ab42e98ede0ba2a26c13b23ad50161e089aaa6ef14149bb524780025002884c03f2c312b3e01b924693774d649f849a9a23e51424cfc059280923c68e08bf291d3089c91f444f889e1db243ecb1f0eca1fd4a58432d8b66077c43e432b83ee4422194c68f052607e41954269865a09a419448e785c60b4456744dd91ce26ec4cf84dd11d1239e47389a909a623c2569c2c305ba0b545694aaf9e5e2abc1138deea76301749655299808e4a62965d2cb26ea4dc29afc04706ea017c04253018e5a4c02932c3c924c9497e1e2925e9807013460152fd833601da84bc08b212d309628c8c24a5470cc495149ed82ae27b20c3c1872aad437e076935e81d703ac97e4c4580fa3112653c911194d12b625690de83db091c0f65291866e4a42979c3dd25e54c4e660944ca5cb0ec498950ed8a2a43b2508d2e5272d211650888450eda4ec2ac1d11d244555ee341842caad345d4279444f8ffe113a8eec3d523b94a062829280aacb0f7c8638787001a4b2aa62c76f2989557e1fd841d239d553e01f9348aa3b0dd402f85730dde492ea6c94550736492aa84c38123351ade40b86b71029541e2ad860aa9cf012c51554cf806e4deaa2cc3f926ce4892420c03b0ece1fdc4208b1ea8a700e4a27543780a6027ca739224a80b0f3ca1b46498cba192421653ef8c6e0eea8b0c037045a45829e8c22d2b1d019e03380d306d203b438353a786ce4e6658e9276912b0c3c44a535f89ce49da9aec3d5280200049dc533da26e508a913d47f244e16342e683d90c1d4ceea028df0a26344c479c530781660eea88dc67d22361612980c7250e562be2969ce0d00ba)) (q (ReplayFast.packedGroup 6 0x1fa6442875f162e199c39b82950b7a2b2a333c2d705b2297c58c845b15fa115425c867f0ccd1e5e2308a1e8ccf10b42088b028b7b0c0c19244d395ea2b7c0ef8b170b66199c14c84d304ae1f3c3da94cd1595134e16a8aac865319fc52f84fb033629d40e5830519562c0c26980dd08aa2c5c4f68a290e4609a43f687e90f9a1e5c0bd810b15da0bbc5568adf048a42c458885bd15160ca458a4cab8cfe542c87e841107ce46942164ca788f6130a3bbc77701251e4e3c994b299434bac055420f8ce6077c1074c93880a322e2e283829903051c6dc4c7da09e57bc8014c5f8b9e4ef2552c04723ed2a865508aa498b311fc35f84c4988b0f548ab4c158b9e4602606c3170579150e29794a687670efc4d58425084e536402f8375008e0e9c1d9847f178e493c2a18662980743d4896943497f31dbc40b93f497cf169c2614be1884a2f2e8fe90cc978f1a6434b83669787535c2d34b29892a3cba012c3bf08fa11fc90b834f084e0e9c1d891fd0b2e1524012836a964f51d404f4abf964e2ca43998afa957b167ca974abba3fa10948e093be95470d248804aa195762a8c3928aa095771cb43948aba954b2afc552873315792ebe119803d01221dc43b38559040e42fc00591889753173c11385ee974b00eca7f4b9fa58a43fa387c70f0dd31ba437c91b697330e5c2f64b8d80764cd25c1c15122d91e6e1e38098868f13ac1a3430b861645340bd879b0fc1235e1ea88d696ff1fe43fb90eb103244bc24f4b7989fe11ac9f44b6980724e425b1c487025912ce27f846b09652d7611d82272609224e2e683d5045a08ec449800500024a9498e4b598b9a4ef244dd2790f0221ac2e9823b07c2226c307496780be0dec042484184765034420896696a720cc9ba887a947b29a451e4b4d8b0e14b25a0c7f30fee227440c84fb2c052ce6220836e95d30ddc40b4ad58a4e555a420c05310821df4a064ac980d216841b54ac387e212aa070c0e102012aa61c085929043173c1158820895712c425584b900f521f6103887c951f4ecc9eb4a87807a4a349614a7f8b9a589a53ec233232512b621384ac94f70ee4586853f18cd29de36f926a94e70f4478245b980f211642dc4a6f848a0c148688a258cde0b6412b49ed8cf253224ecc4b10a6919ee33d9294853f19ec14f82648247104499f40d7882a048c06b485da5820f1c2bc89bf270212e4301478d883a4942330c01b0259197e1ea83d31b5d10a625884288cb712bc21446558456073c2af85cf21ce569487087fb059a53b21a6c2252b2109de11d803d044a224a130c5ab0151094e0648a6f17f1094686392d68207093c129848715a903f6112928b21c901ae07e8637181a040c035822d16d1040e06280fdac9a03f40358ca704c209440818ca684c303f4653806b04c208b45bc426180d6089c6534251844e3162081c10304622f82081c07d13da2f9a07ec06b04a2093407e86270c7618c43c6834d194e07ac00e80350a96196c5d78103174a2e0c5d48b7f068a1b6442e410390f209da07ec1030c46195407e410380d6329c130810300fa56f401a8049009a02dc13b8a17184e2d8a130cca704c2197c3268251049a15f464081f310f201245cc4277845a2e0a081c2770205196e1168b8c84ef329c32f864d04a2093419f88790afa2e3402481f281fb01acafb865b0c9a09dc136824f0bc6188c31a8c0312222d7438d86a7196632ac65080fd19160e34330489b807649e43bd877d0fea1d9cb2783448cc332ac5a78bc704762b2c564872d158503f62e983590b1a0e1c574406b81fa305403580b3113624443308ca70c6219546508a25180629cc1c38aa913b129ce44d8661194e01ac0598a25180603f43188655111701941f5888a944b198444d8911194e18d431882770cb603f438d8ca10caa01ac0598b5d182a31641038a7d14fe182453b49d99136244464586371925237e1f580651c1217041b7489b8cc201ac60a80af016e06c46224661817601aa26ec5af265109e61dd8f3e80d709e4064806a84f301ac5a08279017a2e3213ccb41178e01ac60a95f718b24aac3df877504f24ecc6534279968230545e3823b0c9a09b4318863519421a9c659869f151d01ae5a08c1511be01ac5e38b53171a09e462c8401a556430c93c427b9136464a13ccc15168201ac5e388df171a5644081c26118f901ae035810304c30134ade41038c6e237c0818f3f07762e7a081c63d11be040c64088791731040e46f8c150b9a040c4ec8b831786464c3b68199a18e49e2081c63711be2d341dd8b3880d718f413680fd0caa193431f86a70c6e197c2bf8c1511be01ac0818407150d040e13c827704da09ec6648c8116b22e648b78f1a80d709e431e826d0c6e193432f857f0c7e1a9c13b865b01fa1c6c32a88df04f601ac0818a8717962d645cc91930eea1efc539410384da198413d840506e20d2c224810280d70ee419b864d0cbe15fc13c827704f60d4c1ab840508020dc489f806b144a13bc8be808b04c2066426e8cc3198a156462f48df8cbe193413c827b14f6012c46f806b2b7a4c3c31e837112e218dc2bf530f94f6012cade8b4118b22d045e38a7b182a0f8446f8051261d29ee5a08c1514f618c431e878d178e31f46538c590b9a157c667c5ef10b243cc91f4a7b94f6031463e4a7b81fa195432f864d04da) (q (ReplayFast.packedGroup 6 0x18c419e86230b462f122c1c33d066e00c400f93c50cee160a353c3390c620cf431185a319021a9c58a8637178b0cdc19c8383130d1a9e19b8031003e0ce481a905520860c0435381ef1216088c78d4b158c622f1431b862319022c540188cbb803e07ba5e2c637066e0ce405e8387130a16bc47d4b15866e2f1448f9601162a380a5e2c337067216bc5e280b31975321e018801f10de07aa353d05504763aa2326c26d0c9a1a9a640c631034a0cdc6408c831c0e188c6434e07866e0ce463d86950d261a5c2c689cf13a61cb44b74c818c6232047034bc5866e0ce475d8fbb0b1a3ffc8208bc51d453eee19b904b1d5a2f148034d6d9ada274275dc3370672383470b8ebb1b453d461128c449c0f0ebc1ce806b0dd2180c19b833d0b0619dc34283390c46168c31b83831c0d3b0649289210b6223d275dd2d30ba608ec2c683d89ca30cdc8238f1b1c2659045e2c2251789381e48d88fb131625044c385b103b63c6a640c63100d61ba431b8031003e4f146404ddd91f21ccc4824d6d939e1ccc4b74c8186720cdc64083831319320619c833719020e0c4c54c81834a0cdc19c8733070625825a0c96113161ccc4c64b15844637c2581cfbb208a148c7de48e192861cbc4a741a5960635b47bb86311ada2d040d28337067223847278e4b0c6e0e1c70348e191c237746b68b151902381c85380a90c4601dc8544e0786722d046b68b15067a381c31185a3130e16348488b5f1b2d381e8478b5f1b2923866ee83391ada2c5419e862d0c6e168c85588e1214d377619b83391682101c1c34d6d9bba2c545a08c81066e381c7e38d6d006e08b496c80909c0f21e46eec1a5066e00c400f8e191bba152c2af81ef1c01377619b81a51c322d04676803b068a1ff43b58337034a386458a8b4119da00ec64081f51bd92d0619c8b411ea1362e3c587bb2c1533261548118968303247ae8b03190203245a08337067202cc05483bb0b560e0c664898b1b16395402e93ab0c463fca6c5c3cf007e50bc28f8817102a45743fa87ff08a20d142d6835a9aeb11544be4d45915211844c54cc9803e009c87c8084998b1dbc9f64cb3806e459260cc1430eed2e7e34081f09683372c0d2c1a5018a3d7218ec3ad005e23041728b9f12e9069619b8f43015e39ac65980bd015e331419c83d5034a35d401d831d0fe61ff43fb90c70ed62064a1b41a5996602f40578cc5034a0c7401d8d20834b017496583ad074a1fcc3fe87f71682431c3b588191b1620ccb0181a5281d0c7665980bd015e331419c83f30bc60cf419b8345068619c431186311832168c1c38f331236258447d8987063a07740fc853b0b5e1582662c33919023f346a28e5500a6188c7f9863127563fb2659c3371e8602f465983391ea24e3469042d185a20b0c163892685a3245c16889749983330448b82c9127d330616182c1121d32ce6408ff1196602bc7424cb399020cdc7e383391f9a0f3c659823b1fe60fe440b87f50c4e3fb487880bd1a8932ce640833927fa3f32655c45912c93066640807d003e0ce4a09890d02a23064387854b1ea20f3c1fc94ff00763d9c6908ef7015a1adc7354c819902032c19c80c1016e38cc7138db100ba33040608c811606032c71983391c4e031c67680b71b6200ec65583451966392c3138e509987556c3d8820c996701742ab93ab1c9e188c7284c8196060ce4659809b018e0eec64083d5198635d4a4292790c4641d2661cc81018e32cc04d8b0301520eec02e93ab1986188c6cb4cc380ba0f549a2887a99770e1c47d444f889e4f1a659cb03011a032c19b8339018e02dc24a8d071d82590c75d8edd275a188c76f421185320842655c3391c4e0eb41d2961316823912640c0cb1eb931d619c833707052c664be949311512c5619c8f50932717349c4920a915726544cc840386760ce423084551156100c4c94b11866e10aa581c3371e852bf6460895105a625d257ac109054a0ae408a816723452bb61f78089090a58ca56fc3c125d12b2e02f95d8955b2054551d0c7151708ec9fb4a8996ba38ea53ac64b2c19297e3fb88192c05295e01792c4943f111c8dc8448931f2cbc70f475187a2568a182c751060a050c0a38dc0927739745978e68927302a4673488381523aa2409cd990fd3370ca0f8db28f9b1a7c2908b068f670dcc52b4797865e204a1ecc3d924551cfe35d86750e7e1c02336c7250d6219b23a8cc751b69199e1df8425097e106c4d595d68b7b08b47ac44d3845a3f52194c93b0e6624e2182c3052bfe3204703430598ea3772108c88304210c0605d91c684d3121c1f78cba83d31a0c55141e781b60c143e841c38cde076c12b87b3299906f60769486835b2ab40e18b1709a62b7c0de88850ebe2bd45858737052a079c0f487511e6606b452f82ed15da0c0419241e983ce2a2413441e785ba0b6c58c8a8914bd070e8c18b0a837b2c2c3cb8af516161cdc22d8afd0d0e26444c7829d27f249c415f8a8b0e1a2c440f381e908aa038458181bd0386104487e83292c8e458c21644d3962e2c2c269845b15f9134e58b8b0b15ea1cdc3f4845516061a642308a1f0cce104487e950b07ce2a2c58b913d0b5619a412a82951322263c26985b116222c54341853f00d6198c56584850b7a1fb43e6825703b248a446783b68fd32bd43f48b0a84d3297c0d6c1ad04d1) (ReplayFast.packedGroup 6 0x234e4ca89b708be114445894931341229645289bd0e5a26da452c7370e5e276a39fc8fd0e6e24122f3c82f0346095416881a50bce12dc45288d30e7e23f4397890891a71a4c0d1833d0676520413690d4914b179c12a81a3096e0c342a5882f05a2069419b88a52162313a452c6750d260cf419b833b290246dc39f86c111c2077c7fa82c112a61cbc4af45e7861a179c4a6898d120e068c0ef88a50b8e3c6a452c3ad073a16ac89688c70979179e186882f034a1cd445288d30bce250a469c2d1066e3cfc18685eb119b231c48d48a5905e069439a88fd118e23ea186c82f0346095416881a5114a0cf419b84b7061a558c4d7873713890c3619e833b0d260c344d7872f22fa2732452c82f034a22944e487330e6a27144d78985118f0cdc19c85c7117710141c148a5834a0cdc16890a90b0120be16881a5067a0cdc41788a50b0a160433e90a8914b23e44b688a512ea0b4419b8f3f00d620bc0d18255067a0cec45d88c7290242c462848bb84aa068c45289750972258c25b896911760cdc41788a512ea09540d184b712d2233449f81df1fea0b4433a87010d8233044a848cd85a20694340949d0e0225cc35d872b12f122961688337114a3cfa417c031105e32ea463c2f3114a25d245ec031003e07c245dc45b12e520be0d1825505a2069419e8337105e22ec25b867d0e0225a42be86bb12f21cac2e1897291770b440d290a912ea0cdc79f86d9067a40d42be86770d3e25ca417c25505a2069419e8337105e079412f90a90af920be17981e4834709541688031003e068c41789750e060bcc0f5882f12ea0b44381891705e624fc19b911b21fe25b40ab815103c2095a417c2d1034a0cdc41788bb0b0225b48988c7c9177069416883370d9e3cfc45290a912d922962f58916905f06943678031003e20bc45290a903dd22960d282d1066e1b3c79f86d712e61c944bc904d1d7625bc2d88ddc905f1b3c95d8c87034a1a6e018801f215207c20d1c337034a0b4489e81a28cd30cec19c8ea284af0cdc33441a38d360954168870300620bcc15f81a3034a0cdc00f81eb2236095c87f8151105e055c452482f8062007c0f5833711ee24040f0882f2009229619b90b10cd3400c7d28f81017a03140578d4920024de47434257924a243c47a891f052a19a485885b304ae1f3c48587b529991a6e0d1869b04a9226649381a513ae1cb44ee833d0062007c19d81ef03d61a14885895d0e870854353469b834a41d44dc81c7225d19ce19e833703b607744a689c90d0a16122f3c1df066e3c42186c33d066e0c320d1c1a30062007c9e241a385a20cf419b829f03460c3633b85848347068c4e4892704aa0b440d28337129a0b540f09005105e3fd20d1c25505a2069419b8031003e1c0c33a86ff0d820bcc3a1889903e61a6c0d18947123e2c5448041a385e600c400f8675113207cc19b8339061a250c48791511e7e43fc2f388a511ee05440ab90b11f0210247d28fff200640040d183cf19c10c361798031003e19d444c81f3057e0cdc146867321c220bc48988f52162400c12b85cf0f9217c4899885f061a43ac9f1482f866e0ce487f81e102a2055c7ff8f8120063e9423791eb105e02bc8638c211d0d226619e833703ca161234dc67505a21bfc35d82550e060bcc4a7892900621a6c0d28337003e1ce444c8f3f10624f14484961103b605447c093e320051d0e33a82d10dfe00c438186bb034a0cdc00f872f12523cfc9e2961102ae031458142558e86234412a92bb117909563a188d111760b4412a88c711a61c0c33a86ff11931b0417a48c7917622fe16881a5066e44f244fc6d71e711d0e45d88c105a2069439987370e5a234c46688d50e8619fc463845f113e44bc0e488cc917723040d283ad067a0cdc19d8027074a00bc8b788c911a21cdc39688cd11aa12bc34a90b90d7601ac46380ab025a22eca4091b705721a0445f88bd05823e2c74b845f02d6227c0e48fb4919323048b782d1034a0cf419d86931192233439788d522fb01aca40873e919323048b79151113e12bc46383ad073a0cec19c89df04e6112422988c8a2df06941d6839d066e0cec46984c50e6623448b2c679085d45765f69480973f00c400f867d173d44f679c91318dae3cfa897c4090a714406274828ea1ff584479f4ebb867a0ce475d5037a06e08b4b1f50e1866e3cfa868d1311b75433633f842ea187077c78850bf82163e2a858d60f03b607744a350a98b8a170c5a050a7a14e277439789b8a14f1cd439489bca0eb1cd439b89d69f9b3f344eb87371371415622889a08cb719fc32d504b93b61ca44eb5045834a3f343998729282a276a820c1a512ea25cc392873112f250544b4503988a2258a7f9c73112d13f363998735136d3ef645a8733114d3eee22889649d830cdc79e4ebb8c2e168a754c9070e522422751c4e50889381e34a86bb236d32064b985ad12d928961468a24978b101c1c14b1583b63c42495c5b113151a9e194892a85a32c5435385fd067218c419e86230b4632040d283370b0637745e2903505a2381c75189170e66249a751c33d06763aa44ae897505aa1cb44a68ea313b93aa619e833b05c60b74392893f12a225e4751c6852215381e7038924978b3b045e285b11c0d37766ee89069c0f275c16e8972978b0cdc19c90310b1a40e258ac6370672)))) (q (q (ReplayFast.packedGroup 6 0x25d43938968853f082c34981a3026a0eb41ce833d066e007c19d802f0cea0a7c3da91b729021b0409880991e463b9c09e8dba853f068c09a820b0cea0b4437f870304aa2322136c25504da0a7c4ba820b034604d416881a5067a0cdc19d82cb14b60be4885867912c6127479c426d8416068c09a82d1075a0e7433a86bb1c0e1bfc13689de853f082c0d1813505a20eb41ce8337053e27b426282c5034604d4105829f13da0e741d684c5066e266c79c8499137223843e7429f853e068c09a820b059622fa162c2c51e7d0b2e1d6839d066e0cec8b284c4858b069436b83371e710a7e0d1813504aa00bc1ce8337116e25340d482d71e463bf417c828f29a2458c3e74255a576082e0d182d1034a0cdc417829f04aa0b2c186820b13ae3cfc16286730e7e2712162cfcd12b60b140178135075a04c419b833905f21cdc81895d709d2269421c8f2a861b0b2c12a830d0e8609343408e06861b0b2c0d2873304aa20bc19b83391f9a3aec6b6830d0b5a27246498b40861b20bc76042cb84aa00bc0d18135075a0a7c098882f05a2069419e8337067225cc4a8868b048e0b2c4ba8afd1e7e3aec33286d10dae1cc46b6896911de238c82083192bc213a430289650e3a1a9c32381fb0afa25b4640853b10e2410c829884f087a2192165c97304aa1ed470386810639095601781a3026a0eb414f8131066e0c348688255065224fc4b981a512f21c9416589748653069412a830d12e625e4392872b12e90c3644c81a284ab06940d1829f105e0cdc45c82550e5a257c162806b061a0ca434f903486530cf419b833b2902506434b8c83139a16b44e9430d805e068c09a83ad053e04c43e74255834a22e445281a3053e256c162806b061a095419e83370676179a186c3371e450a7e0d182d1034a0cdc485829f11721b04194874312960b5c186869b1e450a7e0d2890b05a20cdc4b989790e4a25d43608329127e0b2c89488bd12da0a7c48b48a5914a47c2485c1a5067a0cec885828f1216243c7e689731fe625d2487c1a3026a0b441d6839d066e007c017867f097e1c0c04c90d129a25292485c1a3026a238485b482f834604d40d2820b105e25cc4ba87250e6225e44b488e1216e068c09a882f034a082c4ba89730e6225a4392897911c20b4419b8f3f0dae1b6447788e30c4e4102477c951026a0eb41ce83370676042c7c58f8d0d0a0be2417c1a3026a0e7400f8099034604d40d2820b1f9a22e447090b7105e082c0d1813505f223ba417c1a3026a06941058fcd1172238441748ef834604d40d2820b1f9a22e447087370c4e505239bc33711de1ccc4ad873711d923be19b895d0e6e23ba470c3ad005e04c4880812c9173412c399872d13b920be09a83ad073a0cdc19d90d10d0b21d4262420b834604d416881a5075a0cdc017820b063a093434083290262381c417872d114a22648688685095e22e422f899c913304d4421c39d003e0262417c1a3026a0e7400f80990e57069412686811c0e25e43958969005e068c09a83ad05a20ca4098833706760ce4868912b0d0a12bc29488a712c611142298964863b1d0c49f82cb066e10ac4b1845f08a2229ca4989648597068c09a83370d363c8c165831d12a11ed619b8bec8e87069419b833b0e5a43343a181a3026a0e7419b801f0f6a0b4419b8f3f0e06068c09a83ad073a007c017813105620264a528dbb29a208b49db89288f9f0cdc09a839d003e1ed604c90d08e87068c09a81a5075a0e7419b84bf0d363c8c18f82d7058a3bf44a7893d0a520a3a39bc2c5217d1a6e19e833706762fc48ae420b83460cf419b833b12e6082c39b894b05ae2fc45f6869a8e6f068c4b982d1067a0cdc19d824d0652256c1628bf10d37520479146858d02093419e83370676459c2f3cbf129010ca634086c105de1c02105c1a5034625cc105830d0d820952186c2d1066e00c400f86ff22521a044e2894b03e6249414fc1e11e21095619b8f39026a0eb4017813112b63b9c8b9810b038223b2105c135075a0e7419b88a5136e1a5435d806b236e19fc25f899909323ce20d1c1a504aa068c417829f061a179c105869b096e229435d869500d62e7c8db420b8bce0c3414f81d9105e0b440d2833d066e1a142be867d1f9a1cdc4a589d720960a345128ebb0f9e35b419487b51bba07ec19b8339299a082c495806d080a0e1a39bc2d1066e06941868685067a15f433e882f053e1ccc44c46858bce22f414f4673867a0cdca6f45e7853e00c400f85e70d0a07ba2f3c2d1034a0c3412a81a3105e179c14f833d06762264399904b124a442c3a1895a861b0a7c1688031003e52b415cc33d066e19dc2e1857c853f0ae414f82b9105e068c12a82d1034a0cdc00f830d0e661cb42f389dd124e43fca09815322ea257448386732bd9179e0d284b705e61cda186c2b9105e068c12a82d1034a179c18684b70e6f1a0489088a48bcf0cdc0ae90ff12490c360d282d1066e3cfc4eb86d91fea089c49242b985a20cdc18685e705723cfc39b89d70e7f17ac49247378bce0c342a582b904aa068c0d2882f1f9a12c4344833d06761ccc396894d13ba442c4ae82c105ee0cdc7fa81df120d0ae60d2882f0bce09540d184b7114a1a5425c830d067a0cec035948111a61cdc4a582b903be1cfa15cc8a5073a0cdc7fa831f05823e944ad88430571) (ReplayFast.packedGroup 6 0x2c620efc33b06721d3c0ef80e3131a454486a88a904e6112414f44318bfa17142be442f849a1a04331441785aa244a094c2750251102619e83370bfa161216bc2d71156524c22d9054880b1a4c34a88a4880719d470343cd866e0cec32d43478cfe381a194cc4b044637fa191c9c50b62270218ec33d066e0ce42e085a30c520e0a18bc337067218bc3198382862724142d6890085af22ac16b845f08ba26da16bc8b105ae22d2181c313062e0c0c4d0846113490c5e45888b508aa22b2189c3ad06760e9419c8445089203b427a430d86760ce4076844c8607116422b89b681b30364071897485f30ec48b542d788b6100a168c15b0a85027604e885c858b017c81942c18166343a15cc2dd11cd0abe3938312852b159c94e42918ae65072031c063220501a6034859c851f0dfc552428d882e0d1a135c3e91591038e36780e284b30e846024255845a56ea122c3a125c909061e79206841f04f492d420b807a0f320d8c19b03610786198881083b70ec465b41c9828e3f9a0e1c229189906fe0418384829736dc084d0b1120223dc0f088f481c703640a5810902960364071414b834a03640df89730e6225a40a58fcb1681052e06c81a512e61cc44b4814b127e0a4412281c312f21394274896511c6076c4a886b5059a07220f3c459114d076e06e80d912e61a2c0d281c312f20cf419d910b2622181430b86a71ada0c3c0fd826b10a64f04228896d0d06258a0e4c0d9038625e40d289730e6225a4272896509d20cdc0e495af2071072606c88e312e6052c49f82910cde082c460414b81b24aec4b9814b12ca079c81c414b86760cf40e180d912f2076c88592bb12e6069439889690392230419c84e52bc242bc471814b033a229a0edc0d9037e4aec4b981a50e6225a40e483ad073a1a1c2628b41080a14e20e4c0d9038625e40e2896312e619a47dd41c5866e0cec2588254837f03640df81c5021325a408482a112c2171c3564109914e042422e8962821304244b041c581b206fc0ed81c312f219a44b281c912c6114c45341bf834a083c39880d912d2070406c820f034a1cc44b481bf114e09040e180d912f20a3c2728caa837f0694107873101b225a40e18979033606fc0e288e1216e052a120c19b038e052e06c88e312a21ad419b88c115fa0abc08587e10f2a052c247849d0856258a107c0d912e5082e3ee82ae8387070c06c81a504161c944b9420b81b225d20f3c337067621d20efc1db12f5070e38480d9034a0b14071c8c712c103660d280d90e121ca416288b9118e263206cc1a501b227740e189d703ce272407185ab0b5a3aec6b640e381b227740d281c31f9a275c14a81e7139219a44d383370676038c10586a710aa1edc228899b10ea37744a681df2999038e06c89dd034a070c7e689d7052a079c4e48b410cd2269c202833706760ce4988895d08a20e141c1899b00da170443a8d6d1bba038c4a6420b8c0a185c3538d6d03f621c20f3c1a503862d040e181a51f9a0cdc19c8c92838706ec0e141db866e0cec8b241c381b2070c2e3898c838703644ee81c313a221bc4a689c90062007c48381f109b9070e2df8eba8213171c89640e38b5e07e4160820e81b3036407181a50e6a042485381db038606ec4d741db8b8e26020e1c54b11fa00c400f886f1d7607c44a184dd1361042606c80e3021206ec16e88c703b616ac2df81e7126e240414981c32576251a0f3c66b0bd623ec4968987052607dc0ee853b0ac1076e06c810901c606ec463886f130a0b744c888fb125a250475d8293038616bc4c341bb8b86160a0cbc1e72221042606c88cd01c7069439988d11f9a22e407188ed0212065c4ad86c7051e0c5c272871b0d4e269430b80dd1ada07ec49288b90e6645d4176894b051a29bc0ed8ddc832f069439981a50d4e08544924109834a0cf419c868f0d2235b44d286170b52139413e871e81c7069445c8fcd0e660ce40dd9045220213a4af0860512b626943538ac10d6a0b1c07188b508a6266420489d881c706947e688b909d20c645898d6d03f6082c0718109032e453404d87df0f8e0902105c319037e45a206cc1a5066e0ce412c8fcd01b20ae445d8b4081b306943998b1101b2082c4a540d9826a06947e688b911c20b7c399833706760ce41688fbd2a1626942178683138a1a9c06c8ddc85a30b7c14694cb0f961fac0d281a90d4e0c0c19142b9826a06947e688b911c21ccc1d6839d098a266424e884328f2370415c82cb8c623d8a15cc495034509b60e4853884b34aec09a82cb16220b7c0d28735066e0ce412c864d04da3ca47b082f9057222ec34981a3034a0cf419d90a7221619dc4d785570e1e3d8a15cc1a50e6a26044bd899121f219a4454829f88a625f2136c49b093a231c4bd4259a57604d41658b1105be096424e85c712f5096609a82cb05fe3ca212ac6870861082e09a83ad073a0cdc19d868481b30c0c348828d048a077c0fb8a250f921f2c3e887eb01b2037419188ed03360c6422541a3834a0cdc16881a3026a082c136829f05963cfc12a889f13b90956168820b034a0a7c18682b9034609543948307129a272414682d7063a22dc0d486ab04b10c76168820b034a09b414f830d0572272412a894d066e00c400f82a12b8a430c754430d834604d4105829f05960b440d28337227a25d2162d0a712f2)) (q (ReplayFast.packedGroup 6 0x3bea19dceff06722efc1578307015e3c1c2c583cf10f620543ff93cd102e454c3478331068e2c6c5a9830f01ba0cec2a585cf264620845bc85ed081a11b423786dd1dc205ec5c1879d187a190a19dceff10f6205c8a983c3079e0cc403683f312e24c8c410846f06763a621a3d15326462084237833b1ced0af677f80af057a0ce41e7887b102a1ffc9e68435102e016419883f31cf62d4c2e7932302ce11a426c8fd907da4f9c19ed2db09f10ce615e83378c463c2215eceff055e3be418382bd066e01641e7833110f6205c8a98f0727560ce42a585cf067a17bc7ef822b29163ee219ed15310424c8c7dc846f06772e0c7704339855e0c1c03683f3265d0cde02c8fe927563fba15ec2af1df20af418342af8c4e0cdc03683f3019a0abc78543379dfe02bc3138f0b1caa0cb659e887a864f2efc0fd945f14ce0a5c6614323a5fe3282183c3071dfd0c763158538862f0f3ca7f93c910f62d7c5df945f0a7619c440c81f90ece158414b940e862711ec9cf430d839e089c2e7932b29110c1e43d95351df90c0e0a4920285e71b7c2f891a92a990b7e02983d50072518453383f9277208041028817102a454c3dd90c7013e036c1878755039e089c2e793cf0be217bc35a866b0aa621941998015081e4c8a16bc23b254a48fa167c05307aa205440c90c70ece028404f8b1f244a08e411b80db241d0af603683f32b3d0abe1f9829f80ee3bfa14cc0b31a72350a132c3bf029e131212bc1ef003a07543438662849709241258752849f3a1c7ff9315200d093634191e484830de414790fd26bd07c620e945483cf1b5c0f3841d03e217c41c8839707f6473424f41f190be2184875881d0f52127a0f3c52d0a9617d48cf41e58b7a36fa0e3c833218e2054a1741c580ba0f6c92e8003219106be9ab919e83471204a144109884a12fa071c3cf2865020e09b9285184100c61f183b906e20da46668366803f0ce419b80e3003e171c5e24027872a415a00fc1c501c6009c0d1831d0106248401383371e7e00c400f8109038d020e07183370672020c2038c8a8107038c2038083004e0cdc018801f067206bc1c381ef017a39420e3c1ef004e0cdc11581c7044e3fd20e3c39d003e009c19b90ff0132504c0ab8151044e095a041c58901060c4a084c0e30b8a04220e2c0e3004e0c5c0d141bf828608d404941bb879e2274a0341af804e18ec0d140d9abb638e2013c3370672038c2038383004e18ec06c41a58076299a0acc0411b6d042619b8298805f2cf4a614027804e101c0714027866e00c400f833901c60564013802f034a229420285c7037606fc035838710de07c408481af053e1ba478741bf849e1b04120402f81c60cdc19c802f0709020e19185b30b5e273a017c0e3004e020c3a4802e821734bc6c08d4111b2340a017c1590605009e0718159004e071c0df802f003e0e7404c8681049a0eb419e803106761d3446382bd034a07140f281ef04ce0994177827502625204a3c81c1055e079c396895b124a042c4e241e792be24a44e6810b8216077477141bf804e038c0df83cd0d02229c4b181e72536117c4b942bd867a0cdc21841e7837e1a04126833d06760ce43a5897303ce259434c84490dca09cc13141c7804e12dc17980e3066e0ce41c281c7017a05920f2c909120a1cb447c4027804e12dc0e3814b8e9a14e2013c0270d82191c17a81e50812052a157c8ed11c61cb44794027804e038c19b833919260bd40a5c031003e07c40d781091e1d009e12782af073a007c01383a50132079415e82bb05020c548db86e9015619f41dd814a855f1d341d6802f025a07040b384fb055e191434b8159075e0e9419c861d03ca10240848c7118aa316caea807717790abe1d68aeb005e04b40e0833d067610f41d68a5684831a4c33a91b6835f33044a884171279056616f82af0d2a1aec0d780e3075a0e7403587410b8a171c1a381e5034a042416783070e0645d425f824102b2234a120ccc105ae256a0acc13506723fdc793852304823e8c0ac8dee860f0b3c34a86bb035e038c15785c502121d040d281e500d60d1c2e3833d0676520488a88d2859f1a5435d81af0e8201ac19e833b059e520418381c70a710c1e4708c0d05e90b3e1d28027217202ac34a86bb035e038c15785c5021207943a082df0b56007c3819175096e1e6c05482cf1bdd0b7e31882ae837f0cdc19c81be855f31d4071429f816602f41dd8db68533160433981e483bf054448641c591aa234439688c0835f0cf419d842e81c701ac07181af038a1d1420180d8838b038c0e28980835f25844c08991035e07164c58d4513020ce422d897b2a1635d20d7c72f034a1d244c681af057e0b6433d8940835f1cbc0d28749131a071444b875f03be0c9c0cd81a7035e239459988a883bf0a4c47d41c5a8120abc26484d111ca0c344be40e391f6077c4c582990062007c013802f038a0cb44c680e30e8e25844c882df11860a7c19b833b0d0610a216fc3070d62038c3918665067a0cdc16f83250fda1fac43f884b0d4619b437085ab12f6178c42b432d80d61d3433e81a51c0e26443968960838b077c4c58985089607141e6898c838b0a64018801f004e00bc07187230e8e1c344b08991110a0cb4183875f12820c940e282df1185112e0ef898b053f0a7c4bd443da90214e214fc45108be) (q (ReplayFast.packedGroup 6 0x267c3dd87ff0ece03dc07994d500ea07e418645eb8896079c0888da70bd602cc67145eb96d237da2f3c44b03ce04446d68dfd16d202cc67445d797063c3a2eac5cf045617aa2e3c817102a1eec86393cf10660a94ace445b8abe116a22fc0b31cad105e0598e9083cf02f40f343d9984205ac22f41e782220f6478d84170b8e01745b48d8d0baa58646b48d2d1706357c5b485190462079c6c88b5d0c56363a2e3cf1b0b8e02bc68045d5a712116a2e3cb6902211676125830c882f0f6478d811116d235fa1ecc11107b2105c2ce85c71a1a175468885d716ba2e0c0888519079e179c11886df028e50849aa8817083a49442f945eb8dbe012c1e18ad906a610742a588370635179e3138d608baf0174b0c862716ba34c22eacd0d00ba35ac2ea86271b262e0c1a38f2e8bab026c08545c7865a2da43138f1e8b3b04442ce85c08b871b7c8ce45c1815e33ba2dfc68f0d220d6a2cecb690b05161603b8e568b0702bc72b457d848e087a20bc111082e3c5a1ecc11107b2543440b87f5271a34348738d1c8ac317543ea445980b200ec4cf94d500ea21341a243d982220f6422c942e864f01749d788152772431c193883288b3205c3fa938d21ce3602225c11108b2158405e80b30c623c6c6d5857d1c260f042c1844b1c91160e05980bd005e36aa2bec1112a1a01044b588168ac304443188f1b16d2346a22dd50d008253ba22cc6311ec1112e54988d91c7e14ec6e9441796d2345a056c0ad1cad0f669c68d4e86f3051c09d8d248223044477f4307808e114a157c7090e710a4e02e83d88223044422583cf0662105c03e837901660c1c14984590c46395415783bf2316116c43d8b5326b2205c116810f26461ddc77084d917be3c1409a931b01aa127222dc44b082e04441bc8293008e02cc78384591caa21ec31182af23ba3f8c23d83ed102a431c3ff889d219620cca11852702ce10d47f88c0309f21a7c30a8bf32246255c10a8922855f0f3c198845b10f6205c8a982af1e05116e7ee91dd29863f8c40a87ff284610d486390cb07da01741e7833107e618ac29c889d27ce121c10b8f7d0eed116622d8f0688a70efc4df8579084a4e0430186e704ad0abe1169323220e125c3bb42938166011c1e7833107e62dd45b98de71b3a0abc02e86231bd221ec5a985cf27fa4d640718817103a059c3ea830f046e10d406e858b107611a426c840d1bca0fb427884f909f61c243898ded0a721a7c1df8c030e721cec36886d510ca1d5424c829312050c1e20b8db5060e21ec40b876f14d2158404843078222105c1bc8623055e02cc229803d060d114e22c8f1a860f0c1c9a444058ede114a183cb51044a1162157c0b31bd6379c4dd8d9c853300f411293488223189c088420b8e2614e444e4111889615f41c082af07e60a6420b8583060e04442c9820b11263c2a105c63b0b390446183820b25720442105c20b1ce90c1e1c092b907e63fbc740805d0b0a164c7ee8405060d161695c85848b3b3a0c73d8e85045a216a088c05d079e0cc4534859d007a4ecc3ba876d039e173c3df90c70ea6087c3c38833019e0444152846902ce04cc770459d91263ec22c8c517148916167d78a6905ad160e15783f30532105c6f5832d1b3915f615783f30532105c06645678d2e1a4c2e44561807a3be200fc01f15d9154e00f8c588a87007c5e540e1803e038229ec01f21c503be00f80ee8a77007c96344e9803e175a26ec01f17fd134600f86be896f007c9da449f803e437224ec01f25c5126e00f90d88933007c30c43b7803e0eda019c01f006511362e79489236642ea225c44d2c46112a22fd5b70ef51136157844b08be11347e1445f88be3bf222ac6fd08a9117e311845e88db30947f0445f88960de452780b308b73c2c4dd8e5488b33ec44dd8e7488ab0ddc229c81710f511369838d408897105c6da43d98476174c1ec443d88460d02218c223247d10be5e487968853109c2b8852c882f02f41bc440f865a173c115805d079e0cc443d93b9102e205411b915326461ffc2f785f121de131ca1185510aba21c436992408617173c1e7833107ee205c40a87bb26464f7c86387ff043e11b4419942301ba0c2a204c54b243d101686388152985100e28891cf29850f368a38814875f47e49e743adaada20821d2c6cb05750046008934686f30abc68542bd803e462c1df83f101120d4c1a8856d158612b45f042af9dfe0f3c15e803906f24da415783a52c6a379a1d2ceff057a0de49b482af188e312405782df1cfd082e741820b1b390e7636c949910f50e1e02c847b0fe2149c1c39262867300e402c8331102a092c40a83390ffe1a3ca6a438782ce10d404f913727990e1618292231b690de659f8f090c463bfc15e8f0b072a3c1a1a3c22305ad0cee4d18fea867300e402c83cf0662205c40a8819218e1ffc3b390cb106653549e6807503f60c3c06e82050f0a1f643cc88550b2214f43ea93df08de05ea183cfef00ee4c5474042bd9dfe0c1c43d88170ede328c15e8db4860f3be4157830700da0fcc19c92151e110ce615e8eff0672188c6f4888122324d2a19cc2bd055e3bfc02c833927563c2a19cc87b10321d9c40a90c7177e1a3c1e783f31bce311c7f5807727ae39fa15ecef9060e0abc77f806d07e60ce443d881722a60cec15e948b265e152c2e785ef0456) (ReplayFast.packedGroup 6 0x4660b582a902720462340ccf726d23a1a33fc51901a119f62a593508cf7540480f4493a2a6124a2d4c3cf011a0d64165811126da2d5c68e44938b9e124c991443d8aae10f22c9d02d27e513861f684e087b312141db4327a71a385a0b9c11100fa0fcc1e3804929160c9c8c585930ae6290420e842501fe18c405792bf1d324a3c00e81ef03a604d425884b90cf6098c0ea85a904e609d4331863b227e1abc591817307b219f467743d98a3e03e45078a2f05ba0f6233cce6918423bd20b9cd1d1eea399c6058f7701f205ca33bc3ef28790f663cd84b113e50c9ea458049078e044495f928f026a18c433b8679064e3b9c1ec8f22864f0c9c1968d3107b2358233ecd0907b2343a193c3271dea0f647984679815e396c057938d19dd19de2b181108c53189c6e2461f816636622eac09b019911661f6848725b90b2e00a82cb08b2371431382ca88b302f433b81110c3e18a430281d90c4e1164088805d2c3214641f986790716175233ccef117063cb222cc3cf26da205c40a88190fea1ffc3b38f3d0a32116468d46298cee187c08880bd0cf202bc732916d026a02bc28c83cf0ae614b420e936d26aa205c36f88311cb212843144679815e54340ec86050a32205c40a88190fea1ffc3b38cef08b2396a33bc6271ec119d6ada8f388ce700eca304625815e398230fc6270c463dba2b1c5631a39138624285df076d0b2e00a8111050e0b2c30f8d990c4a13846e44625865a38ea30fc1110c3e189433a8f610a3219cc7b8467587860f3c1988ed71d8a47cc28c936d1ce2205c616883122a63a74068c0d10f1a0c6a312ce651ee202f479e83271a35187e1e781110c3e0f0c2b98a41083a19d402e86250a3258649b6881710620c6c1968ef517063cc233ac5730786290420e919b2a120f3c08883f31cc214649b6881710620c6c2508e990c532e0c729461f8c3e18a428c866d0ce72cf4a28466d817a19967a0938d1a3d18a630f8625865a3d9230fce61017a396ca998cee8597005414382cb0222187c3188e371c9213846d5461f9c9a38e46d684e1967a5432165c11109c20b2c312861f1edd0b2e27082cb2132187e94b80bd07e60e2a270c4e10c3e199408886258c623dd4a868815218e4c54733461f89c2187c05e8d7e8c3f0444318909f1d8e2cf4a1744e182224e3479f86311e7911e601d8b54850f02bc23c428187e601dca1d40d18dbe2e642e14075a71a346a00ac3cf022201f403a80ad0c4a005428f80d107ee205c40a9153218e0a0478d8b9d1c262da41df8ce7016636ac5498c211c7e374c23d83ed113a022c24d84ad0b96509411391de8503044403a80ad0c4a005427082811b322a4c6e142818222147c1e783f7102a431c23d83ed1b760efc63f8047070246441a8828116ca56e48c74281884a15c42b283ed00fa198c8e0871525c1064e14382810326463a270c0ad022236dc0598b6919a503460688dc488432a4c6fc40d18c62371a02dc4e10b96548a00ad42f102e1fd49c18dc5271a181430f866d1b3250bc40b87f500820d0c2108629102a1ffc86383cf0662017461090cb00b6131c0fd8871109e03440e780148cdb02cc336461f8c3e37f2336c63119d1163e6748cd1011213a20b9c51f079e467c40a8819218e1ffc41288332196016ca1184c708ce05cc11e84370b1e1a7435046258c4a02b408894f5102a431c98a8dc88c4b02b46cc80ad08f30fcc03b8dc883a3148c2868e44815b01d4088862503a202b423c8a9316d219b2337c0bd1acd11e65498f18815b02f408880ad16d21702056c1d1022202b428f83cf07ee20543ff8d0d138e3c620e8c1110cde19cc33a83c7010e12dc2e584c90c0a123c1e7833129ea205c40a91530f761f5486387ff1842508c2638437039e089c9e786b908f2214c0e885ee8ceb189c78d4673810e13a43138f6e8cdf02bc3138e648cdb02f468c466b8f161eec08c466982d63bca32dc08709d2196a1ecc22b07b1199605e8d1a8c4b199419680bd022219943348b6907e61892334c66507e61612332c1111e3e2da4319462f8c5e53d2193c5cd079e4ebc40e886b2afa53a401d875d064d196e9c680bd1aa9193605e8d0c8c6702f468f462fa6ea3082314c04129de50ba312c07719dd186623d83ef076d17f640b87f50895179e291850d2145112e37e941302ba00d4b0341f98a46143481441e7878e1bf40ae8ca680eb04441f9844b03ce01d40fc85e70bfa1864312853316d2116c28c8a931c2233941138e3f07022a9a312c05d2c3218941f684870c560fcc29c9491298518963138dd28c330174b0c83f31e36373454994c31bf220541f68487113a189429c45fd80ea07e422581e70c3217f22f9c2310dbe051c2f9461996ba37222fec32d1bfd17d636b949926d9179e03a844b03ce04441f985e7152617aea7a8e35102a0fb486387ff184220cca118dd102ce10d4243820b841613e22f3c44b03ce37dc0fc8a8900e907e603a844b03ce391c3138e39005e393203ac44b03ce04442f385eb0bea3c6c6d580750166339a03acdab1736146419883f300b2543401c8817102a20644cf87bb0ffe1d9c03b80f701e6535403a81f90b3917d622581e71b3202cc088844b03ce17d46688b691b3d17d608885eb0bce112c0f386270a320fcc03b8ceb174637fc5d380592a1a00e440b88151032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe7429d83c906b203040468015017a01d422d8481017a0d6404d85830b2a1df44198167025a006c486824f004e35aa2cac80328fe3d022c1c6231e7d14ee069815300e90f2604683cf06b202f40608015079221dca708d0c87930d6404680c1002a0e741e480bd08b702bc34043c981a601d42408b5302ce04b400d879a873b034c02582b5a51e01d2056c3f1015a0af20e0c1c10cc102b6056838a856317bc359840d101505ce06990250cb64012075ccbd0a52060c9e180eb2ad1034e05e81730d46034c1ac82b5018204447b183c90c4a0174965862f0d5505ce046835901820b2c06983cf02e621dc34d4173817a034c0b986751ac905ce3518b8301a60d64060808d059616ac1f98f290b9e08ac33e932e81a702f41ce808d079e0d6406980c102220b2c28c83f70cf2205486387ff02e616a45ab83c90d42571ca3f8d190a7619920b9c583079e14641fb88150ffe431cae3947f0cca3cfc22d8f3a81a70e740b9808d079e0cc41ac80c1059621ec33c88170fea034c1588583815e396a069c87b102e1fd41e7833101a60ac62ab84930681034e1ac80c1022221ec40a87ff28fe199486383cf00ba131c2c4809f02ce205c035804906620eb49918f2308d230b40a8812d025e0e6c1d08023005a034c158861d0d2a07ac8819566873b02f41ce8173011a0d6406082cb0cf20f3c1ac80c1022214641fb88150ffe02bc2c186af1ccd160e1e783590182044428c83f7102a1ffc86385ab12220fccae3805d013e508ca3f8167086a567c1e18c2d010e30447ba8f6b090e13841f684f9265e45d491980d502650e7605e83c302e602341f9835901820444165887b0cf2205c40a8c2d1062454c3ff867f015e4afc74c8e59026a2b64a3f841d26323ccc3158f30872b11ac27f947b27e505ce1ca81730c490e560b982b5072a02f41ce44598166399a1cec3cf06b20304088936d10321d9c96185c0872b05cc2c142b5811a0d6406082ca82e701d40468359018204441658173073a0ad42ca83c90bae0e5422c45d7811a0d6406082cb02e60e7408882b50b2a0f2402e80750a764b2c7af45958cf6413a22dc3c90a750ad602e93ab0cda0f3c9b688170fea01749d592cb00ea0ad45b492691e7e0f2429d866e856b017496580751e3a0f2415a439d811a0d6406082cb073a116c2ca83959eca0e5434d4595873a0f0c03a85950bae18be29d8f5e8baf05cc1ce8f628b2b0d6406093b10221116e1ce8f1688b3017496593ab203a14ec810439d82e602341ac80c10596044402e8075079e235c9b692cb275620543ff9423073a2da43198359022202341658167086a0e745b483f30786116405e853b1a31116622c8f6a873b01749d583c3056b3c7c78e853b1e3105ce1ac80c1022205cc15a839d1e2e538479c439d8c9a116c05e8d10856b02341ac80c1059601749ac843510f6205c8a9811116a6059c9d592cb00ea0fcc15a86c72042116480e42b580ea2e0c43d881722a620c41e7867f0a324b347874173811a0d6406082cb10f6205c8a98831022201d41e7806d26d221dc34e8f110cfe175a03ac2b500ea1aea056d18b0b2a15cc55d835680eb01d415a86a306b20174056948b0c5e030408892cb02e64eac1ce8ef482e70d6405686a3018218bc03682b50da205cc77846d180ba01d41ac80ad0d46030408892cb0c5e522c15a839d879e3bbc77283870b9e08ac1ce8ef6815b01d415a808d06b20304056887b102e454c3638ee28d7702bc72940758c5e0ad403a86bb00b24eac77a46bb856a1ad63118ef28c5f02f468482b58d461aec35a86d10da618bca4583c7015e396495f813500da0f3c1f9833106b2173c11587d305520e7423a8e6b1cc60ad42d5887726a24e8472d42b5815e522c036819b06b239940b987f101fe0ad407c89ee8da7066c0468359015a21ec9b48815218e30842c146d18c5e1a82363c5cf044e42ea35fc6551a191aee35d80750d6a1a8c3f186bf015e399a35fc3cf18421dec3be90c70f161d9c4018815258651fc8cf8f1d1eea3ddca4583871e5e54e47b546bb817a01d431786230d6302bc67793ad1cd118be31786b480eb1ad40cd86a3011a0fcc1ac801500ea02f435880bd0ac718c490a40758d6a02f42b180bd0c6201d479e46b9807621f235ac35901820442358c6a329163cbc025807d06b204441e380871de63dbc60881730ae60d5c28f883f18f23daa351c3590182044433c86a28d57345c9d68f648d3b345c9b48f168cf302341e7833106b21ac434e80c102220b2c05e936d102e02bc3558ef30b9e4c8c9ef8469079e4db440a87ff218e205c8a985ab07e60d646848e531dde01649d693cd11ae19e421a816707da13e4389932f1dee152cac546ab818202bc1e7835902224db440b86b1066211bc46c93231ccd0b061608cf48d3b1ac434e835901820444773846f079e4db435588168d6302341e783590d620304057811105964db440a90c70ffe1ad49d686230cf11ad605780bd19e251fc3118d308d6302f404683cf06b20304057811105964db446c88150ffe1abe311893b19dd055e0ab916c8d5b146408846ab86624c8c79f46a793463c6234ec3590182044434e86a39dda18bc312469d811a0d6406082cb02220f3c9b68b570d3a1a8605e85c08d3b236405e8d0888bf117c686469b817a345a342c3cf2501) (ReplayFast.packedGroup 6 0x66c01383f3259617ac03a80b500ba009c9658dc300ea066c05a83cf26da20543ff9423086a017446c80270c460fcc19883ed0c56082c29c848727ce173c6ea4249890e082a05ac0271b32009c6e0835900ea066c16585ab002a009c1e783f3066214649b68817102a20643ff8767104a117c03693ad016a0e2c1248327252e03e472680790b5e16c42498466849301d41ac819b05960f3c9b688150ffe4f3421a80b5103a20ec40b80270662188c1f88519055e18ac124445f804e58e2157cdc31b8e11ac9914249a2a620c46e38dcb2646173cb1586d708d236cc2f6818d0b5a0abc27c41fb8dba15542f6417b849215f206ec4730ac101d643d80750996133c253407590f6133c0138dc31b82205422f83ed066201d402c83cf0a7a132c3ff9423086a173c9f384fb098e162486390cb1066059c1fe87090c56037418781fb103a20ec40b9153099e18140138fb702f61e644288dcb0dae1ce49e085ec899f4774265430b8616508440a90c70ffe20cc26c942289970d6435781108617133c265830a80eb0d6403a81108a7b117c01384e98c46371a253c45f06b204440138815218e1ffc419942302ce10d49068dc288ff462c02694352a5e4dfa23ec42314c5117e0138dc906021116196867e882f0534159812e87b310944df434f860e485203ac0c700e90ad623d90d6848f006ca1541858bb60f6202dc50d105211d40b7805b1669005600a81850569005600a9369048e188c00a834f079e14441fb88150ffe105ca3f8027030a372220bc417030a01d21a7c247030a00542d5802707e60d6422f8ce307160d3c2228ceb08fa337423f8ce509d2188400c8ced18061a7c4c4447fa3ba0d3a23ed5010029111600a82938b1a0a4a1a7c45f06b20fcc00a85ab07160614013824719c60f1459d85e3122233442a6853d0b1e11fc23e8ce5088a141421c8aff094e161466e930d069d161652f92688a9b022422f835907e600542d5838b030a009c1238ce3078a2cec2f1891119d65464b0a8cdd19ca0fbc23d929f270217dc1a7445f848e105c3118185002a009c1ac80c70222147c1ff88150ffe51fc6e44417804e061430f43fd87da13e41d8861c853333ac0598dae848f091c14c435b8fe20c4c0b3843506174cf44194299804e06146e34247802a156443d881722a62ea20c2c015030a0c2c1238881027e2f3401b8059079e0cc4aa3851127ba267c40a80fb01ea431c1259201177e4ff441982030d1e2252123c2470c460d640c2801505324eb49a58247170e0444aa39021204e544c625424786160d6400a818505320d6c5c3954702221a9c1fe8247203d0ff61f6830b08f614a40dd435b802a06149d683fc8617061414c835906162f3433281108617061400a93ad05320c2c3118359030a005414c8b870222551c05b82471d210c2e1ac8e93170e18ba0c2c1850c46105a0c2c35b030a0f3c19894c3102e20543b790c721960c2c09f8fb7042e024a185c18506b6530c40b876f102a117c20b848f05320fcc185819b291e082c11684871f110c2e0c2835b2986205c3b7851105320f3c78e9595045a0eb4002830a84171ffca118435218e20cc0b383ed0415117e2a691dd06b5105e00a841706b70a6422f418586b6188c0c2454d85323c620c2c185002a105e4dd83fc86b70d6c00a8299048e3c721afc6d50fcd0d6e8ee81858532005433d84170cfa091c1ad81850c4619ba123c3cf066221ec11685cf102e205461787d522a61eec08787ff000a000488385ef279e0d7c1ae86b30aaa1534123868f2b95105e14c801527ea1a14b0a8817000219bc3b795950c460d6e20b8d54830b0a6400a83cf07e616349d788150ffe0d6c21a8585030a395a337cd5701663a4a1fec2991e3d0e1e0598e5a867314bc9d140158d421a8c31886bb0d621aac34e83590cde00540cd83390a5211ec01383cf070e372c1fe8815113a0fb46e44387804e0f3c1c38dc88d770cb4358c3590cde0054357c027016e366219cc03900b2009c1988bbf10f61a3c40a833904960b7c71c46ab8d3a19bc01395471b851a8e33782b48d4319bc1ce469d8cde009c66983590cde031c00a467f804e3662337c67f0d3a4e34337469d8d3a3c6c33f8879149e18c46aa469d8cfe0f3c1ac869d02220894ad8469d968e19fe3378b8705323c6c78886750cde147c1e783f7102a431c40b876f05323c4422f91dd106630840b38d0d037e066c03e8f1b0cfe3c5c340c22d291d19fe1c08047077e223c1a88be31e323b8c787842502aa485c15993c28cfb3a340598d508cf73a2c0598d4e8cdf0a6478d866f0cf218c478e4679806e4decaca4403827e11bc20146758b2a3432337c3590222031c686466d89220fda332c0b71cad198628b8c448cb70d645e6862e8c9b1444a4d4633818e0442317c0b702210b4624082d08c4b00fca9845d7804e371a2d4d3cb1c75165695c8f1c8a77009c6e4445b8d0e10b21e4c3cf27ba33f21cec0271b890ad60138db6849f152ca2a41f18a9607c2069d4c5276501d6669802781a6009c02482b4804f009c03a8359011a030400a80bd0d61009e03a802706b202340608015017a01749d58d1f00ba4eac01d887d1e3d01d629d83c9015e01d40b9c6231ccd01d61ac808d0a76030400a8111004e017496580bd073a0f243118173008221f468e402781a6)) (q (ReplayFast.packedGroup 6 0xc08d40eb804e188c67783011a3d02b61df80ac816b03ac02d94cf016903ae02d80b5194603aa086c3cf07f2016602d9193244600dc02c83cf0662205c40a8819218e1ffc1258767219620cc2df93cd231201cc0fb80db061e0a5c10b82130faa1d4c206810d26c903ae0bd80eb1e7d05ee318862301d602d41698f3c81d703ac43c805a81d702d40bd805a816b02d402d80eb01360eec02d80eb0136009c05489bb0563188c68f40eb81d6016c43c8287804e3472075c0eb00b6553c02d802708aa188c64c8229060233d2075c05b050e0ac4ada80eb0cf2413a075c2b101d60a1cada862320a226ec318904c85630ac402d82872a6619e479f42b180b603ac14380752a660f3c01b801503b22fbc5f586231e8226ecacb82cf0cda4a8a075c31701d60ac405b8ea4862f016c1438359170e0442158c0eb0562396a169d3ad1e810ac602d865b050d0abe9cd862e850f02d4075c05b10f203ac0bdc03f002a076418b40eb855e009c68b40b5804e344203ac88100b500bea7b81be804f009c00a802f00b60c9c09a832d050e2aa42b99191198e031c1cf8ccb025a01d40b3877b1065009e1ac805b064e009c05a817b0222449c19681351e5a477409e8f6901d63bc20bdc1431e5902d6196805d004e0c9c1438253002a016c1ac89bb26b210d405a863281c70b4c3c940b5828631dc65f92cb2b9a2fa48c583131e55009e1ac863301c60cb4193828704a6005402d8027033604dc5ea8ef1181202d40dd40e3865a0174193802f00b60f3c198835910f64d6407188170d22162c8a987bb018e04440a28137259608b42e7817b220e0ac4991432d802a0c9c09a80b3005e016c1e7833110f6205c8a9822d0b9e043c2f78e530a96331c98d4327805e016c1e782ed845a1dda143c0c705da0a1c02d802f10f2005401383590222529489581431e4621ec5a9881702ce08b42e7915323be1f0a176c3590c660a1c02d802f045a32e2143c05b005e21e41c34075826a016c1e783312636332a017c015005e016c1ac8287064e2aa41768287064e0e0400a857328aa1074554802f00ea0d6422c8f63262a031c3c1908702210c9e059802f00ea399c4dd8f6e850f016c01780b304f100be1ac801500ea18c4059802f12220fcc1438327069e2ecc4dd8c08864f396c4dd8f3c850f02cc02d8455149e26ecafa954e805f01d414386310166016c1ac802f13763984063814502210abe312805a850f01d414380b30c6200be7b0802f1cc90a1e02d93ab275e00049ab4075922201d47ba83590c66244403a8327002a016c05983bb055e3cfc1df918b026a066cac38e67289230441438481093a06ec06a8666864f0d6402d891100ea0abc176cc610c650abe48880751eea0d6431982af122201d4059805b064e399c19694f505da3cba196c91100b600541e78c1129ea04ac0b3816b03763bca193c05b0166244403a8278855f0d64157863285db08a4a5042af8166244403a8e6700ba016c965819b122201d41e783f31ec63dac0e2936d1de6092440a4075802a0fcc1ac82af0c464ae41938075002a0abc95c862307e60d641768327982e0d3a176c015055e2f440ea80450c460d6495c927326b626fc3438579198e02cc21686530c66527c02d8027079e066c7b88a3902ca0584176887b2b1a39a40b3812a855f0c9c15786231e82016c1ac84552b9a18ca193c2af00eb188c02d835900ea18ca157c6230166016c734844f1e810a1e8ee8f6a80eb05147b2405b80b60cb4157405b80b6009c03a84451b5d01d602d807503360a1a165c3c529e50abe02d853a838f2a4c71f40b582ce071a02dc05b0c4e0e7202dc075004e016c02e80b5059506ee24083bf009a05543e18707025e15b401680d5056657e205ac0b5055e00548c5805b00ba123c03a819b00fa009c1e78331099211ec1ad83ed064e21ec5a993590376038c40b881d02ce05ac21a869109f616242c5883b231e0ff4384831316de376434f843726461ce4359835f0fad0c4e23d83bf06250c9e05a805b06b611ec15783bf002a462c3118075033601f40138ba11c9e467c40a90c70ffe3084a118dd5086a0c4e045849d18f25112157c05b00ba01d401382af05974b2c6e142af80b6188c01385d726b21a441579605004e36ec5b3840e855f01d402d80b506b611ec1f681bb00ba038c2c48b5302ce4d6421a83fd0e1213ec0b585ab07e60d641c1887b103a20ec05a8075002a009c0b385ab1b9636cc34f81550f861cec87a819f146d016e33f80150c4602d403a802701120fc40598313064e01348c584a710f6205c02d9153079e0cc41578db880b721ec40a80b5002a462c1f8808900ea066c03e8027079e0cc41ac8cd3177e16245b68dc300b60b2c6d944a7877e0134044819b00fa0fcc1ac8ba101590c9e31180b3094e0f3c01380b3064d129e03a8027079e38547208ce916ae4dc2233c22b279d0c4e0138075033601f405a8313016600541f9835916da117e04483bf009a02b2189c0b3004e0f3c18983279b7621dc66943138c4602d403a80271c2a4e342c742af84564c8c234819b00fa4efc2e585dd055e17ba165c48102aa4efc2ee91c11576035420d930302590abe2a5943516da2aea105c3ed08f60c4c29386f50d3201ea05ac20b016a01741ac807503360b2c01393ab1b91082e05a805d00ea) (q (ReplayFast.packedGroup 6 0x2c6c11b83f9102e20548a98fb7218e07ec00383350666027ca308177041207b48b992308e8f02bc06087468e934f7c40b47479e76396c02992cb1df900461158010845f08bc1cc47458ede205ca96474387a608941cc47418c563aba39fd44f1d591cf60a489c28e6f3ed4114839885e336ec1788d1123964e5a178cdbb1dfa02dc1788f3f1cb634442d8c22d14e10bc624785b10e6e52941784737816e396c8cc8d1085e334dc17892228d971b2c1db473582b611ec8b1852907da4634a4042d1877e0b42399c4ff08d61a72342c0151c39048e1ba805f230a35dc091868481c7038c9e747318f7e4314af840a588ea05e405246e587a21b92397cae9275d1cb690992830ea11cae8f48e9a8e5300547a3449d8a2e1272179c2f323520e5ca3d83f48e4f00546f94725802a3c4a38ec3d507a236a238cc3d51b491c4e2ab860a8e1f147434f873d23291c3600a8e5c8e0b005475846ff829245fc37cc3910eed11561b4946f08a912ee1df84bb28691ba600a8e248dcf00547a746898782011c95c83751356536402f8575085a104434483ab06d1168ea3185a30c920d5a372c3d52bd11b8658780928bd300ec8e14395828a14341e894c7148a0e542f486a08d2f173c350959486db1a5c1b646d5875614fc8c246bb87a21aea33cc679102d1b4e64b8c7a8da3000494446c59e124e546e346bba48e4b2a358c0151c191abe00a8f348d572fe48c946a7802a3d32351c4ff0a1a3f72322c64528b11a8600393528d3b557c2964691802a36f2347ce092aa246ea344c05f082a104416280328d0b0e6c4d5467f81f2457a056c46b015902169fc80848cfb470455e46798016327a336c3730b320fa49cc87b28ccf161c1264665a396523a077d46f01dd196e38290f70af60d5a329c02513d20fac86b4625a7b23bd215fc2bf1896382a0d7c143035d18861148cc8835f00fc0d7461f886a16241b64617abf61c6436283b68bf7368491f8dee8bd7188c6e445d787d6019438583d10a16205497988290b1246ec9f5836e8b8f52ac90945bf8a6e4e8a2d8c6231e8116be1c7926a8b27014c1a345078db6141a2c7c03f2499162e096812f05de113a206c40d21f6022c1db4585a25a26fa194cc9725dd0c1eafb8306857f0afc19445778bce30aa12fc57704bd132e87a84ca849b1a64126444d844e1132132c48104c9120e24192f0890b177c242457d809a57e22b0c48f15010cae2ab832a8aab01ac93f43b1876217ea2a6c3d323e500961b980248a7b29eca3343659f5a0d920f1c51103c509661ba82588a773cac2598f268a0f0524935445b8c2e54ba0d6cb0715e21cb40d641298dce1bf4094847e848f116c123450182223f2226cc1ad09b24c04a3944d996162c243928b06899f528c25e44a783a237942838dec84bf097c37c8688888b129c22244cb90de0072263c03b007e334a253c4c7094e3d52263c523184a142c7ec44a78a023d4a24ec4ff1c89123621a8844888b11147ae444f80364bb2135c26b089d115620c803285ab115416a44899e4e3ccc28e8454890b1214a934455957e4c04592872915ed0b6634c8c1e85ab0b5479942c7858e577457742c7858e0b641668ae2858f2b441638ad685c7221c09642c988aa2a5c15c8adb05922b9216ac48905c62b8416a8af885c70b8c16e8ad689132a5455982d9153d11b656e8aa705c62c2222acad3152d113e62b921b237d1116529846c886f1de4050440fa6e2500ca9c440d8d960ada202c1471a150ff628c952a814b047400480a48793014c6cc439f87a244d41fb439d8082541a1c3c20700720f544e58b1e8707014c872435f845e0c9a1add17523790d3e1e0805b29b10cb6291850d20dd0c9e01e95e6862f156ca7f430b8c5636c2169c11b102d0a1e404878301490a0634f8a1a83fb28fc72c41b58a1e06d20bdc03d1e2904360ba886c81d74504a9c40138026262205acbcf272a3b82056c14521d901d624683b680b7022c24483b680b307f46ea401580b603ac33c8014804f08b4617401581d60054202810c802b005403a8f750602399a00ac015016a01d402c802707e60d642b18f650602398203ac059002a02d40138623297a244402683f306b23d8c7338c110159016607583cf00b20cc41e7805b01d600dc03a805b06b203ac1e7939b022205ec3188a0082f705ec1ac80b5004e00541f9959f01d63dd49d68f6e82f70cc41e7805b01d600dc0bd807580ea08b42e7959522ae574c3b6417b81d60f3c0bd8059880a01649ee417b86b203ac1e7805b273604443118a0081d705ec14080eb00b6009c125c8931a3d05ee1ac83f3002a009c05a817b0496205486380eb0502009c98a8d1e850321ec07588150ffe508c21a88170ede02d400a828723160a0404d805b142e009c1e78331168a2e449918d0906160c4c68c42878496205c3b7828101d6009c02d83cf0662345c08d822d0b9e565468480930b26001409a85c71a310a063118286849703ac01394c31a2d086668781491a2d03ae0138cef01d602dc14040eb804e33bc00a80eb016a009c1ac806b07e62d1422f40eb81d6086401383c8843303ac1ac80b7285e044210bc0771a3d03ae0138cef004e345c40b876f01d6016c1ac80b70d020442109d3711b0d05ee2b18d1c81d7009c0758d1c82371e2c3b7813f08de3edc5e780930432) (ReplayFast.packedGroup 6 0x541e9815701820eb47024157802a055c6de441f82ee00dc9c58c38847f533411e823f12ed05de1f98177083e044400a850307161a9c61c929710321d9c2e18eb522723a222e1c1110b73514c39245038c621a9a20fc0150182369420bd4c3070f4dd43a54177802a0fcc1c3838b0d4e4a5c0bb405ba55a016a1c3c6310b56005401b8eb71922325420f94c303b20b3a0bbce5d1e26268c7a5416d82da02dc0bb8386873f02bc6f54387a87e0bd678593970ede205c54e93dc82ef07b40b680b702ee105c8dd80af02ce0e1c2e1851905ea0e7c8b8881f0f4e03e47cf81b2873f06346e142f58b8614648dd816700ca02bc5108c9707e2026c24783f309920f44235853326da0e7c40b881d102a206440f868d0eb620a43b387a70a0610d4a9d836f0b120bd430a80f9289a10ec2dc81b716de082410186288c2b23148ea42f58b12059c28c83d1015e4db440f87a7102a20a428188171062511c40c8767103a1d6c235839f0d1a13241f9848f0a66026c03591ff051618546e280f923aa10ec2dc81b7026a080c17a8b7d0c531e3c499932285eb0974526812105ea18ac36091288c2b37143d78db68b8702bc6da4387806e170c28c83868b8700dc8dd85c30c2a1d1405a4615831a3c122e1c623091e0ba427bd2232232464a20bc16d082e13da2d7c0f90366159e3d087a30f161d9c999811689ef005424ec0af1b79105e0b680b70743044435683a082ef188c0578dc7016e105c05791bb0c46127417484f70a22188c2478f7d015e12743b991af0ee21d9c3b690c5006e46ec0b3817727ca002460344f78c4612743b991af0ee21d9c01b84f682ef05dc77044f7831a3f8c28c814502ed127601b86c4882f188c08886ad002a0e840578e22874300dc1c3d397028a0cce3b887730ece46bc0bbc0f923da50c40d9417387a213fca71416d83da05b40b9817718260ccc6e4429585220e8414a857306e6159c27b839b003a478c2c383690d0e4792199c5b11b92014c1ea806b06663dd44df85792986205c40a876f218e314c911809f026a059c9ad8bd1198e1a1c0ea8c1705c63bd2199c333070e3c7a199c03707aa1444a619157102a20648638767044a31bc9eb41778c4605dc20b83330c4e127402994c310321d9c8728f1c893b00dc1ea864d1e35107e01b801507aa14448089156882f05dc20f806b0666188c00a862b082e0fa47a6441780a60f5424783f30a22530c92b8817102a03c43b790c718a6488c04f81350292059c79781cb1de607ec29843338b6205da12dc22d22ad065e116839882ef107c0b6817709d2065c31489a31b6d065e0cb81d907aa189c5cb8b9b1c7e530c235825a832f18ac1f9848f0a6212741ea83f9102a431c0cd85cf032e105c3f4419787aa0eb458d8f331e562df45c0833308d6065a20bc3d500a60fe440a90c7013e059c0a681cb01e250e43508dc285df13fc9f9897f0e9105de311816d1b8e107c0b681770c51096e40a82cf000e4c9a0fdc183090e53448c7841701aa48cc2c84177934605dc6db419787aa014c1fc8815218e027c1878237264e001c53380fb032d05de31583d507f2205c8a985cf03f60eb458d8053102a431c04f830f0b562dac6dc8dcb0dae1a7c26585f10bda08542a585911b6605dc7db800713aa2564a3082ef04b625222c8ccc729a105ce0f6816d02e6366401b85110acb4e2c1ff44998dae0c2a244c5170dae16bc2c8443f840e495220fc16d18fd0cce36b870e864b0ccc2e142f3844e367a0b6c0c105e605b430a88d902e505b6179806b02da4de478593790222126428894c3102e20548a98f0707aa014c863940d26f2268c23783c31df24afc09a869d0b9e152c91882150bdd05b67348e55002a397403584991cca005409d851922e2122440b8819103e20c43c58767104a1e9c250962b24de475c07c90d3083e01e40d98209040605b40b483250fda1e7c3c2843f0d161192179c2f30aca1ad477a45658aca185619b8f0a8acb05cc2b28b830096255440f87a71eea2434798813521a60c7c31a8f788acb2e0c3118f2f028e255440f87a721a60c7c3158f7682e705cc734449b9d02188c741449986e625c42b28ad90786021c3d9866d09c20932244c51922e2205c418915301a10bce17985cf002a394c774805307aa0f0c7708519010e123c1f989972596059ca27800727d211a477a8eef07d218ac24c87a485e712241ea849b1caa051c11586df0a320bca24dc48907aa2e0c72c4489875a2e0c2e784891e1e1ebc1138efb1e5a18ec2fa8f32891300548b681351706178c02583c3010e123c1f98f311df6396479291db05223cac270849b0cb618ac30a8539099612220f6c1ed1a210bc611d85d3090e2d8c0988167054a46b454541ed85e21d340f6474fa75e4d9c887474d815e0f4c72d89e70e97014c3a3c23b28190b5e11382d683db07b4688473f88d655920f6c2f1018207b22c1c73f1f8907b677e82f1015e07b4a298e5a86670aa43c441ed83da160c7a041ed85e202bc06087471e820ccc0f6433596c64f0c06a844f198e0acc40643339e22396c19983d5075a3c8a199ce5b02a23bf42e79171132e205c0b391530c562d8c7a186d716b617b20f6ce5b03da0ccc2d583d5188230fc77085cf2986205c16780071f6d07b60f68333a6f23b9a0f6c05307aa31047708fc10b9e)))) (q (q (ReplayFast.packedGroup 6 0x36a42c98df88c9b1314416864585b247f2281cb950a162eaa245c503218e205424583fe8c53141428f8fe28c2b1b9430a83f88c3b0fec30ac815218e18267798f6b283e399a26ad0c7102a13541ff45db978612f21d3c3c1098613041d38bc306922f1a2e1c6e507e614c42ba8e8b1d923b0c7628ecb040e1c2c546457580a62c9c92b44058d46424a0fcc1f91f66142c7d542e3806e30ec52283fb22ae04d440a90c7080a26fc32286491cc226fc2bc8053013e059c9ad8cc70d0e0b8a202c229080914ee1ff8815218e3664029940d04763722281cda70e9638ea272c5051ed513562828e40891714148bb44059d363fe44d1903e88071c3c79043c987920eb68728db6872b0ffc40b876f2326371a1c8c391064b04ec237822b06490e162eb919e8007000c004939c869748cc9894319828e050477040d189ca187202dc05b01a205b2008ccdb19aa0044674427d8ca234aa076d0c701d907b6662948e82db005468940d38476484a068c05b03da034405781ed00b60344069862302da347466980b704fa0be68b888170ede1a02169c76f0f16545c9ca427d8a22188c6a08ee107fe205c3b7827c82db034403290b5016e188c0c68cd31a3a342c1ca8d1881a7016c0698d1f19a614441e98d0902da0fec00382d2824f33a40d88cd681a707b402d80d12c4a034468f80b7024e0fcc0698d1c824f0f4c05b8cd3024e0ac624795431a15076e1f980d38362342a068c0d101a633bc06082b11706076a158c3d51a3e046c28883fb102e454c4108d0e8237188c68e40d387e6033403580d102360ac46698d1f01a633ba13ec22d2485034e1f483d51a3a09f406993e103f7043c68440d383f6034c686427d9a3a346413bd3f3102e1dbc34b411b8562046c6688cf51a0604860a4917f046a1be208dcd0f07aa046c0a483d50241046e1d68ce881a3046c13b80d083b7076c685427781822e0c6858cef03b723646844157858234d446c8d2481a3046c0358157018214440684163880a343a068cd0f07a60fec40b91531062342c0688d1c82af012c24780c1121a058c0ab83c3237233bc060851107ce0f0c04381850096181424783f303b615e44df86450c6a58f417c844104ad076e1e983fb1a1a205c3dd813082af33bc025890d026a0f4c0ab85790e6634620abc0c107fa0f4c1fd8817102a1eec09881571aa104c62188d0e81db05d4076873e823701ac66983f3019a076c0988277023614441e9816d07f6001c40a8d092a42347208dc2770a2233bc08d89bf083a100c684411b87a605b41fd8007007a205c08d8d2284ef0f9c045848729a205340c1918f0036035413b929f15be4ab426a85f90d0e0bfa13bccef112634720edc5111a3233bc1e9819582ca0fea0bbc03d1ea105ce2e9827682db0fec40b876f179e34220b2c81502af431c11d9497166104c66698d0f07a633bc288823b045252a2093cd1909fe12cc522841d007a26fc686412184521dda076d33727ed016e0f6816d02ee02bc0f6816d02ee055c035805b01d901d636486ca80b7016c0bb815700ea14640ab817700b601d405b848f024251e48dd81671872207c3d391d28243055c0bb962500b501d605b91bb031a30e477088170ede314c6da405b87e605dc05b805b0362135c6da405b87e601ac0ab8177016e123c299917907a603fc02d91e7115e46ec0b389fb27c21dbc098933727bd016e05b848f078218c402d947902c201d48dd405b891e18c405b83f30a6645e41f58065192e02241e986052376059c61c8817102a1dbc41481310d1e05cc21a836f144e059401980d5024e047c092805b253e076c26a85f90d0e04820b2c48f069618d4439949f29720482098cdc3272e3c12076c0ed07e606c41e9848f016e4f7440b876f0709016e1e0857500b503b605b83d3026246ec9ee8167091e0c141e985d3102e20543b7922f244636ca03ac3eb00ca022430283f322f214cc52380ed032a09f418c8a650c1201d453040ed850603b41b780758b4a471403a4131816e123c182816501fe0fcc8dd818d031645e429989e3148e122c8f383eb192e022424783c1081a04c494f801b01aa176c956930d06ae1074343944114a214ea245c8cb031606341e9860508d2122c3908a650c0e4fa2206c2b70d9210320bbc15702ee466428180c1170645b409a85c31caa0f4c9b688151ca611bc2a684cd000e4e722e1ce550a320f4c73394e7093a394c2bc846f0d39140e035815702ee466428183d30182395428c936d102e20c48a980d11cb1140e28180c10096123c2e181631219170e1e98f2f1ce6194440245038182181428183c3257e04d4025848f07e6399c2bc89bf169a107432284b31cc646e431a853904ae104417c45039caa399ca73849d81f2395c3a78e64883f51448e6831a868f0d1c7d7441780723c620bbc2af02ee0f4c20b873d1cb105de1f9817701990c0607c874e82ef05dc26b82ae82ef05dc157d1991b3105de2e9817702ae0f4c03582af233239941fc8399102e08943b78c531cae15e431a85850602398c1f381fb1ca50c0624783f3099213fc9a98531001a26b44da85b328b90abe1e983f9102a431c93c8e6682ef055c035848f052a18c40bb84171b5905de288803707a6105ca4d8e9082af055c180849d07a60aba0abc177083e005472e83d302ae04441c3936c82af) (ReplayFast.packedGroup 6 0x6061f9808900ca0fac64b839f06c618d429b818103450d8e64b83eb01120d8c5a7941b24f646ec14194f0873f0efc2138425270213749df8569072b12a42c9433b806e02dc1ca83bf192e0fac03280890c520fdc8ab88170ede488c09a833b289201346b194bf090206ec9df8189073e0dbc513854503de17841a4855286770e54314803722ae29a419d8f74872b0f4caae425b80d6325c6e380b7025200940c8825b0c6a129a12dcdc507fe20643b38db70333443c07c8db4832300941df8c9707d6022423d93bf04b606640c285d9270246ec611819103a61c6c70482e109f62a741b1c9bf006e455c1fb88170ede488c09a92912b9e4d820cccf75033200dc64b83d30676147c1b1818d2b0e29121b1c3d30a3e455c1148f2f148a06ecac3433b87a600dc15fc51f104e455a0ccc037016e325c7f783d303324ebc617881704521dbc7979223297e06340dd425b87d6022423d93bf016e0efc64b8dc7030a17649c089bf184636d48dd81910e36074c17084fb01f237141ff88190ece443c6db41d388f6110427384dd0dee12f20cccfaf1fd2479c3a74025992e0fac0448373004a194c5a78e09277e165c19d8089192e0dcc32980b7126a479c07f81991eea074c1e991bb031a08beac3920883a70f4c01b822e833338246f4851f142a139c8dd406381fa01ac0e98199006e018c05b84d7057e3db41e8850d04b50afe7f2822d0d55018e2f183eb00ca022423d93bf057e01348dd818f031a1154031836f144e1514415803280c706348c5804d08f602dc1df8c9707d60194044844109ce0d8c20c839500c655ac1a492ff0a8629340af42bf816e0afc116848b11ba464a245cfb116c23faa122c47b077e11042738245097a114ea40815e874f376c3d78de6873f0a3426f4395877e290c26884bc86db520c887433b8bc219642e8430d87a2455a0ccc0b7033237220e9c0b706e624d407f81d3057e08b401b80b1185d0afe01b85e307e60f4c0d8822f947a30ba0e9c1991bfe0e7c07c822713e106661f981b11b6903f664b806b01fa37040cc8c3b016e3d8c8bc822f07ee01342bc88170ede488ca3c8305237629340e991fe845f30ec01b917922ae0fdc40b876f244608949738fa88333325c1f58065011208bc14a8f63009a0f040c28198845f02dc6e0822f057e3f7c810909b01f20894945910e857f1d0c78b422f816e3704318909f07a600dc7ee80d92bcd06664df857917a2095c5138b3881fb03f40cc822e85672fe4aca422f806e02dc7ef81f38a3e15920ccc4d701fb0fcc71d81b1004f02dc6f1401980b60064013870d01fa0664373801507e607cc2b18f4c83e700542008f128333005402983f31c4a388c2b1874b1be61df43b390e50c62388207ec1990d21009e00a906923323ac200cc02700b601ac0f9822f00323984734803707ce0fcc1e98e67185e4abc07e80cc8033016c013822f03e60f9c03582b3233200647ba836d01fb11ec294918d025100661f3847b003200dc07e944f06763ec207ec05307ce11ec00c80fd006e544c15f958881fb429407e902a80330dcc5e380191ee90ace8cc8f64845f07cc159822e840b0814186436d806e0d86a278f0a85f714a4168c3d528ed0ace2d881f280330efc51589e900324e041db4265830655ba094c04d08a5009e02d80270d220054094819909ae3ae20ccc01511263d3a094c691002a06641f981291d6e3acc2b18e89044a1aaa094c1990d2204a400a83f320d641b42b18401201904a63488015006e066437283f30a0a04a483985632936404a094c6e502520fea0ccc01520ca0054758906927ea04a60cc8814804f016c0358027025108be26b8e68804f009c0f941fd87e61904297947683e736648cc8dc8804f00dc372802683831a641b64181826a4552094c129030207cc6e38629006e479ca1c8e66830307cc0fe8dc7045e13941df829106e6056c37283950c3a578c0c082d10e3e099437586e507f62054863861d09020efc159941703820d42159c6e5161615d476d8ecf0e163b72132c15b05a20dcc1df82ff1536534c95d82b3084e109490b86630b2e1722117c3f30c2a0b4432041fda13e466476341f383e60fcc06686fd07821b940ad863503fa08bc27d83fb102e20543b790c7232609941ec918b0af20b8e8f1859284cb4abc536823b044a3c7a117c3c1074e2f9a0fec15b0dfa14ec1e084fb0a062f0c26141f38c6207ca0fcc2251d1507ce0f986e507e60fe440b88150ede431c9118135019a1b941f981fd0c6a144c29881f90aea16147648ec31d8a51ac76541fda4fa224437982fa83f318d42e141f39b4e466471d4129825207e479780370dca07ca0fccdad1c9a13543a5412989160b8c1f981290199072e1f981f9045e5912094c0370dca0fcc09481cb0c6a09920e5c037078229141fd8135102e205440c876f218e1d9c8c9936107b2462c4df857903fa478c029809f244a164c0b380f1095e072a094c0370dca0fcc0a7848124be04a4132d64503e708a46174129829e120404586e507f6205c3b7919326c2013494b857923c6099496285f9005a4efc0f98361025109961e08265084e10942c942e389160b8c37283f9102e1dbc3f792228b27180c59b82d925590b8e1f982e30c6a144a171c63105c5122e245853b0b26013431a850308a5164e2828f2b1c86)) (q (ReplayFast.packedGroup 6 0x45b425891a515ce11b40b38e6d15163ee200fc3732336030473d8fdf1f52014c16b4019809e1abc02780190c463cfc00f802d009e02dc01b80630322147c01b8f3b045a0c320c8c2b31f7d018e00c801f005a013c8dd8167016e005436983f300d64a9c0c68627071a38241358441037a018c28f8c6280c700dc7708fc116c23e942e7822d2b2a1dd43b688610f7e43142f782552b81013e00c802d003e016c03580b7009e018a033c51f006e0642031c01500ce3d240888623002a00dc031942c80cf044401b8067031a121c85a802300a204b48f6813525e9019e00a819703324f540b380670221066623d83bf01120fc41f990b5231e005c63c835106ae17141c541978222005401b8f910a3e06461999222809f01ac02d8019003e00b405b86232376013c0c8957707e6188c8dd81910c52325c03283f1011200dc8ab83f7102e1dbc91181351efe06640a18f2f18c20efc24093bf032e0afa0ccc135192e01941f880890c463f741df8481277e512451e81978bba462c55d864d2ae612fa0c8c1670c46063419b8181ab0e019e07c851f2b05013e00c802d2376325c510806500d6016c00f80b707e202240338181032e0f447b48b61009e12040c8404f87a20e3c0b38a73009e462c0c8828d27f647f2027c037009e3e120c0c62322f20ffc40b876f09ed019e8dd8c9707e20224311818d00ce11ec0c08191806e08b4aca91970ede1b3c40b91a700f506061cc83f9102e1dbca5f9222809f04dc02740679e06147c1ff88170ede019c911404f8a3e16ba016c04f003e00dc00c8623005a0604755944f1f850606016801f009e00dc2d881f31cf100b600c801f009e00dc311802d1d5656543b78817232a1d02016c05b0032007c027802d0c463cfc17d822d23261dbc40b93f51e7500b601b8ea50c4600b4827404f80b6006400f8181002a00dc1f98623009e06441c581991d6a3adc5b08e8923de152c2e7822d2699066600a86230b623d320c8c627003106061f980cd00d6188c02781811cce188c31381911ede06641ea8623034608a47978f6b27ea205486391d1182218240b381ba83470f5401b84e522ad0666311882700a60f5401b929322ae081c28290248323188c17d8e66830b462c23d83e90a5246341df815b29b6458c2128c790dd652048e09233005648da0c0c06b009e06042d8822d07320f447314181877e0fa401b847b0a52061c8c68181030a462c2e7822d2b2a46043ba86cf10c2458ca72807b097a17bc0ad90fb076a10942a584852b3211fa0c2cb61006e0b44aca876f102e18ac8ca8e948303189c31585b1006e3b64ad69594809f188c0278f6281bf188c7b1404f806e08b4aca95890ede205c31591951d9500b61169588803f016c00c8dbb005a060434886231b8e0fcc035801f144202dc64b83bf07e2022407f8dc50322462c6da851f07fe205c8a980df09024efc98f85cb084a013c3b040df816e147c1ff881f0f4e20643b3881b102e46ec0b3809b0c0a0fcc07c8079036e080c1048dc307a2000c06f819916e22dbc0c2419987a211d45b58b6726461e3c4514191816e37141d380b70a3e0ffc40c8767075a015402b881f0f4e46ec0b3809b0c0a0fcc07c819900f206dc5bd8b77041206163c7804f13f5007e3118dc701122fcc1df801f2376063464b8c79144202dc03283f1030a290c220861306dd06166e285dd048a0dbc2c4861b05c213ec1ff881d0eb610fc6db4181802a387451083f31c6e02dc6f180151c3a46ec0b38b8f1726026c302851f01f20ffc40c881f10361d9c3d38079036606dc101820900ce38d429983d10006037c3c789fb0c5643e471e80fd8d3e2b3206fc0550876037a033d1bb031a51e2016c691005a31fa027c62b0a6d00b60358dc1009e1c7431383e9077e37141fc88151032431c3b383c91026022c24093bf0bbe177401693d902ce47446cc402d804600b406a82d90af9013e1f483bf08f614a48c6804f02b6458ca6d86fb084a31e439a91c1004200ac2cf93fb0a9207a41b5404f89d2013c1ea8d98809f0fe440b91530c5600966dc95411b95006602d806b003200946dd8f3903021abc7a080b707d6005436983f3071a3824a3780fd078a03a402786fd030a0644240815500ce55c20c2c3d31f7e0fe42eb86351f8d013e1f9838d1ac60fac1e28e09169e02240c2819109020edc02791c5050609c4223864b0bee53f20c8c3d3285a205c3b7912b244506161e9873681d30f141f58065011211ec2208185076e176495691bb0dee139c0e984cf093e03a41268a5d003a013a0c0cf410c6236ec07ec4d71e7d009600c8dbb004a396c8cc80370b05009600c8f4107a603f41f9805b003200946dd8037071a06048cc8883275e30bc40b876f244604d431a8eaf0a3a1a7c3a18e8709962c1c2948ea715e61c2c16d8b1711223a5a0c0c03703020f4c0fe40fd80323d043188dbb006e03f40c0d6311d5503f66dd83d30b56100405884fb07ee205440c8bef17d62232058c3d328ed0096752919920a1006602d8019004a1ca405b811101620fcc2b180150c623d3c00a8f1306023d2a058c111002a3d3c1f981b11e99018e40b876f2b2a3d32012c01900b601ac07e8063004a064412d833b016e068c05881810c6a15da0d1c08900ca0fac64b8129073e0f4c0c084fb0c6a072c1df86fd0bb5) (q (ReplayFast.packedGroup 6 0x4c2086c0c11a15038e0b58d8b102d018e00c805b00d6018c31180e3021a347405b8cd318ca342c28f83ff102e173c116876f22a606fc04985ef1a1e04dc2a58d09149a0ca2086ccd30c4e044a071cd1701c6334c677810d2316188c68e83bf168a342ca7a8127102e022c2408bbb01aa4c7a093c3d527e207ec40b410d8c4634743138623021a0f5469f8f1b0a3e52c2071ccef1a2e334c0cd8623024e0f5468e8d1907f214142e7822d2c96205c41a8c450eee454c3dd8239000a038c2f841278c4e044c1ea83e90c460efc0c38185081a099431c82ed1a39044e3118d1b021b34745b08d0c80ff1efc862862080c701ac02d80191a2e018c03f8cef19a6347c64b812907a658dc686407f9a3a01fc67781db1a3d01fe05b8cee80c701ac00c805b1a2e018c03f8cd31a3a347c5a28d0b0476147ca7a8177106a3434114918b0af20f64b0e8d0e80ff347c03f8cd281a7174c069407f87aa34742e9823b27e2207441a886b0452184431a8d0f1a42544c3858d1880c700641258cd2805b08ec2e683d5275e4ee440b881500161eec86384cd0442044c051401f99a2049c675401980b6006400f86af005a02bc386402d805a1ca200fc01900b6007c03f80af1cb6006400f805b00fe3ce406083c7021a054c95f8062821b043477e40df9836028203fc3e90c46021c03583c30c4e068c06f81bb03a6120484b81530bba4afc03f8c690395074e0608623078602bc78e92bf026a399c31191e71e123bcc1ea851f032106ee02580c1015e188c94781ba839715fc55d852c80ff109c03f84c48377399c01c91e707aa49843348f088347012c05781cb0182074c07f928f00d60fa40259413078602bc04381a31cae4afc0dd80f903d239bc5db85cf0456147c25583ff081214b20f4c04b282602bc04381e883fb08ac15489ee83e70e94a9f89fc83d3396411582a9081e27bc731953f17e506ee06080af1ca9068e1f486270096504c06083c3010e0f5402981bb257e068c1fc8817102a454c863936f17ae3b942e7822b095631b20d1c3c3257e462c1ea80c107d2021c77083f9102a431c8e881a302ce2fcc23d918f11e212ac220848309f2008c30d836e8377014c1ea83f9102a431c0dd936f1dc5074e0608627015e074c3d78e6483a700e4a2781d90375072e06081cb1dda2e0c78180ff07e63ca428f80f904560c744f941cb9cc2014c1ea8f03290a4dba0dec13902d64dbc6c5877a803f0064057801e83773c1c3d78ef8803f006402d801f0d5e1ca400a8e5d005b0304088804b28260f0c0168153257e16e2016c0151dd23c9409c83d5002a3ba428f81ba803f006402d801f005906ee07c819182d64b5496b402d805a396a086c3d529ea20541288ee680c73bf4a2780391e2100b68cc8f40803f01ac1e1804b003e00b4060941300c603fc0dd810d23164afc94781911cce02744df82750c9e2f0415d84b90962098c28f82c683232ee404e8e80821b030472a80f90a3e395c1b68e6480c7012ca09810d00c6462c9478191013a09d4131935a83230f540c88ef280c706f493280f90a3e0f54a1c803900c63b8a0decf750182479ca2b80391e3906ee025941301820f0c043863106e6466c2148f2f23ce25c456c8267084a0dcc4ff81bb0c52285425784b1143a0b944f041bb86e60f9c23d8bc7076e485c26886c9143a0b34501410d80a6012ca0980c1078606f40e58f0b0182054c1e1810d23163c241ec89bf0af212e4171410d9e1206ec77c83d500723c1c7828207021a2a620ddc3c3010e0f9c23d83b703260ec427d81ba8397030459f41bd921a4afc7f783471e5d00b67308f65005a147c0ddc38707fd064628f806397b64b5a016c0c11e05007e025801f0dca00b403181bd03224a3c0dd419180960f0c0c892bf251e04d40e593af103e1e9c73191d71ca5072e02992cb275e205486392d71ddd06460c8849c837b0304785804b01824a3c77093af102a431c72a81a3a83e3c12031c0c106e6466c07f806301820fcc28f80f92b7d064602992cb082e513a031c9710a960304785804b282603049d78efb1df2205c1189652805b007c37280c122f20fd440a90c71e0600b476493312129013e11889a8803f012c035801f009e030407f819100c64a3c0d181bb9cd20f54a7a881504a23bd20d1c04b07ce4a3c1e192bf026a0644a09919903330f4c9d7881f0f4e205c3c5851f01f2000c0cbc1b91ca6396418f8e6b0a4e2bd44f982c31411018e0cb806300723c7a0cbd3af102a431c3a5849c8323030478591991ca9013e7b2802da332398200fc01f033600b407f837312e20f9c5e38ad9084a485c043847b277e1af4364804b282615c48cd8267009e03e40c889ff140628741668f0e832300e4031d44f1cd1013e1b9819b12e20f9c5e38ad9084a485c043847b277e1af4364804f0d86172c02594130ae2466c133854b275e205c8a992c90bda45b425891a5229218ec15c8f330d52148c0d6402d86e625c42b883e715b210b422085bb06cd007e00f83730182021c1f3847b277e25c45e38ad9084a485c35e86c9005a013e56c83c302a64434653934326c6437c01182ea805b021c1f3847b277e0dcc4b88bc715b2109490b86c30d921af402594130ae2466c13380c1005a13ec8d291490c761aa426c8f0c805b00b49d794211d0500b640a90c715b2) (ReplayFast.packedGroup 6 0x399c73181851cad019e0608e5480b3000c0588027003200ec033944f01820164024928f1dc2188c029832f1e0a3c2c2e9932480b303043118ef900b23c2a033c019246a02c400c80db0182019c78583d50076500406086271e0d036e06d806781823c22001c02701620064060813100ce395431180ff1cd20f1c1e98141016a012495f928f026a03e400a8e5d07ce147ca168003102e207c3c587a7032d05060f3844b09f6504205ac6310169019e00c8027016204c403380c1078e021c07f8e5501f200540a0804929164a3c7348e671cba394c72c81f303f9050607c8e671cae2ec45d680e480cf030407f8e5500ce012494783c700ce4afc09a948b002a39741f381988263006405880c10282188c09881a48283006405881410182009c1ea847b078e006401d81a503b6479ca1c922524c213ec3b281670fea0d0c20e84bf097a05744448f090a461bb20edc027078e021c25b80ff003200ec0ed804929164a3ca9f944f07aa3b8423b81d90fea00ec1a2834307aa50045ec8bdd1df60cac16782a907ee11744f741db8076513c1ea931721ce3be20d2c03b06c1050606d80c10076479ca2b40b1804e00641f981a5028203341dd86230dca02c461983f9102e20743b7837710764f1c73183bb0dfa1b3c05486230c6a076c76f8ea103d30b6c38741db877618d436780a90a0a076c73540b1815207a49bb83f30776188c372948523a2059c53686b90b560cfc1c680b11e3e2e942a58cc70c4902c62d5862300760cbca7593af0162205c40a86730a5e0ddc2d9912529722c5c26d86072b4107a605483bb0b560fcc311833f071a3db453885ab007653ac9d788170ce618d43b783770b664f1c37e94b91e560b6c57941db8d3e1c2c39c41bb8db252620d2c02700320fcc0a083bb034a033456a83c50c4611ec2949585102e4ebc8ca8ede834b0fcc06683d507760f1423d85292b0a11da0a0cd99028206942748dc8834b04c400c40e58abe439c11387b901ca1fec5c681f700aa1efc10241418032050443c8d988283006443c803b07aa50040dd81d902822e6c5cb82cf07f105060dd81d9003200ec1ea940100a6050443c83f90ce606943ae93b9102a07dc14b90c7041a47443d8955b0c4e2e9a0ddc01910f200ec1ea940107f22e943ae855f16f60b3a06dc5cd07a64ebc40e886b2afa2054863803b280253a40298673034a1d749dc91d101b60a5c11f4141803221e41574027804e02bc0a041a38b9e0c920c2c55f08f1050600c8185028105b601d87128283009c00c8e61018200eca278f02816b3994a8c8e5680cf395ca748e6680b3014c42040278032009c311805910f20eec0a080b7016a188c01d80670bfe3f8a05ac0270032188c02c83bb028202dc1d083f300d6006401380590282188c1dd80b70c4e21e401d833f192e46ec4458167031a16847be80b525fe0ab43b690c50866152c770836524722934ad54067828a019a0a0c623077621e405b814103460f44849414190f2188c1dd801520ce02dc7ee91bb031a3df403340598032009c0a08623007601640b680b72b9206ec0ed85ff1c81076e01d8713065e38fc1e8846b2a924fca0ddc1db016e06ea0edc0150c46387c1e8846b27e6205c71181d3865e4c8a0ddd5c907e200ec032859906de10d40dd803b136506ee2ff8de482db188c01d8e391c6a0f44a0086271c6d016600a8623016e06ec0b68e231bd246ec0b3818d00b105b60dd8627016e00540e9811102da38820e9c62723760cfc1f9888b0112188c1e5838d1c1213ac30989fc837702dc311803b1c72378c3138e370aae182c29181878c5638f20c2c03b2a6d05060a080270032188c01d8185242236b20c2c03b0a22108c908933909322dfa0a0c0270c46006401d8b93171e369c71c83d5280218ac71e919505be0b3a093c5d308de0504154946d11fd009e0c381270032009c0c281ba83970aa411495f0830b061405b82f483773d8c7b280151e8e02dc0dd81cb0c6a3d7c1c28f6683973f649d785d70c6a3f820ddc0b72c4a51e4a8d41a39fba10141fb88170ede31849e34027830e006401381851b91009e71d80271bc60f4c01d942d102e1fd4ad940278336009a0c3c019030e3d942a38e68830f00641e9803b27924664083418587a6450a098c3d30476014c050937d00a600eca0580a108ba54943bd41278032049c43c81311b9105b6878915b22e104c643c803b07e60f4c0d893cb004d049e00c88790cbe00ec2d4801910f2197c01d93cb0b9a4ebc40e886b2afa2054863881722a600eca7f85510aba4f241978b8f1b4e014c33981a506564744a069019052e17c418780db047a1acc2054113802a3894a748df280430efc40787b306e6005c010869906a231e4336405b82b6536a00cc05b00323442074c88b071a289c0748e08821b085c689405b8032016c0b6406399be224c67c405b8032016c03580631a2e044c3118d1d0182012ca0983e9015e0f0c08692bf024e4a3c67781351a1e3424071c0e329e9049e0438b491a6a33cc25583d50b9e08ac296840907f1043631380af021a33bc28f83d51a364b34686411380c6012c02d80191a2e504c06083c30226462c95f81271a3a02744df82750d261a545a48635097212c4131851f05a9049e0578d1f00964a3c677802d1a11044e057804b2826347c6778d0d0486))))) (q (q (q (ReplayFast.packedGroup 6 0x36220d6c3d3221209f4795400f80d20fcc00780cc80230eec66b400f80d2000c00c800f0c4600440d2cce3033321e46c040118032000c034800f032e188c06e801119aa21e469740118a32066466d8011072233a20ccc03f278e21e49d287750eda3cbc3df90c50395065e3118cd7030b21e46a0400f87de037400a81851aba34a46718d6f1b064f1c03282a903861db400791b4830b060c0c28cd51a6200fc1e993a4830b14640c28ceb1ac200fc9e382a904524e943ba87310ed9061619783d307ee205c2e98fb68307335c6a18d35041e3b820c0ccf11a061534682417d82f2338c67295c918860f440af417990f24f1c6c082e91b0d04761fe93f32a960fda06ec0dd1aba34ec09c8d2881bb0c641bc8d34814b108c9aa406faa36360c68287db1a8501a6001801900de01a405280c101ba03de05b83bb19a503760a7848107e6188c92f80b70dca03747958cf51ac23cccb2285d30476171a06ec0b70902053c92f862301ba33946688ceb19da174c11d872c81bb00fc114958919dd02960608069000600640528d251e5603dc1e884750c4635842e987970f0602dc67a823b256d029603480030032037466a8ce505520f4423a80b719a205e40528ceb0c4633a411585cf0f2e1e443e0944b0239029623a83d10ba608ec3cb87830f22029206ecc73007e02dc1dd86230dca08a404a876f102e18d4ac483f519fe142c68340d588ea0372034c06f08f614a40c08069029e060c1328cbd02fa03548ba964709ea13cc1d48a1e83030304037852908f6000c00c80f719b6188c1e28d612b0a585a034c0c1003201a4001849519a501a6060806f000600640348ce9016e0eea034c623030201a405b83e707e614a40c2822919a50616669847b231a0f1419f80a918ba16ac1c689190aa9060631c8cd280df03040374141865e4dac684406f80de000c00c814101d105b6235815f99d20cbcaa483f6828302dc1dd813199a2131c90840f79652336a074cce3092a3602037c0c100dd037615482290ba610ba037c019000602dc31184c700de338c32f93ca80df0864a8d8d1e80d3005466f951b1ae50166675803f03c6360a013c14903c5000e00180af0006009c00c803b07e601ac02c862300d201bc00a80dd108e18d419683f7102e207440a876f0fea21ac41d882906860d1420e854b01d24f1c09a81432b9e3c92074c015065a0fcc31188471c3e3894713870b2a7a18c46e78e210596381418f873b0b5a295206ec06f00d2188c06e863501d2179c54e862307ee205c079c3770ede1bf4ae693c681d303a41c281af233e3cac5e9881681d300ecb0b80e58ede1fd49e38343068a04d40a1841d0a96573c79940dd87d601bc0cd8069078a0fcc3118089067e2adc318863503a2185c5d28537071a2d3c5258a83160e06b42d98e4a80df01bc31740db931e38fa037c0690c4600ec0378635016e036c2bb8fe507a230bc5d293c9148a08a42a5841d026a573c7dc40db80d201bc3188635016e0fcc19f8537071a382478683c518d646ec40b828d2b0902d67f695191f6501a605a806901b60054311851f153a0fdc40b876f06ee4f1c37e81431e49036e00a80691b7902d6317806987e6188c19f8c9700cf18c4074405980060064035806700b200540348f4d002a00ec1f988790362387c5c58b89170a38941e8847926e20fc443b854b0abe15742a888171c4237cc3dd81d30b3611c423a84730c86373c9ce800b00a2015c02a80ab23fe0a2c52687d91c0a0a9c233406980d60064013800300ce016405a8dc700d23dac811847926e2152c40b876f278e050c7978ef31ede156c78e8a4d01b63dd4632832881b70cbc1e89371102e037423c8f6f0a9e303c6058f2f00761fd41a186710336123c19f83f3070a02c47bb84710dea1b8c8f3838d01fe2872034cdc7192e3dac1e8847926e214342a5881722b21dbc9e381431e5e561c1128f1d149a1f0c03491fe816b21e406d80b507a221dc6e240db8c4e0fcc0d888791b9102d643c8dc281630cbc9d785d326e501be05b8db480cf006400a80671e9a005443c8dbc80cf01bc0588003004e006403580b501e603dcb1280db07e60cfc1c6819b23ce03fc64b958701ca2784033815e81ef0f4c07b818d007656c4a168229102e3cbc3fa92a10f8503de1e9822e81e702d46e340e59f42237474f40b580060fcc035806f192e02c41f7801910f206c46e48c650c4e4a9c19191bb0992026c00c833f07e6147c07c838d1c12139c2768a1515062b1458582a103ee06b4188406f816200540018019016a01bc7a640b58162000c05a8dc72376059c0c6818081b7189c7ba406f802a026c01d832f07e621e40d88df317122e1403740b587e601ac00c80030162019464b83ef01360cfc43c81b1016a189c93691bb111637ec2c081670b420c8c145801900760d143fe876b0ff246bc19f83f30a3e03e4a57838d02da06dc02b8055158e2e6c5cb878e816b00ec1978ba71bfe2e8c037c227039e439c072951f0ff61fcc07980f700de08043df859c8163000c00c8059816e0162033c06507de3194313926d23760c8c445818d149a097488b853f2832191cae140599e1221e46da4003804e0064058800300b2036c03381310c4602d473440db8032009c058800300b2019c06d81318092522c9478e631cb2103c72940db80ce) (ReplayFast.packedGroup 6 0x29646bd809703dd01a6057805880cf000c68540598022003c001801900ce0164669806f19a61bf4034862306ee205c9b893af1b1101a637e8d3d07a20ddc40b8a9080b3019c0088003003201640348ce319ca0ff406e40698032000c008806700b206140d28433003101661f980cd00b2335c672862319d60e1431a8cec80b300fc311806900b235f46c1838501c5016601f93a5028a0f4c02c40e38c6a3612034cd3b2aa6350a033c011001e000c00c806700d2334c037c8791a3901a666986fd0c460ddc56a8817275e350c8cf8d9680cf0064001801100ce345c1588cd280cf131c0f18d16803f43a46a540118182003c00180190022007c31180f6803f03dc05b814d003e1bf419c95130dca019c40b87f5098e581a00fc0b7003e04c4671401f816e00fcafe8cee80230064001800f002201a431180b700de131c00f406f8032000c00780110c4e01a605b8069077634246688ceb005a33a2034c15b0dfa544c31a86e51a12019c40b88150fea0ddc863960719a21b446724067a75e0fdc6c4850b1b2d004600180190022188c05b80e90c460eec66a8cd108de0f54288815e8023000c0088018803f0eec49c8cd1184e33a2008cd1f1a12131c9d788170ede334c5e78d16801f003c00883c7003e054c95f806900060064033862300de34d41608d471e5e02968fd90e680df046c0a983c7257e1afa033c00f00220f1c00f8153257e000c00c833f00de0b046b08d4700ce08ec3dc8f2e80df0f1c0a992bf067e019c35f8d1c80cf0f1c0a992bf090200a409692c526c60c5415b840d0c8e195c93a8b368023005400180190022188c03f80110c46007c03480030032019c669810b00ca19dc0cb8cd30c46050c9e3876f102e21e41094011802a01a400180190022044461b8cdf2a22356a008c0110006343a008c019000601a40378cd3014a038c9e3876f102e00449b88d88814b335c69e8c9d2ae901be00f8069000600640378cdb1a16589467a8ffb014901beb128d0b00de0294071c14319a50296a7a88170ede4f1c669406f99a20044682401f80d2000c00c801f00de038c6878d09015e342c09c80a50c460cbc6818cff07a211d488940e380de000c034800f003e343c04383c7096e172c31180af01c63b846788d2f0c560f541158d33037657ca071c0af01c6342a06ac2a901a9038e09c8087078e12dc2e5862319de0aa41ea80d50456347206ac16b0cd61dec9b7800b001247e410f40a5a9ea0f3468c406f800601a400f8d0900de34d41608d6102d62ab4a7a406f815e342c09c82a919de05ac08a8d1e803f01bc311801f00d2000c00c80670c46042c66a8cd719d2334409c80e280df00640018069003e01bc69a8d2519b633d46b08e9f02d62a8c3b6406f80de335466b8ceb19a204e4154816b022901be0378c73278e1db486287750f7e3424a8d822902323412037ccf31862350a00fc0030032007c311801500de01fe66f88791ae101be31191bb0c4e059c033806f19aa339c67482a90b9e155c115891d176a17ba037cc73278e21e43ba876d00fe34ba033ca6b19b5007e00a800f00d2000c00c806b01aa344c04d83f300ce007c65f806e80cf325c052833f07e6019a06ac00300d2342a052c0a501aa349466d91091e55035606a8ceb1a62362463980ea81ab0f4c28f83f7102e03543b78c73278d035666a840f19c9029666b8d431a6a3b8469e8c7307a60352037d3c70ede205c43c8d9329823502007c0031a2e00640018069001e01bc0578d0b02c6343c08d80a519dd01be001806f1a3d047628c841e80df003c00c800300d202bc685816307a64db467788150476060a013c11d19de34640768814801f01a40018019001e338c01386230331009e6718d5d1a76360c008c3d32a21003e007806900060064013862300de00441dd8cda8023004431181470216334467480a587aa1b7c052410b8c460eea008c623002101be00a806f1a6a336c6ad93db00ca0ba433b8f2a80df188c00a81970a3201bc66f80650cee339406ec3d102d901be0a385190c464f6c3b9876f21d6205c0bc8623002a06348dd8b2b1ae1009e0348003003203740138d3519b64bec03740278032000c01381470a32042c6758cd1047606b2085c127004d037603480030032037469a8cdb007e4bec0f140dd8136003c034800300320374085815705322adc672846b0161055e00c8127828e4722085c0dd028e00540c691c92376337a06eccd7193a28d2013ccd7007e009a007c0690006003c0858d291aba0aa469d80dd015e33f41ea816b022a360c3118d81045606f40058009075d04562e9823b15161dec3c587bb28da0452085c00f000601a406e8019065e02bc093862302fa042c0ab86df034633c41ea80a4834714640d1415780d2000c0ab417d99e634d47708d4107aa52da093c019000601a400780af01ba0cbc093817d19e234c411d8519035b508440a8183a18e503400081e282fb00640018069001e02bc0ab832f024e05f446c8d0482fb0f4c32884a2824f33cc6a18d351dc20f54237823b0ba64914093400f800601a406e801907e6003c066817d1aba34ec6948ce31afa03ae07593c682fb03740c1862301ba05f20c1c09b030606b41978d251a5633542c78d30835b0cbc0d68cdb19ca0a6455b82a90ba62cb20d6d3db0eda43140d68d612a72)) (q (ReplayFast.packedGroup 6 0x126c7f78fe5250e13fc06b40ad800602cc03680eb280a4a1c20e80ef0cde3b4411280ac81df146495e8177204d03ae0a2805f06ea3b6c85092bd083a26ac1cd848d06d103a60348003016600d4372801901d203ac72a8003250e03bc0b293f281df05cc7d540eb81d2000c05980350dca00640068e811fc61a8c0ca40e980d2000c05980350dca03a4a029287083a038c0a293a5096600f474640e980d2000c05980350dca006400680e91d9e4db49d28815000e2cc2074c00301661b94071d36d274a205400090c70e8d02169d2803d1e3901a600180bd003200346e38689000500d600180bd01660064006803500d23f7c84f8e3b1d924a1c28f8177204101a601a8003016600640068069010a126c7f7928701d1035e0bb8fb0810b000c3448019010a000c0598019001a00d476d83d500d25414815406987ce000c05e80b300fa0dd402f81c100da197c14c8deb1c9a09641a794c30d6e375a01ac069006901be0b98fa880d300640424035806a01a400180b30032003434483d3203e05cc7634069800602f400c800d0d1238e201ac019010a00d40018019001a1a247844035806a0f4c001837500be0f9c1b48443230a006400693a5007a01a4377806f29f249ea037c595000501a61ba921d07823c7201ac003017a006400680350d1237a2033c27101c100d600c8003017a007c1f380b3001a01f41e98003230a16241ba805f03820fec40b881d106221ac01a8259280a0d3c20e84a100de543a01acdad0ba601a200cc0c70005003600c8059000602f40068035212a38ec7648fdf26e24b2c40b8001270d00d60068003017a006402c837500be019c96780630a9600d406b88931cf5035e2e680d7045a42f206bc8931d85019e033800d00320164001837500be1bbc031854b2442038a033c00d000602f400c8059006b38d46f18da7004f05d45569370801b016400c86e5004e003401a86e505f2003600180bd00da572472182991bd611ac1fd92cb102a0034993402780b2006401380d705f2019c27f88931cf9019e001951d045a019a06bc00300320dd402c80bd2b9217341f9853305de36a411d8ac4804f016401382f90bc629a406b40278032016401380eb0bc6000c076806709fe3eac73e8243247d03b605e8a3c81d7000c02f8375017a1bbc6f2806327e6152c40b91532c5218ec6f6402780b20064372936d102e1eec8a988150a32000c0138067017a03ac07682f281d737e43638e3e80cf000c02f8375008e26a42a5921d07360e8c8c280ef06d1009e2f1800300be0dd405e86ef004e018c2a596290c7652d2031c05f06ea492a013c003017a216c31d80668033021403180271fbe000c28f80591d92006471d9021012f00f41198c44804f0214013806300b2025c74180e99f6203762888176812f0be4013c02700c7016403180dd012e514440b876f27660214071c8931d15037603183d30b9a000c1f391850b12006402c801f1b4e514440e886b00d308ec307406380d2018c02c85e301ae021453440d7812e514440b88150ede454c04980912a52125c4fa409791260042034c06307a6236a031c0030032178c0318085147a01a4042c00306ea017c1f383690886461403e92cf00fe14fc2b994f90b4901fe1ba805f07ce0da422081c1008e51542c3825680d3018c1e985cd00060f9c8c285890032007ca28881d10d61834384860f103e1e9c40b915306ea017c1b4844100b2178c02383f303ae01fc045848700d200cca5a85392c5213d42a58167023e0494a2a81c92882021417e8aae80ff17341e99451102a178c2b0806f042a48c2037c23b1b3501a600183e7230a075c031801906ea017c1b484410886011c045803300d2515429f86ef01c218ec52440698bc6000c20e9441010a04740348aae80c7000c1f3918500fa006400f9451102e454ca9483751352152ca2a921d07461b7c36787bb00be0da42218059008e018c2fd81d700660214034c2f701ae0bfa033cdb1247e3802031c375243a0e8ca2a805f07ce0da42209185008e091c0198295144d01660598002806b09dc7f2401f8a22007a013c0030032372200fc51f1bc500661ba805f07ce0da422089712af62b62008c51f0a2239ea007c3bf088e0a340844003803201a4031809b0006009c00780670022005400f401180ce0044007806900c60f5402c94132916057401a940121d23c6a00fc3bb19be522c0ae801e80d3000c68b806307aa14441fb881700d20046313801080d31fd40338003087a346a008c0030022347a031c0030b8200540018059004e01fa016c5190a1a3b0a008c00f00c60044a45806900cd0046033800f00c600440a8802d0476173419793af20324ee440b881508d2002c3dd90c704422a2c1528167025d00b6001806f19dd0046008806f012e019c00180dd005a34a206ec0670006050204bc0030c0a009c1978cf3030233f2037c0af00c501a6001875880cf000c0138d1c80c700540018011004e0fcc02c8d71022206c403140278006005468986230006347c02c8027001e17f49d74027800601a400880590c46019c05780270d3501a6001801100b2003c033851f07a601a41fb88170fea01bc01a81df1a2e342435b8cee80df000c008805900ce147c07f83e707e6188c19f8343068a152c31a85390c620e34a378aa7142a2bc454181a903ba) (q (ReplayFast.packedGroup 6 0x4d7c031854b0af628a42e7822d0c5609b407681450a3217d460e8ab114f21b7410840ed891e02347f693bb0a2e2f5460e40e9815a00b40088003001a03a41558f1b007a08cc330862b1ee503a60568019022200b40068623002a40440f640ad8022035c016800304a6003400c80ad01da0aac9af802b00c63f6c2a585cf045a03a42f740ed815a00547a38003002a00445548f4a815b006401683d50022000c0068623015a0aac07740ad805a0034311801520220064088801107aa02b42e78015000603a42f7854b111e402c03fc51f02ed0046016800304a602cc07b837500be031c03f80ed091e042c96780630a96173c11685ef10c2207400883fe81db01fc001800d01ee0dd402f80c701ae00b412980b301da4b3c01580631cf6152c2e7822d0bde218440e91aa80ff000c07b837500be00b412983d502164b3c03f848f00c6152c2e7822d0bde2164431886123622074aca809307f6001c248932680ff00b411685cf000603dc02f8375001a031c08592cf01ae094c015811901d217bc2a5806380fe018a08cc003001a094c06b80f706ea017c063810b259e00ac781411582d655e2015c05f06ea46fc07383e9230a167c0e083bf231626ac0808abb00565232085c02d0006031c08585cf045a4ef43328ef8821703dc001800d0c4616ac034802d0b9e4ef478b40f781c2000c059870c81d30f544318861236220749e9809303420fea070c0e1003200b400a83d527e2205c8a985cf045a17bc3bb854b198e2eec9ea40e1805a0034311801520220f540708c2e81af035c001802d016603a41168665018e1bfc73b40e981ae000c01683d5018e048407494c71df503a6116802c81af035c0848003001a0aac05980e901ee3b12084c00d00060aac02f837504a6188c03480c701d64b3a07bc0e9001a035c001805f06ea094c06380f7259e03ac1558f6081ef000c0068623005a035c15580c701d20f54077c0691e363f6c9d9876f102e57cc315909c81d3000c00680d700be0dd40168253016603a407680c7259e03ac73d80ef1d3643040df40ef8166441c315872a81db000c00682ab005a02cc311806918be3a2a074c00d01ae000c02f8375055600b41298623018e03a407692cf01d63ca2076c06918be3fe2074c00301ae017c1ba800d005a031c07492cf046a094c07583d5011a0c143bb40eb80be0dd48df80e707d246142cf81c1077e0ecc447918b135604041268abb21fa09bc8a585df0e2a103427a84af0d9903a6016823507aa000c00682ab0c4601a460c8c5f1f51035e00a8003016639740168019022253dc00a81bf1e4902b60018381064e3c6a016c00d0006188c05e8dc7001a189c0168097800602f46e2402d8006003405e80970032007c059802d002a36941ba805f237e4d7c21a80f107fe206441284650d3e0c2a016c3d507e6003404b8003017a006400f802d07f62064412881700be0dd48df935f01e210d405680d708c61074127849281af0c744bf40ad8006003405e80970032007c0598e371b4e378c34294f506ea017c8df935f103210d4078882508ca1a7c0c340978006094c0068047077e025c8c5802d06ea017c1d989ab07d24d7c8df8bc7018e1094459931f053a00ac0f54097801a188c001802d005f0aac034402d800602f4348400d805a003405686e6801b00b400680030032005406b80eb000600b40598e69003200b40178f0b1eea3c7c28f8096805f00340018047005a00bca098dc881af000c023800d005e504c0168019002a16ac06b80e31e9d00be00180bd002a0064016800d000600bc07480eb9552038c83840e9805a000c0598dc91cd200b4798801907aa00b4785835f1e3d00be00c802d002a000c059800d0b56035c07181111d7241cc712802f2079038e1df89ab29b24d7c2b6806681af16ac0168003001a01a48398e2516c2404a016c015000600b4056800d01ae2fd418340d7805a02b406b40e1807a3c4a06bc0030c66147c00180bd016636f478981771cb902b6001800d077e01bea6c856913564ae4063935f00cf0dd402380ad00ce22cc07382710b4a048a033c05f1aee0da493d83ab00cd00b60168f4d005a000c05e8dbd000602cc4498e5c805b000c00683bf008e0dd402f89ab29b202f4063802d00de000c05983d31552035c7408faf02e637a206bc003077e2aa4a6c854b0166035c91088931ce9035e2e6800315520efca6c854b016636746ed8ccf00062aa4076402d800600341df89ab29b2031c1ba805f008e00b4037c069259e02b4037959b03d502b6a379341058901be03783ab07ce43f4162948d01c101be02f836928de52344594069877e536494c86d518cd00b6006802d0a3e000c55480b307a601b40348e6702e619d2034c003077e53642a5822d135100b6001800d017a371c28f8003077e2aa4a6c854b1352089c6db400d80b20034394802d0006031c00681110e1a000c05e83d301c61a4201ac23b089900b600686e6804f02f4001400d800602cc01a86e5003200340568069004e3f7473d8fdf250e01ba013c069015a000c05980350dca035c943802d004e4254810850d02ed00b600180b30dca01b4016867b03f258b2013c003250e009c0b9901c81af01a40568003016600d43728019001a424c2028ec702ea0fec630812a815b00d400180b30032003403480e9015a) (ReplayFast.packedGroup 6 0x15aca7a801d002a00b401285e31222003440a90c717e208ec545883502ce05ac0ba82291dce3cec0138f22805f009400a802d00060034a6e8635198e07349f88817103a20543dd886b218e3d0c2e9823b1516034c110816702d63cec15280811dcd007600e93af102a431c017854b00fe53aa017c01d004a4ebc40a90c7102e1eec0168003017a0f54a6e8cc7039a174c11d80b115160884234816702d60a940998db2804b00bc012803f00320f549e49581005a000c00a8045005e009401f94eb0a9607bc0ea83d527921074a8d8135275e205c00c811100be178c48883f3078a010c39786f70de214dcac292190c89010e00c81110006017c1f382d908f600541e2802d005e009401f94eb0e5e152ca5d8554806b03c408a401f8c46007a016c035008600fc1ea807d274a00b400a8623010a013c8104085808600b401a807d07aa013c01f80150c46147c43494ff148a10742a581350286573c7fe40438006005405e85eb005b00d4021804f0059010e03e8043010a0f5401a803f274a3c5a042c043006a000c05e807d07aa37dc9b68815218e4f2c03fc0010e8d010e01a802d009e00d4016803f00fa0f5404d807f0a3e311452280a9002a1cbc36786fd008501fe31a8014805b00543188035005a546404b402d805a000a01ac01500fa188c0068035200e003400a8623000602f403f8e16806b00d400e407d805e01f4027807d005e026c1308019005e01f401f83d52b124f2420e8085247a3ea2042c0150c463ec478d951b026a00fca75854b0e5e18d4ae786cf016a07a47d1407d803200bc1ea80150c4600347e281731f49013e01f83d501360c5c05440439e1e0b6c201403587aa05cc0068f10805f006400180bd1b6900b605e8db6802b000c01680b307760052013c1550669005601380151b8d00b600a800d1e7d00560018015260e01640068e5b002a026c1dd8015004a08b42e7851f07aa0034a7a9157102e205400280010ede1eec08790c7043e027ca4780931dce0a940b38f39026a4412012c00d00323bf200fc00d1e81005600180bd000602cc0128015005a007c6cc802f00061a441558dc8805f05d428692cb00a218eca2888151052207443585cd0e3a000c348837b2c12183430f84e2805b00646da4025804e006400a8dc31b8a000c00e80b31b6a1aec6cc401f802a370a00ec027005900560138025005a006400e8035002a007c001804501661a441f382ab1596259c32f843501e205c200ac015000602cc6d38e1d07ce0aac1bd8e3b28ca162411d95a6804b00b400c801d005e007c021800301660094155865f28b60fda012c0150049010e00a80031c3a37dc15594e91c7500be0168019003a37ec00f8043005e11f4a10402f800602cc0069641084600ba021ce37073a37da012c0252a2a37ca01ac02d000602cc00e8ab91b8a00be2ab83410fee20641fc83ff07aa461a012c3cf0e31007600180bd000602cc6cc801d00061a441558dc507aa0064017801d005a000c348805f1b6a0fb416c807d08f6155ca0083f90002205c40a91530fea431c1a0936f013e10740b387f1004a36cc0aa87c30b160cd4af584c127f614fc068402f800602cc00e8019005e00d41558dfb0086000c059800d009e367cb20851f0739013e1ea815929fd010e6ed8d9d0082540a01ac02f0e4e044400180b321ce1fdc40c801529ea3692017c003016600346f8802f1b460aac1ea8ddf259a384a00ec003003a00d40219412806b372400e80350006011400c869107ce013c4b3837b1596519422181010b762932027c003016600b46e28d9904764d7201ac019001a000c03680a5003200d404283e701b2000c1bd94650b1202cc0068ddf1b46514440e886b0476555201ac003016600d46e295191b6d00d60068df11b4600d4709401d800602f46e48019015a000c02780d7008a0f9c06e837b1596259ca32844302020a742dd801c81bb37142ab8db90456447a06bc003016600346ef8da328a2205400690370476035a027c00300320034036804f014b37ac70b8299014a37fa027c019009e0366a748db6809f00346ef8df11c06013ca288231102e454cad4863b1c31013e0068ddf1be24cec0278e02815b000c05e800301661ba400a8da51c0a08ac05640d7a18e43ccaac940c815b08ec2e693af0cf24ee2042c113005f0034358402d801a36ea008c3f1031a0cf45a1400d801a188c06b80110006003431180ad05563dbc00180ad06ea017c1f9802d259e0034017848f04a60aac031857b145218ac13680850022188c3e68f76810b00640068011066d00b601780d9001a188c016801107aa021206cc00d003200b401780110c4603747d7402f801a004431180ad1ec6000c017935f0032094c006802b021100be00880030166003431180d91d8e00540178eb681b30064008802d011a00343118003015a0aac0348fdd203e00f4a7a88170ede036404840d78022116400140ad801a188c3538011801a189c001802d015a035c063801101660be473f40d781ae038400180ad0022094c059800d018e03a4155935f00563b12074c003002202b407080b30e0a2aa400a8eb481c302b4008802d000602cc006862301ee0aac03480c71e363b1473f803d028a12243158ed8815b0044016800307e6094c006862300da0f54056848f01d2076407082ab018e)))) (q (q (ReplayFast.packedGroup 6 0x49c07c803b02e900be01780c5035d00be06280bd00920f1c95f8153026a522c0e883e1010e066c03e83e7005e11ec0c981270b960274020822b032901f601f91db02bd01260cd83c7257e03fc024860507164cbc9398ad90a9612c4079858d03e62c142308a18805301f4014807f818a0212014c0c507c202f403f803f007202040a980290e0e059c80740818072403c0b5812680ff01fc1f080bd01b20414069407f817a012c0629413016200fc0d7805303a243943b287bb086101f609c80bd1cae01f42c08e8f018a020403f838d040e2a1203ec0c51cae02f403f80f900fa012ca0981d104620204103855900f2594c3b24139817a04e2082c23b020904e60628139016206bc0b286b9007d05d60b592608273012ca0981d1016206540d78231247e1ef43d585591f0e00fa082c053086e52ba006c00d1b81036e1f1836b274e005c06140598476436c4744015a62246f2006c0430032003431b80151b31007629081fe802b032402c8015205e0074669401580b20054064860501b6041400ec053003a431c9988dc2820b032466940db87c60dc481d804d0062030c2b68411088e0a0c2d28b1c80b318f4064801501b6016402983e101aa007202cc0c9002a036c29283e307c233a46738cdd0b9a08ec082877b10ce028c308816700b104162ab91530fea04e4ac940db8a4a066c1b8902f009a03fc31f8c03020a339c3e68cec802b005481780c9034e036c66f81751c3d036e9ff80db15263844a5787792629036e1f080db19c9069e00a80c9205e4ffc00e8d531b7900763b18cd3295e36ea00ac01d002905d62f48e0c802b03240cd80ff002a041611d80f913f10076064810502ea08ec9ff83e101421df4401801d1b7905d60e38e20802b33a466f801519cd041606483890a4a08ec1f293ff07c202843be8803020a10d4a118dbc820b11ec0cd84ef09e21c240ba93bf020a24bc4988457114105d62e5947082730d04367956081b705d4475823b050d003600c804303f218dc00640d5a18e08ec050404182720352006c00d1b3e36b466880f90336010431e8daa808333442db82071b4a01041de8da280830dc407f89ea801b18f4020800d0336334c07c820106e203fc6db80392bca38fc10389ea8083003431e93ff0082069c07c803900e657943b187ff01b5069e9ff8cdf0c7e07ea020c4211be50036006863d034e07f4020820183fa00e495887650fea371c8738dba808333a466e8041044e264a0fecf1b19b237c46fe8c8521e1069e29283710c7e066c07f81fd033603fc66980f90072285450681a7164107f666c8e0101f202e2006c63d001907ee6738ce919da48b42ac869f03f500366de800d27fe354c3b18b5d19d24394723400d9e3637cc0068dfc83f7201c3ad85b483f3032400c41f38b6a4ea4a3f41ed80ba29fa0bdc0cb0031000e001817a83cb000c0f241eb800647820f4c00309a5079e00185bc83c7000c51d41df80063dea0eec0031961076e0018cac83b3000c84641d58006422a0e9c003185107460018f268397000c71841c9800638ba0e1c003191907060018fd6837f000c65441bd800632220ddc0031bc106de0018e32835f000c7ab41ad800632d20d4c003195d069600190888347000c6bc41a18006417a0cfc00321050666001908e832f000c7ea419580063d620c3c0031c510616001907a8307000c83c4181800641fa0bec00320ed05e60018e2a82ef000c7e84171800641220b6c003208d05960018f3682c7000c5fd415f80063d520adc0031eb505660018f5c82af000c5fe415180062fda0a6c00321090506001907c8263000c848412f80063e5a095c0031f9d049e0018eea824b000c7cc412380063e0a090c0031f29047e0018f92823b000c7cd411b8006349a08cc0031f1d044e00190808223000c7e9410b80063292084c00320c103de001905a81e7000c7a240ef80064022076c00320b903a60018e1a81cb000c82c40e18006323a06ec00320c50366001900081af000c80b40d380063532068c0031f4d02d600190148163000c78a40ad800637d2052c0032035027e0018e0e812f000c71640858006397a040c0031d7901fe0018cfa80fb000c75f404f8b9a0f8411d822b0552087405040438086013c0628db480b31c248d2404f8196010e00f80c1003100fe0018d14805f0f9c23d83b6805b1924333402580063d4a00fc0031e010076a3f92b31b5100660018dbe802b489c6cc400da44e33442db8d9e8007016400180150c460074734400387a6007400180b30032003400f80248033005400c800d0006007405983d30a3e009401f872f148a1bf48a74025800602cc00e80bd1b31007e91e8e608033000c00e80b300323952006c0030166003472d801d804a007400a8623005a007c3ed8f65005a007ca7a8817004a007400a862301e500b600e80150c460064785401f802a007400f4025800602f40124027888214da012c0150bd60076017801d004e00fc00a802d000600940cd93af29d61f6ca8d881d0a9604d443594dd198e332c0e686351ece034c1788f5e805f009c00e809b0152007401f8015004a4ebca8d872f102e205436786f101ca431c387819f1515009e012801d004e013c1ea8043047600ba027c19b001a3e72021d4f5004900be40b88150ede431c8d0808e804f00940168015005e) (ReplayFast.packedGroup 6 0x293414e834b0af6113c424400382ca00740018031008200b40318048805b007401880410006012400193950eda4314023802d005d012607990c9024d00be000802f024900c6001801d0082013c031803d009208b4048876d0ee2431c018815501e60cc402e883302ce1c1c0678757039e02c2024c041000607440ef80490129018e0348024809f0104001939500931dd443080b10d8e06ba020c627007b00040ad403981e24d7a01ac145091e0fb4a4786e10eda059c3ff889d28464c2c29c403382d60b4c3d081148063431c01c824901c900be0b580010a2a071416981090f4200d49af402d8186017c8c2859f03ae319c1d18033019e577c0918c5f025d009e0a185152c7607c418d401d832a00fc0409160801b29f48fa83828003026c006801d27de0004013802d1a21009e00e863702520004017802d003a009c03780ff03fa0a4c6b883710c7e02fc6ca4027805a009c000800d003a40bc02786371b1900b604d8129001a0234017800101f200dc06692b10eca1dbc07f803707c2023c0d58202804f0034017802d01f20f840e3401d801a000404681290ba90016290851503010006036802d0192026c006801d005e000401380050b5618c40244027a57200f40ca401d80020074006802f2552059200ec0010252007401881ae803b123c12980450c0a0dd49af80630ada019ca7d835124f60e6c8c240058002003401e802e8003003400080050b56026c318806f009100161f092b9155200140c24001801a026c000811b000200340178129013601bc020801d047618d426585390302148407e401d81360034037804104a604a414980f302ca18d4265807f03a21bf41bb877b1046009c006802f026e0f840ac812704760b2c051841d033a0072013c6fd078a0ab489d854b083a331cae885a704be12f40ab92ad004e106a03fcc310019000600681290c0a00040c1810b01c60c1c11d80ed034a432c9e8822d2c3e1dea000c00d07c201fc11d946901ca4a1c000818480ff04a430280e300de08eca3481a101c20c1a037c00d009f0f84002c23b00034f4411680050002037a024c0a902e101061dd8170807b08ec9e8822d000a0a6ca47403981ca571c0be402d807218f401c802d0bc900e6016800d00720104069803d27a218c40d14041801a026c058813925720654006803d27a100e60b98f1a805b00b40068039019234441a68d0c807300340b2834d016100b601c8637005900e601680310c0a00fc1e0806e80630a4c079402d805a003404d83bb1e7e2d64788402d8b56003401781290c0a01ac01c80410a7a0f8c1b8803101fe01fc024802d002e02841b540498b5618fc04e85210d3e02d45164041807200340648293009d00e62d5800d0252181401c8047008201a41ba80c3230a4d7ca7d927b0091030e1cd83ab25310106020800c8143181431f809d0a421a7c050402d86e20ee4061802d06a502d687a912d283502865258a2c813b36545ac8d5880ff01fc5ac81fc809f35c45ac8d4a80931694324835480830274058403983462d64069402f8072003404d812902ea00bc01c812911363bf201cc0d9040240bc0948039252e0dc478382931dfd00e6006802f025200dc1f0823b27a2479c659402f840204a40648d0a801b00340208039018a02840d3804f0c62012404d802f00490286020800d018a00e40d3804f01aa14544df841d0af245b409a804b00a60f8405a8b8303a207bc0e685d3047602843bd877f10621eec8d784a504360b7486940d5801a013c020809b01aa18c401440d582da003201cc1a7009e00340628053016200e495883e101aa1d8a027c191018a0802020c00d018a069c100804f0082012664d81648083069c100804f001a01b404d802500920102027c00d018a013c0ca40598dbe051c28a803925621d9441885f30f1a1292027c1a7040203e4006806d025203fc027848f0a2a02d45c181d10dbe08ac02c40b587c203e428a813b024d01664f9814b13ed013e0d383c300b24afc02781530049013e027948b0049013e02981d1009e049a02cc1a700a6026c0208059016900360d381910032026c006851501f201b4094820581fe080a0c8c1291b6904ee09d81908407101cabf42018252007a0d3c1a70192031466941a7807e02f400c416d818a0092094c0cb0136066c0218129018e069a094c19b00860234094816c83ff013432d417387c205ca0fed1e71a3907ee1eb932c827b04f431040db86e2036a0fcc427157507ce02682bc83db18042aa41a78152226c01f416d81960592094c0cb00d605ec06c816d018e069c09441c7847632ca0d3c57907c200fc01b823b0ba649e413d877b0f0208a43b7886b03a22f3c31a812702b21644909815e825300940ab812882db05ec0ca80c70b9a0f8401f81e5006e563a02cc3e100b1046e054816c81b3036408d417581523bf209cc0a902c9046e08d80430272032c2008d0a8273100401f411b9df2032c05841058776059204ec09d0466065206cc0c70192007a04ec19501e615640f64095846a0252020c043001a00a405e8041017a03141f08165020a00fa040c0f9007d0106062804080ff03e4686404180964a3c025941303a218c41f080b1032a08c42e6823b29121efc3c080410142014c08d4029805201fc062802f817a00bc024c3c7257e054c1f08165007e)) (q (ReplayFast.packedGroup 6 0x26403380e127de030a03ec0ed0151015602a8057810a00fa02ac06700da18b403e400b845a00dc8f691d90016015c02a8209279e086c18480c6810b0324033407f810a022c567807e80fb019c03e809d818a030a03ec07d01fa010a03ec07d013a019c0808093007e037c07680bf006e041406040df8c6e019a03ec09d00ce03b403e80bf8c6e02fa03ec0670202027403e83710c6e09e203ec5250b5618dc31f80df0f9a01f204ec1070202024c01f803701da0274051810501510276080803f00ce16ac076837101fe18fc06f8109013a1a7c1168aaa821303e411689f0820f21e404c4105965e499c0fa410180ce18f404a40fd81da02a4247804f01da00fc28a80fb81f2081207ac46b0a0d020e0c6835b04d100fe01f80bb010501be24780ed00dd03ce07692a9015103b606580b700cd03ae05d804e81d34e141c940e787d6325c86b40e3815e0382014c08d005103860628066810f142429080868137030c014809a81bf44b4a5c92f681b74ad45f2402783f20efc2ee802681b307cc1f8918b011210940fc83490cfa117a06acc9701c1034e0448618819f050c0a38186800300043c740cd8002041a063c0010f89030e0008d988183000475b40bf80023a0205ec0011cd502d60008e62815b000472940a980023952051c0011cb902860008e56813b0004742409b80023b1204cc0011cb502560008e6481270004734409180023aca045c0011d99021e0008ed2810b000475a4083800233ba03fc0011cfd01f60008edc809f0004027406f83c60062034c01f003204dc093406780020212031c12500ee046202fc19500bb03cc311807702b5016e0d8810880b305dc0d8814c80a70004733404380023982014c0290085013e0428035806a0092025c1d900ee068201ac0af006901260dd81c90362072a022c1950362056a01ac0b7006a0064059803f0166011404081450a2a433c9cb4045816e007a01ac031006a00cc01ec1cb00ee03a201ac0b3021900ce01b93970ee24e4c0794031853e0702016c177029a4bf407b40218452088c056401381e62a1c0d7400d8b9e00c2000c02d007a188c00040038db21b7c0c040018006030400040038002032c0ca8627003218ac0198037000600d40124003835e18ac01980010006008400c8037001a07940ac80b10d3e173c00991810db20742009c04d18060fb423d8529231a0efc035805b18f210941da80130e221cd41a4845a80831b7c11a809522f61dcc1cb90eb060500860168021032900e62cc80da804300040658020805f173c11691808057173c1168c008043057c010802f006600dc015803582b2079436b8c1480571c8c010846b005e00cc1ef8001006e066c0b1815103ca4584aca827b01f603d43b682372166245499340218002032c012802f000201ac001802b0b560084063803f02c605440af80f307be271c40088090ede1dac3c18a8e805700cc01a815f07be049c015941e806b00dc0368003077e0004035808b0902053c0d78157001a02c40f285cf23024d3c367854b098613149c783e9095900ce01f80c7000100be0bd80008007000c016c0cb0001000e00c809b0209000600080031e16000c316801e8057043c3bd4027811612041db4003800618dc01e86230007000c01380c50079000e01380030055009e013802d005e031405e8039032a00d40e881eb024e00fc0b5803280730f1c0a992bf016206540a990e90caa074201ac15d291643a4058403380a652bc6c58764806308ac36c9544805b00bc05e8031005e0594013804b28260744016803303d601f2016c0270096504c0e8808101fe01ac1e38087013611ec1f684e1006606540c982bb18f214b4313862b1806481425e802d02d60aa450589e5140a11442738a06805b047409786d9005900ce025928e80630314017c0030c5a0062013c003004e00bc05e80030032000c01380c9005f00bc0b68dc0805f00bc64d80c5007d00be64d8cd2805b1a7c5184027804e02f401380c900060062013c027032a031401380031b8d009e01380030c5a0314015c0011b91009e01e81650056000c01f802500320f0c0258027026a0262013c51501f203fc0138769024d009e04383c309c203e45c1802703a21b7c05881ff045627da015c15f007e476c09a809b22da0332013cb8300b20742001c09b0776000c064802b004e000c016862d0002364c83980f9006e5794958961b214100b601580271e7e000c013837101fe07f431f862d0002364c85580370a42579450a8525214100ae00180c9004e3d8c0138a111a39009e01380c90005009e015822d004d00ae3168002804f000433f8d1e803b4474049400381360eec0ca8165000600740358027005a00ac09380f303ce020a015c08d0002026c1ba805f26be00bc01891bf01ce04048a4802b03c6047c0b0816b045a28ca015d35f005603aa016c515024e0714019803901e5009e001801d00d6009c016403181c60502017caa90c4e0502016c08b000200940ab815b23160efc24081e70b9e00b407983db00ba2a4c0af8c790626509c21a854b228a0d72016c37500be0fa41b489ab08224c7a013c003003a01ac000815702b6079ca4785cf0eda1dcc39f91af21d6057c2438027006a03ca013c3ed028a1454022837500be46149af8369004e167c07880e7088207440d9810102ce) (q (ReplayFast.packedGroup 6 0x4407680030c4600948dd80070072004407680e30006188c0e5802303a201b40db81bb063e06340bc850f1daa1c2c29b8afa8007001c059803f0072038c0018011013e00ec007809700da06dc01181d10392155c0064011800e000c07180390046074403680b3007e00dc008862301da05940308143011e1dcc8d7801302ce063443c8199036a067a009c0070072008c0e880110c4603b4071800302ca01840a180b3007e00dc04787710ece4b4485a4011800e02dc0038003007205940298039000605940718067007201b40ac80190026006400880148033001c8dd80070052006424083eb078a003c01c804700460744036818d03163b5420681ed059221bc1148aa0803300e403681588027001c01c802303a205fc0c6806d088a14d476a80b3007e004c00c870b04522ad200cc007007205fc0c6806d088a14d401181d102ee0c7c1148a9e802b001c8dd8007007201b401180e3002a02cc01f803703a2012c07a802c8007001c05b8002802705040a686db04520a12001c00700da00e403580b30006009c0158013002e008400c81ac8043117c00340198072007c00380390166000c0138013077e013407480070166009c00780390006004c9c7806d0692004429b80ff010202e2009c00701c600e401181d10042003c059803f0032004c058402b800e009c01c805c804f00a400380030902038c01c8023001e01ac059802701ce007c4df81d1007e00649b080b1035e4c8410387710ece020403c4027800e00a403280170cee00e40358c9707d6015c00180270902008c007806d016614dc07f807b14ea52e4924401781c600e40224003800e00e400186230069005600384fb088a09a40c680148007001c01c802301c601b400184fb01061112001c00701c600e401181d100da02cc01f802b002e000c0c08041036d000e00380b3007e00e4036802303a2038c015801700061c0c18f853915f100ae003803900460744071802b00da02cc01f81c9032e06640c2803700ee023c2358775033e1f940374017805606ec00b812a8057077406781ba8047001c057802300720062012c03d000d008e0038029004a008c01c862307e202cc01f803700d6055c0ca805f02ca00bc1df80271695009600380230072188c059803f00da056401b802500560652011c007011a00e4011817f008a001c01c802302fe01d4008806d0b7d008e003807500460fac05b801100da00e429b93a30091008e003807502aa1c1c01180aa801f001c05b8627001e18c4024c007007200c4059803f002200b40718043159e0122007c00711be001c02d806d0072004429b80e30c4e18c48dd8189088e49dc325865900fa1c040aa800f00ce059203ec06d0072004429b964900fa0efc0b2407d80da00e4008853701c659241e2806680df001c037818d03a246f418f82290db60b9a023c047000d01de01b814914ee141c0cc407581d6001a02dc0390c4e013a021c00700b6010a039c03901c60062036c62b007203b40718635008901560038055034901860dd8879032d015e003827304fe0624650405583620752025c007028201dc072404781aa01dc0d440438096001a020c147002f00dc0204011800e02cc023804300ca00e401a80110c4e0e2a008c007008e010c030806501da00e424380350022112432e864b227e0fbc0c680af0c46008cb1781350266014400b918f0206015c31585390d4a09a438b8ca100aa06ec0db87cd012d015600380350c561a94059803f006e023c02a877102ca1d9c1a8835500e6233c07882a322e9015e00380470072189c01a405590f244ec2118184808f001c05d8007005202bc02b80b307de121c0c6918f020603b405591bb0046005c023838b0266034c02a807506a60d442a08c79056a1782022c007008a007a02bc00700ae19da033c0070092017e43c819480af001c01c8487031a03b4011801700ca0184053962f0266011c02a86270052001c1f7807501a60554243818d22ea09a427c84b108920d5c32e856f0bc1015600381650032014e43c805e808f001c011962f02aa0634243813322ea12d4b2340438cee001a01cc0bb000d00a60448007807203b4054805701f2019c0038043017a14ac03680ed01fe145450a802901320dc40519443013900a6014833f019a10ac51140438a3601b407680fb00cd001e033809d000e03cc01cc0290085001e01480430132001c3118085007e02d4029846b0072028c19883d7138e4c8c4004039816a014c042803f00ce0dc401c809501c2030c01b8047083a565485691f7045a1dd42a5804d0f5a3e1c050404780ce031406180cb00a9001e05a809900ce03f4120828f128a011c1bf83b90052001c04980a300a610e495c85a316020252003c09309fa11ac03380fd051e00a45868683085a10542098241018a030c0038135027e028c05681e1025a20f40b381fa800f019c06280c30b9a0f7407e828f083a494c9848839000e46c4a4a4055807e00dc06d80a8805300a431680668053022c03380550052090407680ff00fa00fc07c863f00ce021c101402981da02a4042803f012603b402a807f0b5603e407f8029018600dc082806701221424101407f810a00fc04980ed00aa123c05f807f013502fe04280ed01fe00fc045806706fa028c07c808b00aa02d421c8acf0186284c4a28ad88117) (ReplayFast.packedGroup 5 0xe02ec0008073011a000c0768009000a01a4318801f0162004c0d74009800e02cc01f80010c4600240768165009e01cc00580ff003e02c407c863115aa0e340d784cb05020562005c00700e60004059803f044a073c4c18631035d00260af8003024e001c05b8014800b00a400380010c46013c1e2806b0166158c4df83d90af2462c032839501cd00060768007004200e40358073002202cc01f80370006003406a80011dc214040bb887900ca059400b8a21254e42d40888167031e00940688c6503d20a242e795950eea1db443087bf218a04f400281d08003001c01c800d004201cc008808d0032000402c800f10f2059401480070072013c1f7847b277e172c059803f01f201cc0088037026e023c3b991af011a06c48dd8167036614840988009014a009431d80548013001c01c804f077e0044039808d0362076c0df80b3007e00dc09b808f0ee21d9c3ba87bf0522002c02a4005a3be2932000c029000e00e403980b3002221e40b2803f006e006409b808f0ee646bc3b887670eea1efc04681b1001a0354010806b01f2001407b81c3037a002407283bf08be12dc07785cb0466073c92c92df0552074410580dd0a4200740dc816702d20c8485a800100a207dc0384009800e00e403980b3006600fa002c007016600fc07c803900e600dc00c8137011e1dcc8d791bb02ce06cc004862b00090026003802900e60044059803f006e006409b808f0ee646bc07c91bb02ce06cc27d803910f2059451083f10eea218400680d500d6023400183bf0012008c015847b096e31e4013807b097e177400d848308a500ae01080390022044c01280d6804f00a41df847b096e31e42e584ba8047004411680728013001c0398137002202cc01f8037011e1dcc8d780f9036613ec3b887670eda43143ba8861007201ac06c91ed0012045c1cb87608033001c014801100e6023401c81b1016600fc00680d5004201ac01b80030242049408c88790c4e05948dd812f02ce0094091804d0046173c116959509f614543ba811f10c211ec63c84ba801b001c01c806b002201cc00180b3007e0d6443c81650032074c770800d2886588408f845f0245006601c801f000e02cc01f8073006e0062010c007016e00e40108015802a007a012c00700e602cc5d7803e802b00540034023800e00e40018ee1016600fc03980f9002202341168069003900860018039024d006609b92f8802b01cc09b80b3007e00dc23a91d702de159a009c007016600fc0398225040e48ec61a401180720652007c007008600c2006c00700c6000e003803901c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36534 : (runProg 6 (evenMask 217) (s36534,get4 s36534 0) p36534).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4503 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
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
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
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
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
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
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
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
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h24 h36 h38 h44 h72 h74 h85 h88 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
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
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s36534 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,Z7523,(R u1 Z3 1)⟩,⟨Z992,Z4984,Z992,Z992⟩,⟨(R u120 Z2043 120),(R (R Z6210 u10 10) u74 74),(R u120 Z2043 120),(R u120 Z2043 120)⟩,⟨(R u120 Z2793 120),Z6958,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R u72 Z180 72),Z3861,Z7808,(R u72 Z180 72)⟩,⟨(R u91 Z1389 91),(R (R Z5353 u36 36) u84 84),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2311 101),Z6554,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2979 121),Z7079,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4292 u84 84),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1554 27),(R Z5763 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2438,Z6744,Z2438,Z2438⟩,⟨Z3206,(R (R Z7194 u10 10) u74 74),Z3206,Z3206⟩⟩,⟨⟨Z753,(R Z4564 u36 36),Z753,Z753⟩,⟨Z1860,Z6059,Z1860,Z1860⟩,⟨Z2590,Z6871,Z2590,Z2590⟩,⟨Z3388,Z7310,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3719,Z7555,(R u65 Z24 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5021,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u44 Z2119 44),Z6254,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u120 Z2887 120),Z7005,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4066 u87 87),Z7846,(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1430 91),(R (R Z5461 u86 86) u96 96),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2351 u38 38),Z6614,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u44 Z3071 44),Z7126,(R u44 Z3071 44),(R u44 Z3071 44)⟩⟩,⟨⟨Z647,(R Z4352 u86 86),Z647,Z647⟩,⟨Z1625,Z5820,Z1625,Z1625⟩,⟨(R u44 Z2454 44),(R (R Z6763 u10 10) u74 74),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3263,(R (R Z7214 u10 10) u74 74),Z3263,Z3263⟩⟩,⟨⟨Z781,Z4624,Z781,Z781⟩,⟨(R u101 Z1892 101),Z6092,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2639,Z6890,Z2639,Z2639⟩,⟨Z3470,Z7395,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3754,Z7733,(R u1 Z45 1)⟩,⟨(R Z1173 u24 24),(R Z5090 u86 86),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2207,Z6311,Z2207,Z2207⟩,⟨(R u120 Z2906 120),Z7028,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),(R Z4148 u96 96),(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1501,(R Z5529 u87 87),Z1501,Z1501⟩,⟨Z2378,Z6669,Z2378,Z2378⟩,⟨(R u121 Z3138 121),Z7151,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z681,(R Z4432 u36 36),Z681,Z681⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5962 u10 10) u74 74),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u121 Z2519 121),Z6790,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u120 Z3292 120),(R (R Z7255 u10 10) u74 74),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u72 Z812 72),Z4676,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u101 Z1937 101),Z6128,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u120 Z2679 120),(R (R Z6911 u10 10) u74 74),(R u120 Z2679 120),(R u120 Z2679 120)⟩,⟨Z3525,Z7449,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3816,Z7774,(R u65 Z125 65)⟩,⟨Z1355,Z5173,Z1355,Z1355⟩,⟨(R u44 Z2242 44),Z6385,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2944 121),(R (R Z7047 u10 10) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4208,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1517,Z5636,Z1517,Z1517⟩,⟨Z2406,Z6723,Z2406,Z2406⟩,⟨Z3180,(R (R Z7173 u10 10) u74 74),Z3180,Z3180⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4516 u36 36) u96 96),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1797,Z6022,Z1797,Z1797⟩,⟨Z2563,Z6837,Z2563,Z2563⟩,⟨Z3341,(R (R Z7279 u10 10) u74 74),Z3341,Z3341⟩⟩,⟨⟨Z901,(R Z4911 u36 36),Z901,Z901⟩,⟨(R u37 Z1974 37),(R (R Z6178 u10 10) u74 74),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2748 u85 85),Z6938,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3595,Z7478,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3651,Z7531,(R u1 Z9 1)⟩,⟨Z1009,Z4995,Z1009,Z1009⟩,⟨(R u120 (R u72 Z2057 72) 120),(R (R Z6220 u10 10) u74 74),(R u120 (R u72 Z2057 72) 120),(R u120 (R u72 Z2057 72) 120)⟩,⟨Z2824,Z6989,Z2824,Z2824⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3868,Z7812,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1393 91),(R (R Z5379 u36 36) u84 84),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2320 101),Z6569,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2998,Z7086,Z2998,Z2998⟩⟩,⟨⟨Z618,(R Z4312 u84 84),Z618,Z618⟩,⟨(R u27 Z1564 27),(R Z5772 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u44 Z2442 44),(R (R Z6748 u10 10) u74 74),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3211,(R (R Z7199 u10 10) u74 74),Z3211,Z3211⟩⟩,⟨⟨Z761,(R Z4578 u36 36),Z761,Z761⟩,⟨(R Z1868 u108 108),Z6067,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2594,Z6876,Z2594,Z2594⟩,⟨Z3441,Z7317,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3737,Z7560,(R u65 Z28 65)⟩,⟨(R u21 Z1103 21),Z5033,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z2164 u108 108),Z6264,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u120 Z2893 120),Z7010,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u72 Z335 72),(R Z4084 u36 36),Z7851,(R u72 Z335 72)⟩,⟨(R u21 Z1455 21),(R (R Z5468 u36 36) u86 86),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2361,Z6621,Z2361,Z2361⟩,⟨(R Z3101 u108 108),Z7133,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z660,(R Z4368 u86 86),Z660,Z660⟩,⟨(R Z1630 u24 24),Z5852,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2465,Z6773,Z2465,Z2465⟩,⟨Z3268,(R (R Z7242 u10 10) u74 74),Z3268,Z3268⟩⟩,⟨⟨Z789,Z4646,Z789,Z789⟩,⟨(R u101 Z1896 101),Z6098,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2646,Z6896,Z2646,Z2646⟩,⟨Z3489,Z7405,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3775,Z7745,(R u65 Z67 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5115,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2220 u108 108),Z6335,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2932 121),Z7032,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4160,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1505,(R (R Z5548 u36 36) u87 87),Z1505,Z1505⟩,⟨Z2382,Z6690,Z2382,Z2382⟩,⟨(R u121 Z3149 121),Z7161,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z691,Z4459,Z691,Z691⟩,⟨Z1752,Z5972,Z1752,Z1752⟩,⟨Z2537,Z6796,Z2537,Z2537⟩,⟨(R u120 Z3301 120),(R (R Z7260 u10 10) u74 74),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R u72 Z821 72),Z4688,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u101 Z1941 101),Z6146,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2697 u84 84),(R (R Z6915 u10 10) u74 74),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3563,Z7453,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,Z7785,(R u65 Z130 65)⟩,⟨(R u27 Z1363 27),Z5180,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2276,Z6392,Z2276,Z2276⟩,⟨(R u57 Z2950 57),(R (R Z7051 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4226,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1525,(R Z5667 u36 36),Z1525,Z1525⟩,⟨Z2418,Z6728,Z2418,Z2418⟩,⟨Z3193,(R (R Z7179 u10 10) u74 74),Z3193,Z3193⟩⟩,⟨⟨Z725,(R Z4528 u96 96),Z725,Z725⟩,⟨Z1813,(R (R Z6034 u10 10) u74 74),Z1813,Z1813⟩,⟨Z2573,Z6844,Z2573,Z2573⟩,⟨Z3355,(R (R Z7283 u10 10) u74 74),Z3355,Z3355⟩⟩,⟨⟨Z929,(R Z4939 u84 84),Z929,Z929⟩,⟨(R u101 Z1996 101),(R (R Z6192 u10 10) u74 74),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2762,Z6943,Z2762,Z2762⟩,⟨Z3614,Z7483,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3668,Z7536,(R u1 Z16 1)⟩,⟨(R Z1015 u24 24),(R Z5012 u36 36),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u121 Z2093 121),(R (R Z6224 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2830 u56 56),Z6996,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3880,Z7817,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1398 27),(R Z5431 u86 86),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2333,Z6589,Z2333,Z2333⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7092,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z631,(R Z4322 u86 86),Z631,Z631⟩,⟨(R u27 Z1571 27),(R Z5778 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u44 Z2446 44),(R (R Z6754 u10 10) u74 74),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3236,(R (R Z7205 u10 10) u74 74),Z3236,Z3236⟩⟩,⟨⟨Z770,(R Z4588 u36 36),Z770,Z770⟩,⟨(R u37 Z1880 37),Z6078,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2616,Z6880,Z2616,Z2616⟩,⟨Z3449,Z7364,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3743,Z7688,(R u65 Z33 65)⟩,⟨Z1113,Z5054,Z1113,Z1113⟩,⟨(R Z2168 u74 74),Z6274,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u120 (R u88 Z2898 88) 120),Z7014,(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩⟩,⟨⟨(R u72 Z383 72),Z4096,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1476,(R Z5491 u86 86),Z1476,Z1476⟩,⟨Z2368,Z6625,Z2368,Z2368⟩,⟨(R u57 Z3106 57),Z7139,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z669,(R Z4394 u87 87),Z669,Z669⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5918,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2482 u108 108),Z6777,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3276,(R (R Z7246 u10 10) u74 74),Z3276,Z3276⟩⟩,⟨⟨(R Z798 u8 8),Z4656,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 Z1901 101),(R (R Z6103 u10 10) u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2656,Z6900,Z2656,Z2656⟩,⟨Z3508,Z7409,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z88,Z3787,Z7757,Z88⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5131,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2226 44),Z6364,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2936 121),Z7036,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z429 u10 10),Z4180,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1509,Z5591,Z1509,Z1509⟩,⟨Z2388,Z6713,Z2388,Z2388⟩,⟨Z3160,Z7165,Z3160,Z3160⟩⟩,⟨⟨Z705,(R Z4472 u96 96),Z705,Z705⟩,⟨Z1760,Z5997,Z1760,Z1760⟩,⟨Z2547,Z6801,Z2547,Z2547⟩,⟨(R Z3313 u96 96),(R (R Z7264 u10 10) u74 74),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4704,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u37 Z1960 37),Z6166,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u37 Z2714 37),Z6926,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3572,Z7463,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3835,Z7792,(R Z162 u8 8)⟩,⟨(R u91 Z1380 91),Z5235,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2287 37),Z6396,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2954 57),Z7064,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z565,Z4250,Z565,Z565⟩,⟨Z1536,(R (R Z5710 u36 36) u96 96),Z1536,Z1536⟩,⟨Z2430,Z6732,Z2430,Z2430⟩,⟨Z3198,(R (R Z7184 u10 10) u74 74),Z3198,Z3198⟩⟩,⟨⟨Z729,(R Z4542 u96 96),Z729,Z729⟩,⟨Z1845,Z6039,Z1845,Z1845⟩,⟨Z2581,Z6853,Z2581,Z2581⟩,⟨Z3375,(R (R Z7288 u10 10) u74 74),Z3375,Z3375⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4956 u36 36) u86 86),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u101 Z2000 101),(R (R Z6196 u10 10) u74 74),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6949,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3620,Z7487,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,Z7542,(R u65 Z20 65)⟩,⟨(R u21 Z1051 21),(R Z5016 u36 36),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u121 Z2106 121),(R (R Z6232 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2840 120),Z7000,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R Z298 u86 86),Z3888,Z7837,(R Z298 u86 86)⟩,⟨(R u27 Z1403 27),(R (R Z5443 u86 86) u96 96),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2342,Z6605,Z2342,Z2342⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7119,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4330 u36 36) u86 86),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1598 91),(R Z5788 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2450,(R (R Z6759 u10 10) u74 74),Z2450,Z2450⟩,⟨Z3258,(R (R Z7210 u10 10) u74 74),Z3258,Z3258⟩⟩,⟨⟨Z776,Z4612,Z776,Z776⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6086,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2626,(R (R Z6884 u10 10) u74 74),Z2626,Z2626⟩,⟨Z3463,Z7375,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3749,Z7695,(R u1 Z38 1)⟩,⟨(R u21 Z1162 21),(R Z5082 u84 84),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u44 Z2175 44),Z6286,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u120 Z2902 120),Z7024,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u72 Z388 72),Z4120,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1496,(R Z5496 u86 86),Z1496,Z1496⟩,⟨Z2374,Z6654,Z2374,Z2374⟩,⟨(R u57 Z3124 57),Z7143,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z674,(R Z4412 u87 87),Z674,Z674⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5954,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2487 u108 108),Z6784,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨(R Z3285 u56 56),(R (R Z7251 u10 10) u74 74),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R Z803 u8 8),Z4668,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 Z1932 101),Z6112,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z6906 u10 10) u74 74),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3517,Z7442,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,Z7770,(R u1 Z92 1)⟩,⟨(R Z1330 u10 10),(R Z5150 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2233 44),Z6370,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2940 121),(R (R Z7042 u10 10) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z512,(R Z4196 u86 86),Z512,Z512⟩,⟨Z1513,(R Z5605 u96 96),Z1513,Z1513⟩,⟨Z2395,Z6717,Z2395,Z2395⟩,⟨Z3173,Z7169,Z3173,Z3173⟩⟩,⟨⟨Z712,Z4503,Z712,Z712⟩,⟨Z1765,Z6014,Z1765,Z1765⟩,⟨Z2554,Z6805,Z2554,Z2554⟩,⟨Z3322,(R (R Z7269 u10 10) u74 74),Z3322,Z3322⟩⟩,⟨⟨Z883,Z4726,Z883,Z883⟩,⟨(R u37 Z1970 37),(R (R Z6173 u10 10) u74 74),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2732 101),Z6931,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3579,Z7474,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3841,Z7804,(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1384 91),(R (R Z5320 u84 84) u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2299,Z6534,Z2299,Z2299⟩,⟨(R u121 Z2975 121),Z7072,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4272 u84 84) u96 96),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1549 u96 96),(R Z5736 u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z2434,Z6739,Z2434,Z2434⟩,⟨Z3202,(R (R Z7188 u10 10) u74 74),Z3202,Z3202⟩⟩,⟨⟨Z739,(R Z4552 u96 96),Z739,Z739⟩,⟨Z1851,Z6046,Z1851,Z1851⟩,⟨Z2586,Z6860,Z2586,Z2586⟩,⟨Z3382,(R (R Z7292 u10 10) u74 74),Z3382,Z3382⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4969 u36 36) u87 87),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6202 u10 10) u74 74),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2781 120),Z6954,(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3637,Z7516,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,Z7525,(R u1 Z5 1)⟩,⟨Z999,(R Z4992 u36 36),Z999,Z999⟩,⟨(R u72 Z2046 72),(R (R Z6214 u10 10) u74 74),(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R Z2804 u86 86),Z6982,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u72 Z185 72),Z3862,Z7809,(R u72 Z185 72)⟩,⟨(R u91 Z1390 91),(R (R Z5375 u36 36) u84 84),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2313 101),Z6556,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2980 121),Z7080,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4302 u84 84),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u27 Z1558 27),(R Z5767 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2439,Z6745,Z2439,Z2439⟩,⟨Z3208,(R (R Z7196 u10 10) u74 74),Z3208,Z3208⟩⟩,⟨⟨Z754,(R Z4566 u36 36),Z754,Z754⟩,⟨(R Z1865 u108 108),Z6062,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2591,Z6872,Z2591,Z2591⟩,⟨Z3390,Z7312,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3726,Z7557,(R u65 Z25 65)⟩,⟨(R u21 Z1100 21),Z5022,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u44 Z2128 44),Z6258,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u120 (R u88 Z2889 88) 120),Z7006,(R u120 (R u88 Z2889 88) 120),(R u120 (R u88 Z2889 88) 120)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4067 u87 87),Z7848,(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1446 u84 84) u96 96),(R (R Z5462 u86 86) u96 96),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R Z2353 u38 38),Z6615,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3074,Z7128,Z3074,Z3074⟩⟩,⟨⟨Z650,(R Z4358 u86 86),Z650,Z650⟩,⟨(R Z1627 u24 24),Z5829,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2455,Z6765,Z2455,Z2455⟩,⟨Z3264,(R (R Z7238 u10 10) u74 74),Z3264,Z3264⟩⟩,⟨⟨Z783,Z4626,Z783,Z783⟩,⟨(R u101 Z1893 101),Z6093,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2641,Z6891,Z2641,Z2641⟩,⟨Z3471,Z7400,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,Z7737,(R u65 Z62 65)⟩,⟨Z1254,(R (R Z5091 u86 86) u96 96),Z1254,Z1254⟩,⟨Z2214,Z6317,Z2214,Z2214⟩,⟨(R u57 Z2929 57),Z7029,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u72 Z394 72),(R Z4150 u36 36),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1502,(R (R (R Z5532 u36 36) u87 87) u96 96),Z1502,Z1502⟩,⟨Z2379,Z6674,Z2379,Z2379⟩,⟨(R u121 Z3142 121),Z7158,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z685,Z4444,Z685,Z685⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5963 u10 10) u74 74),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u121 Z2523 121),Z6791,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3293,(R (R Z7256 u10 10) u74 74),Z3293,Z3293⟩⟩,⟨⟨(R u72 Z814 72),Z4682,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u101 Z1938 101),Z6130,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u120 Z2684 120),(R (R Z6912 u10 10) u74 74),(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3536,Z7450,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,Z7775,(R u65 Z126 65)⟩,⟨(R Z1356 u74 74),Z5176,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6386,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2945 121),(R (R Z7048 u10 10) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4212 u96 96),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1518,(R Z5656 u96 96),Z1518,Z1518⟩,⟨Z2407,Z6725,Z2407,Z2407⟩,⟨Z3181,(R (R Z7174 u10 10) u74 74),Z3181,Z3181⟩⟩,⟨⟨(R Z720 u74 74),(R Z4520 u96 96),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1799,Z6030,Z1799,Z1799⟩,⟨Z2565,Z6840,Z2565,Z2565⟩,⟨Z3351,(R (R Z7280 u10 10) u74 74),Z3351,Z3351⟩⟩,⟨⟨Z906,Z4914,Z906,Z906⟩,⟨(R u101 Z1985 101),(R (R Z6180 u10 10) u74 74),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2753,Z6940,Z2753,Z2753⟩,⟨Z3599,Z7480,Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3661,Z7533,(R u1 Z10 1)⟩,⟨(R Z1010 u24 24),Z4999,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u57 Z2070 57),(R (R Z6221 u10 10) u74 74),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2826,Z6990,Z2826,Z2826⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3873,Z7813,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1394,(R (R Z5381 u36 36) u84 84),Z1394,Z1394⟩,⟨(R u101 Z2322 101),Z6570,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7089,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z621,(R (R Z4316 u86 86) u87 87),Z621,Z621⟩,⟨(R u27 Z1565 27),(R Z5773 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2443,(R (R Z6749 u10 10) u74 74),Z2443,Z2443⟩,⟨Z3219,(R (R Z7200 u10 10) u74 74),Z3219,Z3219⟩⟩,⟨⟨Z764,(R Z4580 u36 36),Z764,Z764⟩,⟨(R Z1869 u108 108),Z6068,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2597,Z6877,Z2597,Z2597⟩,⟨Z3443,Z7343,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3738,Z7564,(R u65 Z29 65)⟩,⟨(R u21 Z1104 21),Z5037,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z2165 u74 74) u108 108),Z6269,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R u120 (R u88 Z2894 88) 120),Z7011,(R u120 (R u88 Z2894 88) 120),(R u120 (R u88 Z2894 88) 120)⟩⟩,⟨⟨(R Z352 u87 87),Z4088,Z7852,(R Z352 u87 87)⟩,⟨(R u21 Z1461 21),(R (R Z5470 u36 36) u86 86),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2362,Z6622,Z2362,Z2362⟩,⟨(R Z3102 u108 108),Z7134,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z665,(R (R Z4380 u87 87) u96 96),Z665,Z665⟩,⟨(R Z1631 u24 24),Z5874,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2469,Z6774,Z2469,Z2469⟩,⟨Z3270,(R (R Z7243 u10 10) u74 74),Z3270,Z3270⟩⟩,⟨⟨Z790,Z4650,Z790,Z790⟩,⟨(R u101 Z1897 101),Z6100,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2647,Z6897,Z2647,Z2647⟩,⟨Z3491,Z7406,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,Z7746,(R u65 Z68 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5116 u96 96),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2221 u108 108),Z6341,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2933 121),Z7033,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z4163,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨Z1506,(R (R Z5550 u36 36) u87 87),Z1506,Z1506⟩,⟨Z2383,Z6693,Z2383,Z2383⟩,⟨(R u121 Z3150 121),Z7162,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z694 u10 10),Z4460,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1753,Z5985,Z1753,Z1753⟩,⟨Z2541,Z6797,Z2541,Z2541⟩,⟨Z3302,(R (R Z7261 u10 10) u74 74),Z3302,Z3302⟩⟩,⟨⟨(R Z826 u96 96),Z4690,(R Z826 u96 96),(R Z826 u96 96)⟩,⟨Z1957,Z6154,Z1957,Z1957⟩,⟨Z2700,(R (R Z6916 u10 10) u74 74),Z2700,Z2700⟩,⟨Z3564,Z7455,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z139,Z3824,Z7788,Z139⟩,⟨(R u27 Z1377 27),Z5184,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2278 37),Z6393,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2951 57),(R (R Z7052 u10 10) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4230,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1526,(R Z5669 u36 36),Z1526,Z1526⟩,⟨Z2421,Z6729,Z2421,Z2421⟩,⟨Z3194,(R (R Z7180 u10 10) u74 74),Z3194,Z3194⟩⟩,⟨⟨Z726,(R Z4530 u96 96),Z726,Z726⟩,⟨Z1814,(R (R Z6035 u10 10) u74 74),Z1814,Z1814⟩,⟨Z2574,Z6845,Z2574,Z2574⟩,⟨Z3359,(R (R Z7284 u10 10) u74 74),Z3359,Z3359⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (R Z4942 u36 36) u84 84),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R u101 Z1997 101),(R (R Z6193 u10 10) u74 74),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2771,Z6944,Z2771,Z2771⟩,⟨Z3615,Z7484,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3670,Z7537,(R u1 Z17 1)⟩,⟨(R u21 Z1043 21),(R Z5013 u36 36),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u121 Z2096 121),(R (R Z6225 u10 10) u74 74),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2833 120),Z6997,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3881,Z7834,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1399 27),(R (R Z5432 u86 86) u96 96),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2335,Z6590,Z2335,Z2335⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7093,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z634,(R Z4324 u86 86),Z634,Z634⟩,⟨(R u27 Z1572 27),(R Z5780 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u44 Z2447 44),(R (R Z6755 u10 10) u74 74),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3245,(R (R Z7206 u10 10) u74 74),Z3245,Z3245⟩⟩,⟨⟨Z771,Z4592,Z771,Z771⟩,⟨(R u37 Z1882 37),Z6079,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2618,Z6881,Z2618,Z2618⟩,⟨Z3451,Z7371,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3745,Z7691,(R u65 Z34 65)⟩,⟨Z1114,(R Z5058 u86 86),Z1114,Z1114⟩,⟨(R (R Z2169 u74 74) u108 108),Z6277,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨(R u120 Z2899 120),Z7015,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4098,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1483,(R Z5492 u86 86),Z1483,Z1483⟩,⟨Z2369,Z6626,Z2369,Z2369⟩,⟨(R u57 Z3111 57),Z7140,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z670,(R Z4395 u87 87),Z670,Z670⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5922,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2483 u108 108),Z6778,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3277,(R (R Z7247 u10 10) u74 74),Z3277,Z3277⟩⟩,⟨⟨(R Z799 u8 8),Z4662,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 Z1902 101),(R (R Z6104 u10 10) u74 74),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2662,(R (R Z6901 u10 10) u74 74),Z2662,Z2662⟩,⟨Z3509,Z7410,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3789,Z7759,(R u1 Z89 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5137,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2227 44),Z6366,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2937 121),(R (R Z7037 u10 10) u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4184,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1510,Z5596,Z1510,Z1510⟩,⟨Z2389,(R (R Z6714 u10 10) u74 74),Z2389,Z2389⟩,⟨Z3167,Z7166,Z3167,Z3167⟩⟩,⟨⟨Z706,Z4488,Z706,Z706⟩,⟨Z1761,Z5998,Z1761,Z1761⟩,⟨Z2548,Z6802,Z2548,Z2548⟩,⟨Z3317,(R (R Z7266 u10 10) u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z859 65),Z4708,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1961 37),(R (R Z6169 u10 10) u74 74),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6928,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3574,Z7464,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3837,Z7794,(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1381 91),(R Z5248 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2290 37),Z6509,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2955 57),Z7065,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z570,Z4252,Z570,Z570⟩,⟨Z1545,(R (R Z5714 u36 36) u96 96),Z1545,Z1545⟩,⟨Z2431,Z6733,Z2431,Z2431⟩,⟨Z3199,(R (R Z7185 u10 10) u74 74),Z3199,Z3199⟩⟩,⟨⟨Z732,(R Z4544 u96 96),Z732,Z732⟩,⟨Z1847,Z6041,Z1847,Z1847⟩,⟨Z2583,Z6854,Z2583,Z2583⟩,⟨Z3376,(R (R Z7289 u10 10) u74 74),Z3376,Z3376⟩⟩,⟨⟨(R Z934 u86 86),(R Z4959 u86 86),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z2011,(R (R Z6198 u10 10) u74 74),Z2011,Z2011⟩,⟨(R Z2778 u38 38),Z6950,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3632,Z7488,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3692,Z7544,(R u65 Z21 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z5018 u36 36),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2112,Z6237,Z2112,Z2112⟩,⟨Z2843,Z7001,Z2843,Z2843⟩⟩,⟨⟨Z300,Z3890,Z7838,Z300⟩,⟨(R u27 Z1404 27),(R Z5452 u86 86),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2345,Z6609,Z2345,Z2345⟩,⟨Z3052,Z7122,Z3052,Z3052⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4332 u36 36) u86 86),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1609,Z5789,Z1609,Z1609⟩,⟨Z2451,(R (R Z6760 u10 10) u74 74),Z2451,Z2451⟩,⟨Z3259,(R (R Z7211 u10 10) u74 74),Z3259,Z3259⟩⟩,⟨⟨Z777,Z4616,Z777,Z777⟩,⟨(R u101 Z1889 101),Z6087,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2627,Z6885,Z2627,Z2627⟩,⟨Z3465,Z7376,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3750,Z7696,(R u1 Z39 1)⟩,⟨(R u21 Z1164 21),(R Z5083 u84 84),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u44 Z2177 44),Z6289,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R u120 (R u88 Z2903 88) 120),Z7025,(R u120 (R u88 Z2903 88) 120),(R u120 (R u88 Z2903 88) 120)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4124,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R Z1498 u85 85),(R Z5506 u86 86),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2375,Z6658,Z2375,Z2375⟩,⟨(R u121 Z3132 121),Z7144,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z675,(R Z4416 u87 87),Z675,Z675⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5956,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2490 57),Z6787,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3289 u56 56),(R (R Z7252 u10 10) u74 74),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z807,Z4670,Z807,Z807⟩,⟨(R u101 Z1933 101),Z6114,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u120 Z2674 120),(R (R Z6907 u10 10) u74 74),(R u120 Z2674 120),(R u120 Z2674 120)⟩,⟨Z3519,Z7445,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3811,Z7771,(R u1 Z99 1)⟩,⟨(R Z1331 u10 10),(R Z5152 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 Z2235 44),Z6372,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2941 121),(R (R Z7043 u10 10) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4198 u87 87),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1514,(R Z5606 u96 96),Z1514,Z1514⟩,⟨Z2398,Z6720,Z2398,Z2398⟩,⟨Z3174,Z7170,Z3174,Z3174⟩⟩,⟨⟨Z713,Z4504,Z713,Z713⟩,⟨(R Z1786 u36 36),Z6016,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2557,Z6830,Z2557,Z2557⟩,⟨Z3326,(R (R Z7270 u10 10) u74 74),Z3326,Z3326⟩⟩,⟨⟨Z894,Z4728,Z894,Z894⟩,⟨(R u37 Z1971 37),(R (R Z6174 u10 10) u74 74),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 Z2734 101),Z6932,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3589,Z7475,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3854,Z7805,(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1385 91),(R (R Z5321 u84 84) u86 86),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2304 101),Z6536,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2976 121),Z7076,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4276 u36 36) u84 84),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5737 u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2435,Z6740,Z2435,Z2435⟩,⟨Z3203,(R (R Z7191 u10 10) u74 74),Z3203,Z3203⟩⟩,⟨⟨Z747,(R Z4556 u36 36),Z747,Z747⟩,⟨Z1854,Z6047,Z1854,Z1854⟩,⟨Z2587,Z6861,Z2587,Z2587⟩,⟨Z3384,Z7293,Z3384,Z3384⟩⟩,⟨⟨(R u27 Z954 27),(R Z4972 u87 87),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6203 u10 10) u74 74),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2784,Z6955,Z2784,Z2784⟩,⟨Z3639,Z7519,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,Z7528,(R u1 Z6 1)⟩,⟨Z1003,Z4993,Z1003,Z1003⟩,⟨(R u120 Z2054 120),(R (R Z6218 u10 10) u74 74),(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨Z2806,Z6983,Z2806,Z2806⟩⟩,⟨⟨(R Z191 u84 84),Z3864,Z7810,(R Z191 u84 84)⟩,⟨(R u91 Z1391 91),(R (R Z5376 u36 36) u84 84),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2316 101),Z6558,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2981 121),Z7081,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4304 u84 84),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1559 27),(R Z5769 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u44 Z2440 44),Z6746,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3209,(R (R Z7197 u10 10) u74 74),Z3209,Z3209⟩⟩,⟨⟨Z759,(R Z4568 u36 36),Z759,Z759⟩,⟨(R Z1866 u108 108),Z6065,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2592,Z6873,Z2592,Z2592⟩,⟨Z3403,Z7315,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3727,Z7558,(R u65 Z26 65)⟩,⟨(R u21 Z1101 21),Z5026,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2148,Z6261,Z2148,Z2148⟩,⟨(R u120 Z2890 120),Z7007,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R Z326 u5 5),Z4072,Z7849,(R Z326 u5 5)⟩,⟨Z1447,(R (R Z5463 u86 86) u96 96),Z1447,Z1447⟩,⟨(R Z2355 u38 38),Z6616,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3099 u108 108),Z7131,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z656,(R Z4360 u86 86),Z656,Z656⟩,⟨(R Z1628 u24 24),Z5850,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2463,Z6768,Z2463,Z2463⟩,⟨Z3265,(R (R Z7239 u10 10) u74 74),Z3265,Z3265⟩⟩,⟨⟨Z784,Z4640,Z784,Z784⟩,⟨(R u101 Z1894 101),Z6094,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2642,Z6892,Z2642,Z2642⟩,⟨Z3472,Z7401,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3757,Z7742,(R u65 Z64 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5103 u87 87),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2217 u108 108),Z6318,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2930 121),Z7030,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z4152 u36 36),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1503,(R (R Z5544 u36 36) u87 87),Z1503,Z1503⟩,⟨Z2380,Z6678,Z2380,Z2380⟩,⟨(R u121 Z3143 121),Z7159,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z686,Z4446,Z686,Z686⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5964 u10 10) u74 74),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u121 Z2525 121),Z6792,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u120 Z3295 120),(R (R Z7257 u10 10) u74 74),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z816,Z4684,Z816,Z816⟩,⟨(R u101 Z1939 101),Z6134,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2685 120),(R (R Z6913 u10 10) u74 74),(R u120 Z2685 120),(R u120 Z2685 120)⟩,⟨Z3539,Z7451,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3818,Z7782,(R u65 Z127 65)⟩,⟨(R Z1357 u74 74),Z5177,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6387,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z2947 57),(R (R Z7049 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4216 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1519,(R Z5661 u96 96),Z1519,Z1519⟩,⟨Z2414,Z6726,Z2414,Z2414⟩,⟨Z3188,(R (R Z7177 u10 10) u74 74),Z3188,Z3188⟩⟩,⟨⟨(R Z723 u74 74),(R Z4524 u96 96),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1811,Z6032,Z1811,Z1811⟩,⟨Z2570,Z6842,Z2570,Z2570⟩,⟨Z3352,(R (R Z7281 u10 10) u74 74),Z3352,Z3352⟩⟩,⟨⟨Z908,Z4925,Z908,Z908⟩,⟨(R u101 Z1986 101),(R (R Z6189 u10 10) u74 74),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2758,Z6941,Z2758,Z2758⟩,⟨Z3603,Z7481,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3663,Z7534,(R u1 Z11 1)⟩,⟨(R Z1011 u24 24),(R (R Z5002 u36 36) u96 96),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u57 Z2076 57),(R (R Z6222 u10 10) u74 74),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2827 u56 56),Z6992,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z247,Z3874,Z7815,Z247⟩,⟨(R u27 Z1395 27),(R Z5402 u84 84),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2325,Z6571,Z2325,Z2325⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7090,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z622,(R Z4318 u86 86),Z622,Z622⟩,⟨(R u27 Z1566 27),(R Z5774 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2444,(R (R Z6750 u10 10) u74 74),Z2444,Z2444⟩,⟨Z3233,(R (R Z7201 u10 10) u74 74),Z3233,Z3233⟩⟩,⟨⟨Z765,(R Z4584 u36 36),Z765,Z765⟩,⟨(R Z1870 u108 108),Z6070,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2600,Z6878,Z2600,Z2600⟩,⟨Z3446,Z7356,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,Z7565,(R u65 Z31 65)⟩,⟨(R u21 Z1105 21),Z5039,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6270,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u120 (R u88 Z2895 88) 120),Z7012,(R u120 (R u88 Z2895 88) 120),(R u120 (R u88 Z2895 88) 120)⟩⟩,⟨⟨(R u72 Z380 72),Z4092,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u21 Z1467 21),(R (R Z5472 u36 36) u86 86),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2366,Z6623,Z2366,Z2366⟩,⟨(R Z3103 u108 108),Z7135,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z666,(R (R Z4384 u36 36) u87 87),Z666,Z666⟩,⟨(R Z1632 u24 24),(R (R Z5886 u10 10) u74 74),(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨Z2476,Z6775,Z2476,Z2476⟩,⟨Z3271,(R (R Z7244 u10 10) u74 74),Z3271,Z3271⟩⟩,⟨⟨Z793,Z4651,Z793,Z793⟩,⟨(R u101 Z1898 101),(R (R Z6101 u10 10) u74 74),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2649,Z6898,Z2649,Z2649⟩,⟨Z3495,Z7407,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3784,Z7755,(R u65 Z71 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5120,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2222,Z6357,Z2222,Z2222⟩,⟨(R u121 Z2934 121),Z7034,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u72 Z401 72),Z4164,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1507,(R Z5569 u87 87),Z1507,Z1507⟩,⟨Z2385,Z6694,Z2385,Z2385⟩,⟨Z3155,Z7163,Z3155,Z3155⟩⟩,⟨⟨Z700,Z4464,Z700,Z700⟩,⟨Z1754,Z5990,Z1754,Z1754⟩,⟨Z2542,Z6798,Z2542,Z2542⟩,⟨(R u120 Z3304 120),(R (R Z7262 u10 10) u74 74),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z830,Z4692,Z830,Z830⟩,⟨Z1958,Z6158,Z1958,Z1958⟩,⟨(R u37 Z2703 37),Z6918,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3566,Z7460,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3830,Z7789,Z141⟩,⟨(R u91 Z1378 91),(R Z5210 u86 86),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2284 37),Z6394,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2952 57),Z7053,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4244,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1532,(R Z5671 u36 36),Z1532,Z1532⟩,⟨Z2427,Z6730,Z2427,Z2427⟩,⟨Z3196,(R (R Z7182 u10 10) u74 74),Z3196,Z3196⟩⟩,⟨⟨Z727,(R Z4532 u96 96),Z727,Z727⟩,⟨Z1815,(R (R Z6036 u10 10) u74 74),Z1815,Z1815⟩,⟨Z2577,Z6847,Z2577,Z2577⟩,⟨Z3372,(R (R Z7285 u10 10) u74 74),Z3372,Z3372⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z4946 u84 84),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R u101 Z1998 101),(R (R Z6194 u10 10) u74 74),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6945,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3616,Z7485,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3689,Z7540,(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1044 21),(R Z5014 u36 36),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u121 Z2100 121),(R (R Z6226 u10 10) u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2834 120),Z6998,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3884,Z7835,(R (R Z272 u5 5) u38 38)⟩,⟨(R u27 Z1401 27),(R Z5436 u86 86),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2336,Z6591,Z2336,Z2336⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7094,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4327 u86 86) u96 96),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1591 91),(R Z5782 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u44 Z2448 44),(R (R Z6756 u10 10) u74 74),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3251,(R (R Z7207 u10 10) u74 74),Z3251,Z3251⟩⟩,⟨⟨Z773,Z4596,Z773,Z773⟩,⟨(R u37 Z1883 37),Z6084,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2621,Z6882,Z2621,Z2621⟩,⟨Z3456,Z7372,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3746,Z7693,Z35⟩,⟨Z1115,Z5060,Z1115,Z1115⟩,⟨Z2170,Z6282,Z2170,Z2170⟩,⟨(R u120 (R u88 Z2900 88) 120),Z7022,(R u120 (R u88 Z2900 88) 120),(R u120 (R u88 Z2900 88) 120)⟩⟩,⟨⟨(R u72 Z386 72),Z4112,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1494 u85 85),(R Z5493 u86 86),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2370,Z6628,Z2370,Z2370⟩,⟨(R u57 Z3112 57),Z7141,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z671,(R Z4398 u87 87),Z671,Z671⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5938,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2485,Z6782,Z2485,Z2485⟩,⟨Z3280,(R (R Z7248 u10 10) u74 74),Z3280,Z3280⟩⟩,⟨⟨(R Z801 u8 8),Z4663,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 Z1903 101),Z6106,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2668 u36 36) u56 56),(R (R Z6902 u10 10) u74 74),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3512,Z7434,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3792,Z7764,(R u1 Z90 1)⟩,⟨Z1307,(R Z5141 u96 96),Z1307,Z1307⟩,⟨(R u44 Z2229 44),Z6368,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2938 121),(R (R Z7038 u10 10) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4188,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1511,(R Z5599 u96 96),Z1511,Z1511⟩,⟨Z2392,Z6715,Z2392,Z2392⟩,⟨Z3169,Z7167,Z3169,Z3169⟩⟩,⟨⟨Z707,Z4490,Z707,Z707⟩,⟨Z1762,Z6005,Z1762,Z1762⟩,⟨Z2552,Z6803,Z2552,Z2552⟩,⟨Z3319,(R (R Z7267 u10 10) u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z866 65),Z4723,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1962 37),(R (R Z6170 u10 10) u74 74),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6929,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3575,Z7465,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3839,Z7796,(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1382 91),(R Z5276 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2291 37),Z6517,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2973 121),Z7068,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4256 u84 84) u86 86),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5716 u36 36) u96 96),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2432,Z6737,Z2432,Z2432⟩,⟨Z3200,(R (R Z7186 u10 10) u74 74),Z3200,Z3200⟩⟩,⟨⟨Z733,(R Z4548 u96 96),Z733,Z733⟩,⟨Z1848,Z6043,Z1848,Z1848⟩,⟨Z2584,Z6855,Z2584,Z2584⟩,⟨Z3378,(R (R Z7290 u10 10) u74 74),Z3378,Z3378⟩⟩,⟨⟨(R (R Z935 u84 84) u86 86),(R Z4963 u86 86),(R (R Z935 u84 84) u86 86),(R (R Z935 u84 84) u86 86)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z6200 u10 10) u74 74),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6951,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3633,Z7512,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3694,Z7552,(R u65 Z22 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z5019 u36 36),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2117,Z6238,Z2117,Z2117⟩,⟨(R Z2858 u87 87),Z7003,(R Z2858 u87 87),(R Z2858 u87 87)⟩⟩,⟨⟨Z317,Z3891,Z7839,Z317⟩,⟨(R u91 Z1423 91),(R Z5453 u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2348,Z6611,Z2348,Z2348⟩,⟨(R u44 Z3064 44),Z7124,(R u44 Z3064 44),(R u44 Z3064 44)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4346 u86 86),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1618,Z5793,Z1618,Z1618⟩,⟨(R u44 Z2452 44),(R (R Z6761 u10 10) u74 74),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3260,(R (R Z7212 u10 10) u74 74),Z3260,Z3260⟩⟩,⟨⟨Z778,Z4620,Z778,Z778⟩,⟨(R u101 Z1890 101),Z6088,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2630,Z6886,Z2630,Z2630⟩,⟨Z3467,Z7384,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3752,Z7703,(R u1 Z41 1)⟩,⟨Z1167,(R Z5085 u84 84),Z1167,Z1167⟩,⟨Z2181,Z6305,Z2181,Z2181⟩,⟨(R u120 (R u88 Z2904 88) 120),Z7026,(R u120 (R u88 Z2904 88) 120),(R u120 (R u88 Z2904 88) 120)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4140,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R Z1499 u85 85),(R Z5507 u86 86),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2376,Z6662,Z2376,Z2376⟩,⟨(R u121 Z3136 121),Z7148,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z679,Z4424,Z679,Z679⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5958,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2499 57),Z6788,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R Z3290 u56 56),(R (R Z7253 u10 10) u74 74),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u72 Z808 72),Z4672,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u101 Z1935 101),Z6116,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2675,(R (R Z6908 u10 10) u74 74),Z2675,Z2675⟩,⟨Z3521,Z7447,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,Z7772,(R u1 Z101 1)⟩,⟨Z1344,(R Z5154 u36 36),Z1344,Z1344⟩,⟨(R u44 Z2236 44),Z6377,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2942 121),(R (R Z7044 u10 10) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4206,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1515,(R Z5610 u36 36),Z1515,Z1515⟩,⟨Z2401,Z6721,Z2401,Z2401⟩,⟨Z3175,Z7171,Z3175,Z3175⟩⟩,⟨⟨Z717,Z4508,Z717,Z717⟩,⟨(R Z1787 u36 36),Z6018,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2558,Z6833,Z2558,Z2558⟩,⟨Z3327,(R (R Z7271 u10 10) u74 74),Z3327,Z3327⟩⟩,⟨⟨Z896,Z4732,Z896,Z896⟩,⟨(R u37 Z1972 37),(R (R Z6175 u10 10) u74 74),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2738 101),Z6935,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3593,Z7476,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3859,Z7806,(R u72 Z174 72)⟩,⟨(R u91 Z1387 91),(R (R Z5322 u84 84) u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2307 101),Z6538,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2977 121),Z7077,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z612 u74 74),(R Z4288 u84 84),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1551 u86 86),(R Z5760 u36 36),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u44 Z2436 44),Z6742,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3204,(R (R Z7192 u10 10) u74 74),Z3204,Z3204⟩⟩,⟨⟨Z751,(R Z4560 u36 36),Z751,Z751⟩,⟨Z1856,Z6057,Z1856,Z1856⟩,⟨Z2588,Z6869,Z2588,Z2588⟩,⟨Z3385,Z7303,Z3385,Z3385⟩⟩,⟨⟨(R u91 Z977 91),(R Z4980 u96 96),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z6204 u10 10) u74 74),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R u120 Z2790 120),Z6956,(R u120 Z2790 120),(R u120 Z2790 120)⟩,⟨Z3641,Z7520,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,Z7529,(R u1 Z7 1)⟩,⟨Z1005,Z4994,Z1005,Z1005⟩,⟨(R u120 (R u72 Z2056 72) 120),(R (R Z6219 u10 10) u74 74),(R u120 (R u72 Z2056 72) 120),(R u120 (R u72 Z2056 72) 120)⟩,⟨Z2821,Z6986,Z2821,Z2821⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3866,Z7811,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1392 91),(R (R Z5377 u36 36) u84 84),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2317 101),Z6564,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2982 121),Z7085,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4308 u84 84),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u27 Z1560 27),(R Z5771 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u44 Z2441 44),Z6747,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3210,(R (R Z7198 u10 10) u74 74),Z3210,Z3210⟩⟩,⟨⟨Z760,(R Z4572 u36 36),Z760,Z760⟩,⟨Z1867,Z6066,Z1867,Z1867⟩,⟨Z2593,Z6875,Z2593,Z2593⟩,⟨Z3427,Z7316,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3729,Z7559,(R u65 Z27 65)⟩,⟨(R u21 Z1102 21),Z5029,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2160,Z6263,Z2160,Z2160⟩,⟨(R u120 (R u88 Z2892 88) 120),Z7008,(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4080 u96 96),Z7850,(R u72 Z331 72)⟩,⟨(R u21 Z1449 21),(R (R Z5466 u36 36) u86 86),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2356,Z6618,Z2356,Z2356⟩,⟨Z3100,Z7132,Z3100,Z3100⟩⟩,⟨⟨Z657,(R Z4364 u86 86),Z657,Z657⟩,⟨Z1629,Z5851,Z1629,Z1629⟩,⟨Z2464,Z6771,Z2464,Z2464⟩,⟨Z3267,(R (R Z7240 u10 10) u74 74),Z3267,Z3267⟩⟩,⟨⟨Z787,Z4644,Z787,Z787⟩,⟨(R u101 Z1895 101),Z6095,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2645,Z6895,Z2645,Z2645⟩,⟨Z3475,Z7403,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,Z7744,(R u65 Z65 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5108 u87 87),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2219 u108 108),Z6333,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2931 121),Z7031,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z4156,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1504,(R (R Z5545 u36 36) u87 87),Z1504,Z1504⟩,⟨Z2381,Z6681,Z2381,Z2381⟩,⟨(R u121 Z3144 121),Z7160,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z687,Z4448,Z687,Z687⟩,⟨(R Z1737 u38 38),Z5966,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2529 121),Z6795,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u120 Z3298 120),(R (R Z7259 u10 10) u74 74),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u72 Z818 72),Z4686,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u101 Z1940 101),Z6138,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2690 120),(R (R Z6914 u10 10) u74 74),(R u120 Z2690 120),(R u120 Z2690 120)⟩,⟨Z3540,Z7452,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3820,Z7784,(R u65 Z129 65)⟩,⟨(R Z1358 u74 74),Z5178,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6390,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z2948 57),(R (R Z7050 u10 10) u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4222,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1524,(R Z5665 u36 36),Z1524,Z1524⟩,⟨Z2415,Z6727,Z2415,Z2415⟩,⟨Z3192,(R (R Z7178 u10 10) u74 74),Z3192,Z3192⟩⟩,⟨⟨Z724,(R Z4526 u96 96),Z724,Z724⟩,⟨Z1812,(R (R Z6033 u10 10) u74 74),Z1812,Z1812⟩,⟨Z2571,Z6843,Z2571,Z2571⟩,⟨Z3353,(R (R Z7282 u10 10) u74 74),Z3353,Z3353⟩⟩,⟨⟨Z918,(R (R Z4937 u84 84) u86 86),Z918,Z918⟩,⟨(R u101 Z1995 101),(R (R Z6190 u10 10) u74 74),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2760,Z6942,Z2760,Z2760⟩,⟨Z3613,Z7482,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3666,Z7535,(R u1 Z15 1)⟩,⟨Z1013,(R Z5005 u96 96),Z1013,Z1013⟩,⟨(R u57 Z2083 57),(R (R Z6223 u10 10) u74 74),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R Z2829 u56 56),Z6993,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3875,Z7816,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1396 27),(R (R Z5428 u86 86) u87 87),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2329,Z6572,Z2329,Z2329⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7091,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z628,(R Z4320 u86 86),Z628,Z628⟩,⟨(R u27 Z1570 27),(R Z5776 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2445,(R (R Z6753 u10 10) u74 74),Z2445,Z2445⟩,⟨Z3234,(R (R Z7204 u10 10) u74 74),Z3234,Z3234⟩⟩,⟨⟨Z768,(R Z4586 u36 36),Z768,Z768⟩,⟨(R u37 Z1879 37),Z6077,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2606,Z6879,Z2606,Z2606⟩,⟨Z3447,Z7362,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3742,Z7566,(R u65 Z32 65)⟩,⟨Z1112,Z5040,Z1112,Z1112⟩,⟨(R (R Z2167 u74 74) u108 108),Z6273,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R u120 Z2896 120),Z7013,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4095,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1470,(R Z5474 u86 86),Z1470,Z1470⟩,⟨Z2367,Z6624,Z2367,Z2367⟩,⟨Z3105,Z7136,Z3105,Z3105⟩⟩,⟨⟨Z668,(R Z4390 u87 87),Z668,Z668⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5898,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2477,Z6776,Z2477,Z2477⟩,⟨Z3274,(R (R Z7245 u10 10) u74 74),Z3274,Z3274⟩⟩,⟨⟨Z796,Z4652,Z796,Z796⟩,⟨(R u101 Z1899 101),(R (R Z6102 u10 10) u74 74),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2651,Z6899,Z2651,Z2651⟩,⟨Z3496,Z7408,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3786,Z7756,(R Z87 u74 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5127 u96 96),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2224 44),Z6362,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2935 121),Z7035,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z406,Z4166,Z406,Z406⟩,⟨Z1508,(R Z5587 u96 96),Z1508,Z1508⟩,⟨Z2386,Z6695,Z2386,Z2386⟩,⟨Z3158,Z7164,Z3158,Z3158⟩⟩,⟨⟨Z701,Z4468,Z701,Z701⟩,⟨Z1759,Z5994,Z1759,Z1759⟩,⟨Z2544,Z6800,Z2544,Z2544⟩,⟨(R u120 Z3307 120),(R (R Z7263 u10 10) u74 74),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4700,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 Z1959 37),Z6162,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6923,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3568,Z7462,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z149,Z3833,Z7790,Z149⟩,⟨(R u91 Z1379 91),(R (R Z5212 u36 36) u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2285 37),Z6395,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2953 57),Z7057,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4248,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1533,Z5691,Z1533,Z1533⟩,⟨Z2429,(R (R Z6731 u10 10) u74 74),Z2429,Z2429⟩,⟨Z3197,(R (R Z7183 u10 10) u74 74),Z3197,Z3197⟩⟩,⟨⟨Z728,(R Z4536 u96 96),Z728,Z728⟩,⟨Z1817,Z6037,Z1817,Z1817⟩,⟨Z2579,Z6850,Z2579,Z2579⟩,⟨Z3373,(R (R Z7287 u10 10) u74 74),Z3373,Z3373⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z4954 u86 86),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u101 Z1999 101),(R (R Z6195 u10 10) u74 74),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6948,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3619,Z7486,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,Z7541,(R u65 Z19 65)⟩,⟨(R u21 Z1046 21),(R Z5015 u36 36),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u121 Z2102 121),(R (R Z6228 u10 10) u74 74),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2837 120),Z6999,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u72 Z284 72),Z3886,Z7836,(R u72 Z284 72)⟩,⟨(R u27 Z1402 27),(R Z5441 u86 86),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2339,Z6593,Z2339,Z2339⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7118,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4328 u86 86) u96 96),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1592 91),(R Z5787 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2449,(R (R Z6758 u10 10) u74 74),Z2449,Z2449⟩,⟨Z3257,(R (R Z7209 u10 10) u74 74),Z3257,Z3257⟩⟩,⟨⟨Z775,Z4598,Z775,Z775⟩,⟨(R u37 Z1885 37),Z6085,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2623,Z6883,Z2623,Z2623⟩,⟨Z3460,Z7373,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3747,Z7694,(R u1 Z36 1)⟩,⟨(R u21 Z1160 21),(R (R Z5078 u36 36) u84 84),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u44 Z2172 44),Z6285,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u120 (R u88 Z2901 88) 120),Z7023,(R u120 (R u88 Z2901 88) 120),(R u120 (R u88 Z2901 88) 120)⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z4116,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨(R Z1495 u85 85),(R Z5494 u86 86),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2371,Z6653,Z2371,Z2371⟩,⟨(R u57 Z3118 57),Z7142,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z673,(R Z4400 u87 87),Z673,Z673⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5946,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2486 u108 108),Z6783,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3283,(R (R Z7249 u10 10) u74 74),Z3283,Z3283⟩⟩,⟨⟨(R Z802 u8 8),Z4664,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 Z1904 101),Z6108,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z6903 u10 10) u74 74),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3515,Z7435,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,Z7766,(R u1 Z91 1)⟩,⟨Z1329,(R Z5142 u96 96),Z1329,Z1329⟩,⟨(R u44 Z2230 44),Z6369,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2939 121),(R (R Z7039 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4194 u86 86),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1512,(R Z5601 u96 96),Z1512,Z1512⟩,⟨Z2394,Z6716,Z2394,Z2394⟩,⟨Z3172,Z7168,Z3172,Z3172⟩⟩,⟨⟨Z711,Z4502,Z711,Z711⟩,⟨Z1763,Z6009,Z1763,Z1763⟩,⟨Z2553,Z6804,Z2553,Z2553⟩,⟨Z3321,(R (R Z7268 u10 10) u74 74),Z3321,Z3321⟩⟩,⟨⟨(R Z878 u85 85),Z4724,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1969 37),(R (R Z6172 u10 10) u74 74),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 Z2729 101),Z6930,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3577,Z7466,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3840,Z7803,(R Z165 u36 36)⟩,⟨(R u91 Z1383 91),(R (R (R Z5313 u84 84) u86 86) u87 87),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2296 37),Z6525,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2974 121),Z7071,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z582,(R Z4264 u84 84),Z582,Z582⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5735 u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2433,Z6738,Z2433,Z2433⟩,⟨Z3201,(R (R Z7187 u10 10) u74 74),Z3201,Z3201⟩⟩,⟨⟨Z735,(R Z4550 u96 96),Z735,Z735⟩,⟨Z1850,Z6045,Z1850,Z1850⟩,⟨Z2585,Z6859,Z2585,Z2585⟩,⟨Z3380,(R (R Z7291 u10 10) u74 74),Z3380,Z3380⟩⟩,⟨⟨(R u27 Z941 27),(R Z4964 u86 86),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6201 u10 10) u74 74),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u120 Z2780 120),Z6953,(R u120 Z2780 120),(R u120 Z2780 120)⟩,⟨Z3635,Z7513,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,Z7554,(R u65 Z23 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z5020 u36 36),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u44 Z2118 44),Z6249,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u120 Z2886 120),Z7004,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4052,Z7840,(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1424 91),(R (R Z5457 u86 86) u96 96),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2350 u38 38),Z6613,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u44 Z3069 44),Z7125,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z645,(R Z4348 u86 86),Z645,Z645⟩,⟨Z1622,Z5799,Z1622,Z1622⟩,⟨(R u44 Z2453 44),(R (R Z6762 u10 10) u74 74),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3262,(R (R Z7213 u10 10) u74 74),Z3262,Z3262⟩⟩,⟨⟨Z780,Z4622,Z780,Z780⟩,⟨(R u101 Z1891 101),Z6090,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2632,Z6887,Z2632,Z2632⟩,⟨Z3469,Z7385,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3753,Z7719,(R u1 Z42 1)⟩,⟨Z1168,(R Z5089 u86 86),Z1168,Z1168⟩,⟨Z2196,Z6309,Z2196,Z2196⟩,⟨(R u120 (R u88 Z2905 88) 120),Z7027,(R u120 (R u88 Z2905 88) 120),(R u120 (R u88 Z2905 88) 120)⟩⟩,⟨⟨(R u72 Z392 72),Z4144,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1500,(R Z5508 u86 86),Z1500,Z1500⟩,⟨Z2377,Z6665,Z2377,Z2377⟩,⟨(R u121 Z3137 121),Z7149,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z680,(R Z4428 u96 96),Z680,Z680⟩,⟨Z1712,(R (R Z5961 u10 10) u74 74),Z1712,Z1712⟩,⟨(R u121 Z2516 121),Z6789,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3291,(R (R Z7254 u10 10) u74 74),Z3291,Z3291⟩⟩,⟨⟨Z810,Z4674,Z810,Z810⟩,⟨(R u101 Z1936 101),Z6126,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u120 Z2678 120),(R (R Z6909 u10 10) u74 74),(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3524,Z7448,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3814,Z7773,(R u65 Z118 65)⟩,⟨Z1351,(R Z5156 u36 36),Z1351,Z1351⟩,⟨(R u44 Z2239 44),Z6382,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2943 121),(R (R Z7045 u10 10) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z534,Z4207,Z534,Z534⟩,⟨Z1516,(R Z5616 u36 36),Z1516,Z1516⟩,⟨Z2404,Z6722,Z2404,Z2404⟩,⟨Z3178,Z7172,Z3178,Z3178⟩⟩,⟨⟨(R Z718 u74 74),Z4512,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1788 u36 36),Z6021,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2560,Z6835,Z2560,Z2560⟩,⟨Z3339,(R (R Z7278 u10 10) u74 74),Z3339,Z3339⟩⟩,⟨⟨Z898,(R Z4910 u96 96),Z898,Z898⟩,⟨(R u37 Z1973 37),(R (R Z6176 u10 10) u74 74),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u101 Z2740 101),Z6936,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3594,Z7477,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3860,Z7807,(R u72 Z178 72)⟩,⟨(R u91 Z1388 91),(R (R Z5326 u84 84) u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2310 101),Z6550,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2978 121),Z7078,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4290 u84 84),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5761 u36 36),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2437,Z6743,Z2437,Z2437⟩,⟨Z3205,(R (R Z7193 u10 10) u74 74),Z3205,Z3205⟩⟩,⟨⟨Z752,(R Z4563 u36 36),Z752,Z752⟩,⟨Z1857,Z6058,Z1857,Z1857⟩,⟨Z2589,Z6870,Z2589,Z2589⟩,⟨Z3386,Z7304,Z3386,Z3386⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z4981 u36 36),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z6209 u10 10) u74 74),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2791 120),Z6957,(R u120 Z2791 120),(R u120 Z2791 120)⟩,⟨Z3642,Z7522,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36534 ok36534)
