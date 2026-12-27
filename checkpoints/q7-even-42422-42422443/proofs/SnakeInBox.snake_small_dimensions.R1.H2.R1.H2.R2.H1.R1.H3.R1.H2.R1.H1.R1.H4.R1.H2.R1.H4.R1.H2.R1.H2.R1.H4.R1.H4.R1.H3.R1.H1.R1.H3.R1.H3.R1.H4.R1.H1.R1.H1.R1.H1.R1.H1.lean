import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s31425 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408231) (lf 57349) (lf 57349)) (node (lf 10920940892388331929636) (lf 9371846803936382615596) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7315628109) (lf 6493974566855176880140) (lf 7315628109) (lf 7315628109)) (node (lf 13429788191944845590572) (lf 129753110380576) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5570256915) (lf 878307491057238046) (lf 5570256915) (lf 5570256915)) (node (lf 131404458745999) (lf 9298167937122211463254) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510256201) (lf 8560289126291302236172) (lf 6510256201) (lf 6510256201)) (node (lf 9298276040562678857908) (lf 11811717168) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 981886983952629915) (lf 15301640203) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825541145) (lf 1112497969141694478) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862815) (lf 999877188910612494) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881521099733975230) (lf 108857020432452) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 2214830105) (lf 8265105201110486532124) (lf 2214830105) (lf 2214830105)) (node (lf 680003) (lf 15972810803) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 8707854076080038838292) (lf 1892455) (lf 1892455)) (lf 3309873))) (node (node (node (lf 2483134469) (lf 3391859) (lf 2483134469) (lf 2483134469)) (node (lf 15637881001) (lf 9150611976940543574062) (lf 15637881001) (lf 15637881001)) (node (lf 6375989263) (lf 8191093036038052151308) (lf 6375989263) (lf 6375989263)) (node (lf 13503516619794991923246) (lf 1062937480238071840) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 83418980840616371656237060) (lf 1116999921649516590) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 864788446912544936) (lf 9371981942711529554020) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8255152219) (lf 8117234003248553295886) (lf 8255152219) (lf 8255152219)) (node (lf 1153058410315284664) (lf 891809488611885104) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88521223397525) (lf 8412490000317058220056) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325083) (lf 1112485875721568288) (lf 12819325083) (lf 12819325083)) (node (lf 6510338129) (lf 9445723835731228196878) (lf 6510338129) (lf 6510338129)) (node (lf 141304359002337) (lf 1153049056546455620) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 864779649745649816) (lf 9298275991627431346204) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 118211393167559) (lf 135805256138832) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266164902) (lf 90170288537626) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375425))) (node (node (node (lf 3020136461) (lf 3539325) (lf 3020136461) (lf 3020136461)) (node (lf 59926403915789) (lf 138551351017536) (lf 59926403915789) (lf 59926403915789)) (node (lf 8043744303020015894674) (lf 9395896332) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007219) (lf 8117360116132747804708) (lf 2007219) (lf 2007219))) (node (node (lf 14429659287) (lf 1008913531800387648) (lf 14429659287) (lf 14429659287)) (node (lf 101716973625493) (lf 806234502648332300) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057749) (lf 9445453619753585475598) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 8781713125362212110384) (lf 2072701) (lf 2072701))) (node (node (lf 18144022454287) (lf 7822131141761518780444) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953575599) (lf 806241101328810020) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668572) (lf 90169885884436) (lf 140752589668572) (lf 140752589668572)) (node (lf 3318163) (lf 1153043558988234832) (lf 3318163) (lf 3318163))) (node (node (lf 55528894308389) (lf 136350046027806) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047028805) (lf 639588117464072204) (lf 7047028805) (lf 7047028805)) (node (lf 136904835916005) (lf 129752707727386) (lf 136904835916005) (lf 136904835916005)) (lf 3162443))) (node (node (node (lf 113261375897743) (lf 1135014318682636312) (lf 113261375897743) (lf 113261375897743)) (node (lf 11142328850567662002214) (lf 126457259802696) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 122609976533143) (lf 8117459182130410602508) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131061) (lf 891802891542118436) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269787) (lf 1135023667417153620) (lf 1269787) (lf 1269787)) (node (lf 1466535) (lf 1112511163147206668) (lf 1466535) (lf 1466535)) (node (lf 8265136760400524181660) (lf 8191147080333092323342) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1153060609606975708) (lf 14898937936) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 87421577519247) (lf 7379481341585722294300) (lf 87421577519247) (lf 87421577519247)) (node (lf 11806492703664302850080) (lf 135801497845808) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 57731139018789) (lf 120956211920916) (lf 57731139018789) (lf 57731139018789)) (lf 3490073)) (node (node (lf 1026919682631049378) (lf 9150611973642008690728) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1925325) (lf 666609716033650700) (lf 1925325) (lf 1925325)) (node (lf 8255283307) (lf 8707601881097975398432) (lf 8255283307) (lf 8255283307)) (lf 3277145)))) (node (node (node (node (lf 155655) (lf 3178861) (lf 155655) (lf 155655)) (node (lf 97318121824421) (lf 8486529189186280128556) (lf 97318121824421) (lf 97318121824421)) (node (lf 14832738445) (lf 720652911562194956) (lf 14832738445) (lf 14832738445)) (node (lf 13429788191944442740780) (lf 87966299488288) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10403111059) (lf 10603749406) (lf 10403111059) (lf 10403111059)) (node (lf 3288719405) (lf 125359358771296) (lf 3288719405) (lf 3288719405)) (node (lf 8120868889) (lf 8707908114877520871436) (lf 8120868889) (lf 8120868889)) (node (lf 974935) (lf 122057602613296) (lf 974935) (lf 974935))) (node (node (lf 18143888236565) (lf 1135032463510175844) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622761) (lf 1062947927880466446) (lf 12416622761) (lf 12416622761)) (node (lf 140202699579551) (lf 1152999578522910734) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023841401) (lf 1071965570347876420) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 6509830169) (lf 123155772080156) (lf 6509830169) (lf 6509830169)) (node (lf 1859779) (lf 135802974158916) (lf 1859779) (lf 1859779)) (node (lf 108203214782563847118798886) (lf 8707908119275567382548) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473717))) (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (node (lf 15772016813) (lf 125356405981236) (lf 15772016813) (lf 15772016813)) (node (lf 13893165199) (lf 9445471633052583362572) (lf 13893165199) (lf 13893165199)) (node (lf 1144045712696983758) (lf 8707854082677108604960) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 99516339658901) (lf 13087703092) (lf 99516339658901) (lf 99516339658901)) (node (lf 105564995944616) (lf 9372063007504822370404) (lf 105564995944616) (lf 105564995944616)) (node (lf 14967087323) (lf 6493947546356924235790) (lf 14967087323) (lf 14967087323)) (node (lf 8523849851) (lf 8781541988576371720240) (lf 8523849851) (lf 8523849851))) (node (node (lf 121506572230805) (lf 9150485864056349065240) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564735) (lf 135800424005664) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 84672327663636) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304358772929) (lf 1044943972181082182) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1008911880453062808) (lf 9150341752166807830558) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1035941177416278210) (lf 1112511168515915868) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 57731273498697) (lf 96767358402586) (lf 57731273498697) (lf 57731273498697)) (lf 3547567))) (node (node (node (lf 13691486349) (lf 3441023) (lf 13691486349) (lf 13691486349)) (node (lf 11611185293) (lf 116561655005256) (lf 11611185293) (lf 11611185293)) (node (lf 6241820693) (lf 129751768203276) (lf 6241820693) (lf 6241820693)) (node (lf 2023603) (lf 8781442902787499622436) (lf 2023603) (lf 2023603))) (node (node (lf 963857191877664914) (lf 1144021520621748288) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1098979476296319124) (lf 9395658764) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 105181121531399715726983244) (lf 7305649321597894688782) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 68727329366109) (lf 14898937924) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 52228882915343) (lf 86871887822876) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 1112497970618089508) (lf 12819325087) (lf 12819325087)) (node (lf 6913040483) (lf 8191093040436098662420) (lf 6913040483) (lf 6913040483)) (node (lf 3178765) (lf 8707863122861712195676) (lf 3178765) (lf 3178765))) (node (node (lf 88255274414894044227608580) (lf 7822257249148155150376) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 647245) (lf 8190993956846249820172) (lf 647245) (lf 647245)) (node (lf 136904835915945) (lf 990876586591420442) (lf 136904835915945) (lf 136904835915945)) (lf 3293515))) (node (node (node (lf 5435940877) (lf 900827138327379996) (lf 5435940877) (lf 5435940877)) (node (lf 16040468655) (lf 8265105231896812109908) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568553853078) (lf 9445624755439914237964) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7852564533) (lf 999889283538616356) (lf 7852564533) (lf 7852564533))) (node (node (lf 85232590831888008332066826) (lf 14362001419) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2023615) (lf 1112518859728715788) (lf 2023615) (lf 2023615)) (node (lf 9298167940976408625308) (lf 9530015758) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2089087) (lf 17180917840) (lf 2089087) (lf 2089087))) (node (node (lf 122606218043535) (lf 102265050841116) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115288670369) (lf 1062947930162167856) (lf 106115288670369) (lf 106115288670369)) (node (lf 107598678076773038304034852) (lf 140747421515796) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3277083)) (node (node (lf 6912548903) (lf 9150620980841263448104) (lf 6912548903) (lf 6912548903)) (node (lf 1794243) (lf 8707529812508821061644) (lf 1794243) (lf 1794243)) (node (lf 1941739) (lf 792721500716531744) (lf 1941739) (lf 1941739)) (lf 3277149)))) (node (node (node (node (lf 286739) (lf 3342701) (lf 286739) (lf 286739)) (node (lf 101716705222821) (lf 9150620983040286703660) (lf 101716705222821) (lf 101716705222821)) (node (lf 5436465223) (lf 8707583855704349605900) (lf 5436465223) (lf 5436465223)) (node (lf 1067481769849749676) (lf 1062937480237973536) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 29138736029715) (lf 878300894658461736) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703017) (lf 136354475212896) (lf 3288703017) (lf 3288703017)) (node (lf 8120770585) (lf 9445795892225754628108) (lf 8120770585) (lf 8120770585)) (node (lf 2023639) (lf 140749300564016) (lf 2023639) (lf 2023639))) (node (node (lf 51129237069845) (lf 16913031292) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526425) (lf 135799618699284) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161129118) (lf 8781541969884674048014) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023808577) (lf 127550328799300) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 123705863954589) (lf 125354795368476) (lf 123705863954589) (lf 123705863954589)) (node (lf 97926681079912863791333380) (lf 127555362160708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777095) (lf 6493974574551758274586) (lf 131407277777095) (lf 131407277777095)) (lf 3408183))) (node (node (node (lf 1638552) (lf 3473785) (lf 1638552) (lf 1638552)) (node (lf 128654538801314) (lf 123157785346106) (lf 128654538801314) (lf 128654538801314)) (node (lf 1071978770998018190) (lf 792710505600253964) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1144045712428351662) (lf 8781650066171335786528) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 954848893111279762) (lf 878307492936286266) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1532083) (lf 139654889193596) (lf 1532083) (lf 1532083)) (node (lf 14967070931) (lf 87970459942926) (lf 14967070931) (lf 14967070931)) (node (lf 17114833147) (lf 1071953475720052784) (lf 17114833147) (lf 17114833147))) (node (node (lf 121506840682637) (lf 8265105198911463276568) (lf 121506840682637) (lf 121506840682637)) (node (lf 8523358271) (lf 135800424103968) (lf 8523358271) (lf 8523358271)) (node (lf 70925010313297) (lf 87970862596116) (lf 70925010313297) (lf 70925010313297)) (node (lf 141303956119745) (lf 8707908146763358076998) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1351843) (lf 8265096195010743402526) (lf 1351843) (lf 1351843)) (node (lf 44535120453701) (lf 1112519965414375528) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500738633) (lf 8117360110635189665818) (lf 66527500738633) (lf 66527500738633)) (lf 3260741))) (node (node (node (lf 1171471) (lf 878287699444989976) (lf 1171471) (lf 1171471)) (node (lf 130304007577765) (lf 8412679177889687191624) (lf 130304007577765) (lf 130304007577765)) (node (lf 120960574963860) (lf 76971183210508) (lf 120960574963860) (lf 120960574963860)) (node (lf 1859795) (lf 122056797306916) (lf 1859795) (lf 1859795))) (node (node (lf 88520954929301) (lf 1135017070347386952) (lf 88520954929301) (lf 88520954929301)) (node (lf 516135) (lf 98415686483980) (lf 516135) (lf 516135)) (node (lf 105181121531399715324264476) (lf 8560027918612425900046) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 141304224768221) (lf 17180917828) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88521357615247) (lf 8264898035527627112476) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325151) (lf 1153057305299779620) (lf 17114325151) (lf 17114325151)) (node (lf 15369789603) (lf 7305703368091958116372) (lf 15369789603) (lf 15369789603)) (node (lf 3293453) (lf 8781713149551467921500) (lf 3293453) (lf 3293453))) (node (node (lf 125906229436579) (lf 7896161319033439420456) (lf 125906229436579) (lf 125906229436579)) (node (lf 745551) (lf 9445372553860781031436) (lf 745551) (lf 745551)) (node (lf 128108474212521) (lf 9445804907121590779930) (lf 128108474212521) (lf 128108474212521)) (lf 3244369))) (node (node (node (lf 3288604685) (lf 1026927927893983260) (lf 3288604685) (lf 3288604685)) (node (lf 131404458762415) (lf 123159530176596) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120885333) (lf 1062926485121794060) (lf 8120885333) (lf 8120885333)) (node (lf 16712114389) (lf 8191345250811324891172) (lf 16712114389) (lf 16712114389))) (node (node (lf 87421711769747) (lf 1144031966183538774) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515577) (lf 806232303759261710) (lf 1515577) (lf 1515577)) (node (lf 53332690001951) (lf 122055320911886) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358985967) (lf 130856648556636) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8191210140627843072142) (lf 8412616103305648078876) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 869299194036617376) (lf 1466436) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 134706081112293) (lf 1071938082557165588) (lf 134706081112293) (lf 134706081112293)) (lf 3490079)) (node (node (lf 15503532199) (lf 138549740404776) (lf 15503532199) (lf 15503532199)) (node (lf 1679437) (lf 6493947545257412608012) (lf 1679437) (lf 1679437)) (node (lf 1925347) (lf 8707655924293503942688) (lf 1925347) (lf 1925347)) (lf 3277151)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 15637749925) (lf 116559910174766) (lf 15637749925) (lf 15637749925)) (node (lf 6375989319) (lf 738667309266403340) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 8781541979780278698016) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 1008913530458210348) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524526761) (lf 9372081019704308629600) (lf 97318524526761) (lf 97318524526761)) (node (lf 12691900407449651839000) (lf 6493920524759159963662) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 141303956283625) (lf 999895880608284720) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51129505521677) (lf 1144052856904466556) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622809) (lf 135800021352474) (lf 16711622809) (lf 16711622809)) (node (lf 6510338141) (lf 1071934784022380558) (lf 6510338141) (lf 6510338141)) (node (lf 70926889394241) (lf 1062970465587003460) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 106113677893785) (lf 9150620974244193681436) (lf 106113677893785) (lf 106113677893785)) (node (lf 98531217821735768226848834) (lf 135805658841156) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 131407143297191) (lf 8560009910810986151962) (lf 131407143297191) (lf 131407143297191)) (lf 3440955))) (node (node (node (lf 106507) (lf 3375485) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 123158187999296) (lf 1417261) (lf 1417261)) (node (lf 102157552558725185994768402) (lf 8707655913298387664908) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023669) (lf 9445804910420125663264) (lf 2023669) (lf 2023669))) (node (node (lf 2080579607) (lf 1116999922454822970) (lf 2080579607) (lf 2080579607)) (node (lf 64324987297813) (lf 806225706555179020) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810525) (lf 8191075022739054264334) (lf 1810525) (lf 1810525)) (node (lf 17114816731) (lf 8707863098672456384560) (lf 17114816731) (lf 17114816731))) (node (node (lf 990879889489084556) (lf 9150593950447406153752) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228243487) (lf 1062947929088426016) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490653) (lf 8560009907512451268628) (lf 141302345490653) (lf 141302345490653)) (node (lf 1157564759124213952) (lf 1071977664975962192) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1351717) (lf 123155906297886) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 5903597691702104670220) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196222757368004680) (lf 10335420442) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3211591))) (node (node (node (lf 113811198828687) (lf 963877532842246168) (lf 113811198828687) (lf 113811198828687)) (node (lf 1433647) (lf 9150593976835685220424) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 1062926485121695756) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 140748495257636) (lf 2007157) (lf 2007157))) (node (node (lf 101715631349909) (lf 1026937276360065108) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515687) (lf 98415686582284) (lf 1515687) (lf 1515687)) (node (lf 123709890928797) (lf 792711604306575374) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224653533) (lf 127556637229126) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122606352326807) (lf 7895981168451274506268) (lf 122606352326807) (lf 122606352326807)) (node (lf 11806492703664705568816) (lf 135801497747504) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 57731139264581) (lf 8707655917696434176020) (lf 57731139264581) (lf 57731139264581)) (lf 3178773)) (node (node (lf 125906229502117) (lf 9150548923247225389096) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291233317385855844362) (lf 6493920523659648335884) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 1117020815994978472) (lf 7305649331493499338784) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3408215))) (node (node (node (lf 1204243) (lf 1144021518205829148) (lf 1204243) (lf 1204243)) (node (lf 12819226767) (lf 9298185950421209350228) (lf 12819226767) (lf 12819226767)) (node (lf 6510272537) (lf 8560280119092047478796) (lf 6510272537) (lf 6510272537)) (node (lf 16980549813) (lf 8781650068370359042084) (lf 16980549813) (lf 16980549813))) (node (node (lf 102815008776339) (lf 15033983072) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639541) (lf 12013649934) (lf 8120639541) (lf 8120639541)) (node (lf 105784551419033653416149022) (lf 140747018862606) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358756543) (lf 140752387571806) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 2214846489) (lf 116558702215196) (lf 2214846489) (lf 2214846489)) (node (lf 9445602264933327044768) (lf 974928) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1062977070778040484) (lf 1062930883168305172) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3457321)) (node (node (lf 1035923583082487970) (lf 8412616112101741101100) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 5436448781) (lf 8559982881516640485388) (lf 5436448781) (lf 5436448781)) (node (lf 59930565189677) (lf 10738073632) (lf 59930565189677) (lf 59930565189677)) (lf 3309923))))) (node (node (node (node (node (lf 90117) (lf 3424615) (lf 90117) (lf 90117)) (node (lf 10920940896786378440740) (lf 8265096202707324796972) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 6241755149) (lf 87970325725196) (lf 6241755149) (lf 6241755149)) (node (lf 13429720636300764741676) (lf 130852622024736) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10134659219) (lf 954870333990141982) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715618958) (lf 125358687682646) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8120967253) (lf 8707863078881247084556) (lf 8120967253) (lf 8120967253)) (node (lf 991351) (lf 108863462883376) (lf 991351) (lf 991351))) (node (node (lf 981886983818403986) (lf 15301640259) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120639529) (lf 98415820800014) (lf 8120639529) (lf 8120639529)) (node (lf 140202699612375) (lf 1044913185855406094) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881518900173848766) (lf 990900775847247940) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 4362346525) (lf 117658213859356) (lf 4362346525) (lf 4362346525)) (node (lf 811075) (lf 15973376110) (lf 811075) (lf 811075)) (node (lf 61029942616163) (lf 8781641052375011262484) (lf 61029942616163) (lf 61029942616163)) (lf 3375413))) (node (node (node (lf 4630618117) (lf 3424627) (lf 4630618117) (lf 4630618117)) (node (lf 8560118009301034123428) (lf 126455514972206) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7449731087) (lf 8560027917512914272268) (lf 7449731087) (lf 7449731087)) (node (lf 13503584176538449985582) (lf 1071944679627030560) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 86321931657363) (lf 1144021519413788718) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318457409704) (lf 136354743648356) (lf 97318457409704) (lf 97318457409704)) (node (lf 6241869851) (lf 8559955861018387841038) (lf 6241869851) (lf 6241869851)) (node (lf 1121531563521933496) (lf 8191246178216592326704) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88521223397517) (lf 94568200896536) (lf 88521223397517) (lf 88521223397517)) (node (lf 16845889723) (lf 12013797408) (lf 16845889723) (lf 16845889723)) (node (lf 8657838175) (lf 8560289127390813863950) (lf 8657838175) (lf 8657838175)) (node (lf 141304359002305) (lf 1071986461069115460) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1008894837821505688) (lf 9372062967922403770396) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 127007486189767) (lf 129754385449040) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870067985174806694) (lf 738675006653104154) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408193))) (node (node (node (lf 81000834017453136196747268) (lf 3359103) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879686309) (lf 139650862661696) (lf 11879686309) (lf 11879686309)) (node (lf 1744981) (lf 120955675049996) (lf 1744981) (lf 1744981)) (node (lf 2056439) (lf 8191147092427720228900) (lf 2056439) (lf 2056439))) (node (node (lf 10671546515) (lf 12885450816) (lf 10671546515) (lf 10671546515)) (node (lf 134702322458773) (lf 1112479277309526028) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332555767837) (lf 6493992582353198022670) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889607277) (lf 13288128580) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 52229017165851) (lf 7895918118056491204636) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575583) (lf 1112485875990003748) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095008) (lf 738671707312914452) (lf 123709958095008) (lf 123709958095008)) (node (lf 3514795) (lf 1062977062656868432) (lf 3514795) (lf 3514795))) (node (node (lf 55528894341157) (lf 139648580960286) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047094345) (lf 7305550241306580729868) (lf 7047094345) (lf 7047094345)) (node (lf 128108608659657) (lf 130852219371546) (lf 128108608659657) (lf 128108608659657)) (lf 3195211))) (node (node (node (lf 113261375897743) (lf 1144021517937393688) (lf 113261375897743) (lf 113261375897743)) (node (lf 11879702695) (lf 136352864600136) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568553951430) (lf 8191246158425383026700) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389566565) (lf 8117459195324550135844) (lf 8389566565) (lf 8389566565))) (node (node (lf 32437673631771) (lf 1144030866671910996) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466519) (lf 1044933529236733964) (lf 1466519) (lf 1466519)) (node (lf 9298167940976811344028) (lf 8560081961807954444302) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1153060609606910172) (lf 15570108496) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 122606218076311) (lf 95667980976156) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115691323553) (lf 1112511165563125808) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930162274341) (lf 122055723565076) (lf 59930162274341) (lf 59930162274341)) (lf 3162395)) (node (node (lf 1026919682631073957) (lf 9298185926231953539112) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1695939) (lf 8117234002149041668108) (lf 1695939) (lf 1695939)) (node (lf 16040960235) (lf 8781388857392947822624) (lf 16040960235) (lf 16040960235)) (lf 3178845)))) (node (node (node (node (lf 286727) (lf 3195245) (lf 286727) (lf 286727)) (node (lf 11342766245) (lf 125355869110316) (lf 11342766245) (lf 11342766245)) (node (lf 15906480269) (lf 8117288045344570212364) (lf 15906480269) (lf 15906480269)) (node (lf 139104127590573) (lf 990879885126303776) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161240211) (lf 13087522846) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622121) (lf 9298185957018279116896) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120967241) (lf 8781695091172493295628) (lf 8120967241) (lf 8120967241)) (node (lf 2040055) (lf 127555160834096) (lf 2040055) (lf 2040055))) (node (node (lf 18143888236557) (lf 1144039662764933220) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 1071955127135223822) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161194702) (lf 891790796914212878) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023841377) (lf 1153030364848504900) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6510092321) (lf 9150593952646429409308) (lf 6510092321) (lf 6510092321)) (node (lf 55531042054213) (lf 12013142084) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214755541699262988326) (lf 8781713109969049321492) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3506485))) (node (node (node (lf 4764852231) (lf 3408249) (lf 4764852231) (lf 4764852231)) (node (lf 12550774947) (lf 8265096210403906191418) (lf 12550774947) (lf 12550774947)) (node (lf 16040845519) (lf 96766418878476) (lf 16040845519) (lf 16040845519)) (node (lf 1144045712696983726) (lf 8781641058972081029152) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108525703317) (lf 1116999922052169780) (lf 117108525703317) (lf 117108525703317)) (node (lf 434227) (lf 136354877866086) (lf 434227) (lf 434227)) (node (lf 14832853203) (lf 84671925010446) (lf 14832853203) (lf 14832853203)) (node (lf 8389615707) (lf 999895880608383024) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572230797) (lf 7896161310237346398232) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592315) (lf 891811143248035872) (lf 4362592315) (lf 4362592315)) (node (lf 6510321745) (lf 693635711039127572) (lf 6510321745) (lf 6510321745)) (node (lf 141304224751841) (lf 1062958370958999622) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1335331) (lf 94568603549726) (lf 1335331) (lf 1335331)) (node (lf 1035945575462789314) (lf 1062970470351863900) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 57731273498665) (lf 792718201376342042) (lf 57731273498665) (lf 57731273498665)) (lf 3178821))) (node (node (node (lf 13691617421) (lf 3539327) (lf 13691617421) (lf 13691617421)) (node (lf 15906218149) (lf 9150539933640156676168) (lf 15906218149) (lf 15906218149)) (node (lf 5704818709) (lf 130851279847436) (lf 5704818709) (lf 5704818709)) (node (lf 2056419) (lf 11006410788) (lf 2056419) (lf 2056419))) (node (node (lf 1253401) (lf 1026930672914726923) (lf 1253401) (lf 1253401)) (node (lf 9002839869819446395028) (lf 12013633548) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 105180088500219139439820828) (lf 738668409583337486) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 14020102025499227619436) (lf 15570108484) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 86441664369572614550798358) (lf 9150296715071022415900) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325179) (lf 135800692539428) (lf 17114325179) (lf 17114325179)) (node (lf 106993846205060452603936802) (lf 8781388850795878055956) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3195149) (lf 8781650099156684619868) (lf 3195149) (lf 3195149))) (node (node (lf 95119098552483) (lf 8412553059507934543912) (lf 95119098552483) (lf 95119098552483)) (node (lf 745549) (lf 8559928838321111941132) (lf 745549) (lf 745549)) (node (lf 128108608430249) (lf 1071941381092048922) (lf 128108608430249) (lf 128108608430249)) (lf 3342667))) (node (node (node (lf 3288604687) (lf 954870333855924252) (lf 3288604687) (lf 3288604687)) (node (lf 97318524477583) (lf 117661971955796) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076798001593970114710) (lf 990868890010124300) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852433461) (lf 1044925280483409956) (lf 7852433461) (lf 7852433461))) (node (node (lf 85232590957989897477251082) (lf 14362894422) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1368215) (lf 1071955127001006092) (lf 1368215) (lf 1368215)) (node (lf 1826911) (lf 108861181181966) (lf 1826911) (lf 1826911)) (node (lf 70927023726687) (lf 122060555403356) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 122608365592719) (lf 105563585773596) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197695665) (lf 1112518862144634928) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307766132963) (lf 81369229721620) (lf 130307766132963) (lf 130307766132963)) (lf 3326235)) (node (node (lf 6912598055) (lf 9298194933431208296488) (lf 6912598055) (lf 6912598055)) (node (lf 1925315) (lf 8781316788803793485836) (lf 1925315) (lf 1925315)) (node (lf 16040943843) (lf 8117360113933724549152) (lf 16040943843) (lf 16040943843)) (lf 3162463)))) (node (node (node (node (lf 548883) (lf 3162479) (lf 548883) (lf 548883)) (node (lf 11879653541) (lf 136350985551916) (lf 11879653541) (lf 11879653541)) (node (lf 6376005711) (lf 8781370831999322030092) (lf 6376005711) (lf 6376005711)) (node (lf 1135037413930401964) (lf 1071944679626932256) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 29139004497941) (lf 954870334661230632) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362477613) (lf 138553498501216) (lf 4362477613) (lf 4362477613)) (node (lf 12691900407449786155080) (lf 9445804899425009385484) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 2039929) (lf 891809487940780080) (lf 2039929) (lf 2039929))) (node (node (lf 51129237069837) (lf 17047249022) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711688377) (lf 990890334245060628) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918370892693662) (lf 990869989521752078) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023611969) (lf 129749620490308) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 106113677910169) (lf 9150611967044938924060) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681115941660810297348) (lf 135805256138820) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777063) (lf 87971265249306) (lf 131407277777063) (lf 131407277777063)) (lf 3424567))) (node (node (node (lf 1638568) (lf 3539321) (lf 1638568) (lf 1638568)) (node (lf 128655344124076) (lf 9150611983537613340730) (lf 128655344124076) (lf 128655344124076)) (node (lf 6510223433) (lf 8117360102938608271372) (lf 6510223433) (lf 6510223433)) (node (lf 9372022478413690945710) (lf 8707908125872637149216) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 954862087250813074) (lf 954870335869190202) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1466531) (lf 639588116323221516) (lf 1466531) (lf 1466531)) (node (lf 14967070875) (lf 720654010268516366) (lf 14967070875) (lf 14967070875)) (node (lf 16980599019) (lf 8191345257408394657840) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572181645) (lf 117657945423896) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228341807) (lf 999897534305124384) (lf 4228341807) (lf 4228341807)) (node (lf 53332555735073) (lf 720657308803399700) (lf 53332555735073) (lf 53332555735073)) (node (lf 1157564759124410592) (lf 8781695123058330501190) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 15235063971) (lf 116558836432926) (lf 15235063971) (lf 15235063971)) (node (lf 4899528773) (lf 1153052358504087662) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738601) (lf 8191147086930162090010) (lf 66527500738601) (lf 66527500738601)) (lf 3293509))) (node (node (node (lf 3154239495) (lf 878294296514854936) (lf 3154239495) (lf 3154239495)) (node (lf 130304007577741) (lf 117661166649416) (lf 130304007577741) (lf 130304007577741)) (node (lf 134154714497172) (lf 990868890010025996) (lf 134154714497172) (lf 134154714497172)) (node (lf 1859763) (lf 127554355527716) (lf 1859763) (lf 1859763))) (node (node (lf 10268893333) (lf 963886881576763476) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730989123072213014) (lf 135799081828364) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 121510733455517) (lf 8707601871202370748430) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067180253) (lf 13288210502) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 105014166282395) (lf 8412471988117571960860) (lf 105014166282395) (lf 105014166282395)) (node (lf 1581121) (lf 12013928496) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 792714903646765076) (lf 15504007331) (lf 15504007331)) (node (lf 3326221) (lf 8781713150650979549278) (lf 3326221) (lf 3326221))) (node (node (lf 99517413531813) (lf 8265096200508301541416) (lf 99517413531813) (lf 99517413531813)) (node (lf 876623) (lf 5682263784414951669772) (lf 876623) (lf 876623)) (node (lf 136904835670185) (lf 6493992592248802672672) (lf 136904835670185) (lf 136904835670185)) (lf 3260753))) (node (node (node (lf 5436088333) (lf 13087506460) (lf 5436088333) (lf 5436088333)) (node (lf 131403519221903) (lf 9150593983432754987092) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167513) (lf 1071933684510752780) (lf 5839167513) (lf 5839167513)) (node (lf 16712114357) (lf 8707854084876131860516) (lf 16712114357) (lf 16712114357))) (node (node (lf 102815008792731) (lf 1026943873429831776) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543157) (lf 1112477078420455438) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701855) (lf 127552879132686) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358985951) (lf 140752253354076) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 8191210140077751713934) (lf 109961632350236) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231119024) (lf 2023492) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130307766132901) (lf 8117459186528457113620) (lf 130307766132901) (lf 130307766132901)) (lf 3309861)) (node (node (lf 11745419427) (lf 7379481350381815316524) (lf 11745419427) (lf 11745419427)) (node (lf 5436448837) (lf 84671790792716) (lf 5436448837) (lf 5436448837)) (node (lf 2056427) (lf 8781442900588476366880) (lf 2056427) (lf 2056427)) (lf 3318163)))) (node (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (node (lf 12416589993) (lf 9371900848231422787630) (lf 12416589993) (lf 12416589993)) (node (lf 7449731143) (lf 7305649320498383061004) (lf 7449731143) (lf 7449731143)) (node (lf 69826438324327) (lf 990879885126402080) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 83418980732527781374738436) (lf 13087637548) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751783085) (lf 126459138850916) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794139) (lf 81373390077966) (lf 1794139) (lf 1794139)) (node (lf 141303956185273) (lf 1044931877553078320) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51129237020685) (lf 7822122132363240767512) (lf 51129237020685) (lf 51129237020685)) (node (lf 1531963) (lf 1112518860668239898) (lf 1531963) (lf 1531963)) (node (lf 53332690051153) (lf 1152999578523009038) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926620958785) (lf 1071978764487606340) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 123705863938201) (lf 136349911810076) (lf 123705863938201) (lf 123705863938201)) (node (lf 98530627489893313900199942) (lf 108863664291910) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 8707583863400931000346) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506491))) (node (node (node (lf 122891) (lf 3391869) (lf 122891) (lf 122891)) (node (lf 26941055082509) (lf 125357211287616) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 8781442889593360089100) (lf 14430150867) (lf 14430150867)) (node (lf 2056437) (lf 96768029491236) (lf 2056437) (lf 2056437))) (node (node (lf 5838725143) (lf 1144021520219095098) (lf 5838725143) (lf 5838725143)) (node (lf 11363716797751741530148) (lf 1112470481216372748) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 68725987057755) (lf 8560009904213916385294) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114816699) (lf 8781650074967428808752) (lf 17114816699) (lf 17114816699))) (node (node (lf 990878240020267148) (lf 125354526933016) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523341871) (lf 1112518861070893088) (lf 8523341871) (lf 8523341871)) (node (lf 123710025212065) (lf 8707583860102396117012) (lf 123710025212065) (lf 123710025212065)) (node (lf 1157564758855778496) (lf 1153042459476590672) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 29140078338083) (lf 9298167906335885885470) (lf 29140078338083) (lf 29140078338083)) (node (lf 7047028807) (lf 6051171644292049518604) (lf 7047028807) (lf 7047028807)) (node (lf 13282128667113555558440) (lf 120956614574106) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3227975))) (node (node (node (lf 11678236815) (lf 1008913529116033048) (lf 11678236815) (lf 11678236815)) (node (lf 61027123601455) (lf 8486529204579442917448) (lf 61027123601455) (lf 61027123601455)) (node (lf 6376054855) (lf 1071933684510654476) (lf 6376054855) (lf 6376054855)) (node (lf 8389599349) (lf 90165322743844) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416393365) (lf 14227767307) (lf 12416393365) (lf 12416393365)) (node (lf 1515671) (lf 135799081926668) (lf 1515671) (lf 1515671)) (node (lf 139103322218653) (lf 7305703364793423233038) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527069) (lf 130855172161606) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 105014166282383) (lf 8264916049926136627228) (lf 105014166282383) (lf 105014166282383)) (node (lf 11806492703664705568800) (lf 891811144321777712) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 64328745951333) (lf 8781442893991406600212) (lf 64328745951333) (lf 64328745951333)) (lf 3227925)) (node (node (lf 810742502202319010) (lf 9150593959243499175976) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1695949) (lf 81373255860236) (lf 1695949) (lf 1695949)) (node (lf 1925227) (lf 8117306070738196004896) (lf 1925227) (lf 1925227)) (lf 3178841))) (node (node (node (lf 1543675923) (lf 878294296917508126) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 138552693194836) (lf 16040583343) (lf 16040583343)) (node (lf 8120885321) (lf 8707854071681992327180) (lf 8120885321) (lf 8120885321)) (node (lf 16443547861) (lf 8781695104366632828964) (lf 16443547861) (lf 16443547861))) (node (node (lf 120409073901723) (lf 1117015865977405536) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362543145) (lf 16577052686) (lf 4362543145) (lf 4362543145)) (node (lf 105785658228184424664121374) (lf 891790796243107854) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140203773386943) (lf 140753058660456) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 35736342749209) (lf 9150539909450900865052) (lf 35736342749209) (lf 35736342749209)) (node (lf 1153027619828400288) (lf 2023504) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1099005867797004452) (lf 1071938082557263892) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3408175)) (node (node (lf 1384489) (lf 8486403088396713525292) (lf 1384489) (lf 1384489)) (node (lf 6241755205) (lf 8781343810401557757964) (lf 6241755205) (lf 6241755205)) (node (lf 68726792478765) (lf 120957017227296) (lf 68726792478765) (lf 68726792478765)) (lf 3457381))))) (node (node (node (node (node (lf 155653) (lf 3228009) (lf 155653) (lf 155653)) (node (lf 10920940896786848227366) (lf 9298113870836938735660) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 7315496973) (lf 720652910756888588) (lf 7315496973) (lf 7315496973)) (node (lf 13429788191944845393964) (lf 140748226822176) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 10403094675) (lf 1008913529518686238) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 136353804124246) (lf 1450033) (lf 1450033)) (node (lf 6510256153) (lf 8781650055176219508748) (lf 6510256153) (lf 6510256153)) (node (lf 1040503) (lf 11811815472) (lf 1040503) (lf 1040503))) (node (node (lf 981886983952621714) (lf 15302418532) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120639513) (lf 990890333842407438) (lf 8120639513) (lf 8120639513)) (node (lf 122610245099679) (lf 1062927584633323534) (lf 122610245099679) (lf 122610245099679)) (node (lf 9408965512754617893054) (lf 1044943972181000260) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6509830173) (lf 9371909845535072895004) (lf 6509830173) (lf 6509830173)) (node (lf 1630403) (lf 17181335680) (lf 1630403) (lf 1630403)) (node (lf 61029942616135) (lf 9445723839029763080212) (lf 61029942616135) (lf 61029942616135)) (lf 3391797))) (node (node (node (lf 2483200005) (lf 3539315) (lf 2483200005) (lf 2483200005)) (node (lf 11745468579) (lf 136351119769646) (lf 11745468579) (lf 11745468579)) (node (lf 14966972615) (lf 8707601870102859120652) (lf 14966972615) (lf 14966972615)) (node (lf 13503584176538181550126) (lf 8191345248612301635616) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 99516071190675) (lf 878304193998700596) (lf 99516071190675) (lf 99516071190675)) (node (lf 105564995961004) (lf 138553766936676) (lf 105564995961004) (lf 105564995961004)) (node (lf 6376087579) (lf 8707529813608332689422) (lf 6376087579) (lf 6376087579)) (node (lf 1153058410315186360) (lf 8560181059691454447664) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 121506840682651) (lf 7896107267041817853976) (lf 121506840682651) (lf 121506840682651)) (node (lf 16845856923) (lf 16577200160) (lf 16845856923) (lf 16845856923)) (node (lf 6510338081) (lf 8781650056275731136526) (lf 6510338081) (lf 6510338081)) (node (lf 141304358969569) (lf 990900775847329862) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1008911880453079196) (lf 7822176178857304195102) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127008023060679) (lf 135805524607056) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 8117306067439661121562) (lf 1908841) (lf 1908841)) (lf 3440961))) (node (node (node (lf 112711552966797) (lf 3383707) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686285) (lf 8265096218100487585864) (lf 11879686285) (lf 11879686285)) (node (lf 6241820755) (lf 122055186694156) (lf 6241820755) (lf 6241820755)) (node (lf 2023651) (lf 8560081973902582349860) (lf 2023651) (lf 2023651))) (node (node (lf 14429642899) (lf 13087801408) (lf 14429642899) (lf 14429642899)) (node (lf 828761849185206420) (lf 806241099718197260) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 68725987057693) (lf 90169483231246) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732019293) (lf 655428) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 52229017165839) (lf 8264852999531353325596) (lf 52229017165839) (lf 52229017165839)) (node (lf 17114341567) (lf 12013830180) (lf 17114341567) (lf 17114341567)) (node (lf 140752589668512) (lf 738671708118220820) (lf 140752589668512) (lf 140752589668512)) (node (lf 3547567) (lf 1071984262045827152) (lf 3547567) (lf 3547567))) (node (node (lf 88255274378863047984037892) (lf 9298275992726942973982) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012103) (lf 639588118269378572) (lf 15638012103) (lf 15638012103)) (node (lf 128108608659625) (lf 140747824168986) (lf 128108608659625) (lf 128108608659625)) (lf 3244363))) (node (node (node (lf 2214715405) (lf 878288799225069596) (lf 2214715405) (lf 2214715405)) (node (lf 12819243183) (lf 138551887888456) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568553951382) (lf 8560181039900245147660) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566549) (lf 8560181053094384680996) (lf 8389566549) (lf 8389566549))) (node (node (lf 50029859676187) (lf 1008923970718318603) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564839) (lf 1112516660705427468) (lf 1564839) (lf 1564839)) (node (lf 9298167940976811278492) (lf 8707655914397899292686) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1139548161054703836) (lf 15838576720) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 105014032031887) (lf 9150368772665060474908) (lf 105014032031887) (lf 105014032031887)) (node (lf 141300197744817) (lf 1044933531652653104) (lf 141300197744817) (lf 141300197744817)) (node (lf 107598678076773038304280612) (lf 127553281785876) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195163)) (node (node (lf 1368103) (lf 9371972902526925963304) (lf 1368103) (lf 1368103)) (node (lf 1794255) (lf 8191020978444014092300) (lf 1794255) (lf 1794255)) (node (lf 15906726115) (lf 96767761055776) (lf 15906726115) (lf 15906726115)) (lf 3195229)))) (node (node (node (node (lf 548871) (lf 3244397) (lf 548871) (lf 548871)) (node (lf 11879653543) (lf 9150611975841031946284) (lf 11879653543) (lf 11879653543)) (node (lf 129757137707148) (lf 8191075021639542636556) (lf 129757137707148) (lf 129757137707148)) (node (lf 1135037413930598604) (lf 999887084515262496) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7748434236364146507923) (lf 1116999920575774750) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719401) (lf 126458870415456) (lf 3288719401) (lf 3288719401)) (node (lf 6510157849) (lf 9445777877827245113356) (lf 6510157849) (lf 6510157849)) (node (lf 2089207) (lf 129754184122416) (lf 2089207) (lf 2089207))) (node (node (lf 51129505521691) (lf 15436636262) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622837) (lf 806241100255068180) (lf 16711622837) (lf 16711622837)) (node (lf 8265145767599913156766) (lf 8117459183229922230286) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841345) (lf 120952453726276) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 88521357631641) (lf 9298167905236374257692) (lf 88521357631641) (lf 88521357631641)) (node (lf 97926681115943860034904130) (lf 16576544836) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 108203214782563297027211302) (lf 9445804903823055896596) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522869))) (node (node (node (lf 13490266265) (lf 3424633) (lf 13490266265) (lf 13490266265)) (node (lf 15772000419) (lf 116560715481146) (lf 15772000419) (lf 15772000419)) (node (lf 14966972559) (lf 792710504794947596) (lf 14966972559) (lf 14966972559)) (node (lf 1076488969238724782) (lf 8560289137286418513952) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 117110136316053) (lf 1135014320561684532) (lf 117110136316053) (lf 117110136316053)) (node (lf 483379) (lf 138555109113976) (lf 483379) (lf 483379)) (node (lf 16846135515) (lf 6051252710184853962766) (lf 16846135515) (lf 16846135515)) (node (lf 8389615675) (lf 1044931877553176624) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521223348365) (lf 8265096191712208519192) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592303) (lf 1112497970349654048) (lf 4362592303) (lf 4362592303)) (node (lf 8657838173) (lf 6051252713483388846100) (lf 8657838173) (lf 8657838173)) (node (lf 141304224751809) (lf 1071965570347958342) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 2617548835) (lf 8486403080700132130846) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575865442498) (lf 1112518865097424988) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66527500755017) (lf 7305703371390492999706) (lf 66527500755017) (lf 66527500755017)) (lf 3195205))) (node (node (node (lf 112161730035853) (lf 3309953) (lf 112161730035853) (lf 112161730035853)) (node (lf 15906218125) (lf 9298113886230101524552) (lf 15906218125) (lf 15906218125)) (node (lf 51132995510293) (lf 140746884644876) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056403) (lf 11006509092) (lf 2056403) (lf 2056403))) (node (node (lf 2214797333) (lf 13423370312) (lf 2214797333) (lf 2214797333)) (node (lf 516153) (lf 9396215820) (lf 516153) (lf 516153)) (node (lf 105181121531399715726917660) (lf 8117306060842591354894) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 14020102025499227619420) (lf 15838576708) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 86441664369572614550798350) (lf 9371657643955939688476) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819226783) (lf 1112516662316040228) (lf 12819226783) (lf 12819226783)) (node (lf 15504023779) (lf 96766955749396) (lf 15504023779) (lf 15504023779)) (node (lf 3244301) (lf 9445732885811436437596) (lf 3244301) (lf 3244301))) (node (node (lf 99517145063587) (lf 9150422822457658785832) (lf 99517145063587) (lf 99517145063587)) (node (lf 876621) (lf 8707502790911056789516) (lf 876621) (lf 876621)) (node (lf 136904835899593) (lf 891797393983979546) (lf 136904835899593) (lf 136904835899593)) (lf 3178833))) (node (node (node (lf 5436088335) (lf 963877533110681628) (lf 5436088335) (lf 5436088335)) (node (lf 131403519221927) (lf 9150548947436481200212) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510272597) (lf 999876089399083020) (lf 6510272597) (lf 6510272597)) (node (lf 16980582645) (lf 1062939679261327396) (lf 16980582645) (lf 16980582645))) (node (node (lf 85232590957988797898440714) (lf 1117010368419266646) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2023575) (lf 1112519959240359948) (lf 2023575) (lf 2023575)) (node (lf 53332690034775) (lf 9530114062) (lf 53332690034775) (lf 53332690034775)) (node (lf 115457138711704186634747966) (lf 127558113624156) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 7010483411371519295630) (lf 7822320292945868685340) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 141300197695649) (lf 1071955129416925232) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108474425509) (lf 990873288056537108) (lf 128108474425509) (lf 128108474425509)) (lf 3490077)) (node (node (lf 11342766243) (lf 9371981909726180720680) (lf 11342766243) (lf 11342766243)) (node (lf 1925339) (lf 9445399575458545303564) (lf 1925339) (lf 1925339)) (node (lf 16846282987) (lf 8191147090228696973344) (lf 16846282987) (lf 16846282987)) (lf 3211615)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211631) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104984289445) (lf 138550008840236) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449747535) (lf 6493992581253686394892) (lf 7449747535) (lf 7449747535)) (node (lf 9298226494919463764140) (lf 8560181050895361425440) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46731190542357) (lf 13087604776) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362477609) (lf 139653010145376) (lf 4362477609) (lf 4362477609)) (node (lf 12691792315561036808216) (lf 5903624714399380570126) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 8658034793) (lf 96762392510512) (lf 8658034793) (lf 8658034793))) (node (node (lf 18143888187405) (lf 1135043458626453624) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416524441) (lf 1112510064172433428) (lf 12416524441) (lf 12416524441)) (node (lf 9371950412022486253726) (lf 1044913185855504398) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889590881) (lf 130849266335812) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 123705863954585) (lf 9371972895929856196636) (lf 123705863954585) (lf 123705863954585)) (node (lf 97926681115943859833552900) (lf 135805524607044) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108608413863) (lf 720660607338283034) (lf 128108608413863) (lf 128108608413863)) (lf 3359035))) (node (node (node (lf 13423149208) (lf 3187075) (lf 13423149208) (lf 13423149208)) (node (lf 128655344107682) (lf 136351925076026) (lf 128655344107682) (lf 128655344107682)) (node (lf 12396644407632502292552) (lf 8191147079233580695564) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 958563) (lf 8781695102167609573408) (lf 958563) (lf 958563))) (node (node (lf 954862087519248530) (lf 963877535123947578) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1466515) (lf 806222408020246540) (lf 1466515) (lf 1466515)) (node (lf 14698569883) (lf 720654011073822734) (lf 14698569883) (lf 14698569883)) (node (lf 16980599003) (lf 8707854091473201627184) (lf 16980599003) (lf 16980599003))) (node (node (lf 720662262378037388) (lf 9150548914451132366872) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4228341791) (lf 1044933530578911264) (lf 4228341791) (lf 4228341791)) (node (lf 8657838161) (lf 7305631310497920057364) (lf 8657838161) (lf 8657838161)) (node (lf 1157564759124410560) (lf 999920069864292432) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 1368227) (lf 9150539910550412492830) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 1153057310265835630) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731139051561) (lf 8707655920994969059354) (lf 57731139051561) (lf 57731139051561)) (lf 3342661))) (node (node (node (lf 3154370575) (lf 878307490654584856) (lf 3154370575) (lf 3154370575)) (node (lf 130303739076749) (lf 9150548940839411433544) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269653364884) (lf 999876089398984716) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1728691) (lf 129753378816036) (lf 1728691) (lf 1728691))) (node (node (lf 10805780631) (lf 1008922871206674443) (lf 10805780631) (lf 10805780631)) (node (lf 1515699) (lf 891811141905858572) (lf 1515699) (lf 1515699)) (node (lf 139103053766813) (lf 8781388847497343172622) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719085) (lf 120959567364166) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122606352326811) (lf 92369446043676) (lf 122606352326811) (lf 122606352326811)) (node (lf 70922862469153) (lf 16577331248) (lf 70922862469153) (lf 70922862469153)) (node (lf 8634112179769926238370) (lf 8117360107336654782484) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162383) (lf 9445804944504986124382) (lf 3162383) (lf 3162383))) (node (node (lf 125905692598437) (lf 9150539916047970631720) (lf 125905692598437) (lf 125905692598437)) (node (lf 647179) (lf 5903624713299868942348) (lf 647179) (lf 647179)) (node (lf 1117020816129425576) (lf 90170691190816) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3293521))) (node (node (node (lf 5436219405) (lf 1116999920441557020) (lf 5436219405) (lf 5436219405)) (node (lf 11745419407) (lf 9371954912317672259668) (lf 11745419407) (lf 11745419407)) (node (lf 6510272585) (lf 1152998479011381260) (lf 6510272585) (lf 6510272585)) (node (lf 16980549861) (lf 8781641061171104284708) (lf 16980549861) (lf 16980549861))) (node (node (lf 120407194837147) (lf 15033171979) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825639465) (lf 806234502782550030) (lf 3825639465) (lf 3825639465)) (node (lf 69825364418591) (lf 129751902421006) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358887647) (lf 129757271130206) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1318945) (lf 8265096193911231774748) (lf 1318945) (lf 1318945)) (node (lf 1153027620231119008) (lf 655411) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 134706081079461) (lf 990873288056635412) (lf 134706081079461) (lf 134706081079461)) (lf 3326245)) (node (node (lf 15503515811) (lf 98967589650476) (lf 15503515811) (lf 15503515811)) (node (lf 6241787981) (lf 693631312992616460) (lf 6241787981) (lf 6241787981)) (node (lf 1941613) (lf 10737975328) (lf 1941613) (lf 1941613)) (lf 3342687)))) (node (node (node (node (lf 13020446866) (lf 3482023) (lf 13020446866) (lf 13020446866)) (node (lf 128105521225897) (lf 123156980039726) (lf 128105521225897) (lf 128105521225897)) (node (lf 5302181903) (lf 738667310071709708) (lf 5302181903) (lf 5302181903)) (node (lf 69826438291503) (lf 999887084515360800) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83418980840614172431630340) (lf 963877534318641198) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106114751783081) (lf 9150621013826612281444) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376104027) (lf 666610814739972110) (lf 6376104027) (lf 6376104027)) (node (lf 1153058410315284712) (lf 1062946276330995760) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10478164982626875818004) (lf 8264843990133075312664) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1414197357364863026) (lf 1112479278651703328) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 70925010329693) (lf 8191345238716696985614) (lf 70925010329693) (lf 70925010329693)) (node (lf 14167680482238421467232) (lf 1153043558988234820) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 123708011454621) (lf 138548935098396) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217785703672605851654) (lf 135802974240838) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 8781370839695903424538) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522875))) (node (node (node (lf 221195) (lf 3416479) (lf 221195) (lf 221195)) (node (lf 59926672416805) (lf 126456722931776) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698602707) (lf 9395798028) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 792723698934480932) (lf 2007267) (lf 2007267))) (node (node (lf 10268893331) (lf 954870336271843392) (lf 10268893331) (lf 10268893331)) (node (lf 11363716797751741530132) (lf 806232303625043980) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 68725718605909) (lf 8707583856803861233678) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846119099) (lf 8707908134668730171440) (lf 16846119099) (lf 16846119099))) (node (node (lf 990879889489035404) (lf 126454038577176) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8523341855) (lf 1071955128343183392) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490593) (lf 8781370836397368541204) (lf 141302345490593) (lf 141302345490593)) (node (lf 1157563659344150720) (lf 1044957166320730192) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 29140078370853) (lf 125354929586206) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436416069) (lf 6493893502061884063756) (lf 5436416069) (lf 5436416069)) (node (lf 13282196222757367775272) (lf 122056126218266) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3260743))) (node (node (node (lf 13825720463) (lf 13087473688) (lf 13825720463) (lf 13825720463)) (node (lf 61026184060943) (lf 125357748158536) (lf 61026184060943) (lf 61026184060943)) (node (lf 103367511432038389123694614) (lf 1152998479011282956) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131109) (lf 990882084149559332) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416458905) (lf 14228676692) (lf 12416458905) (lf 12416458905)) (node (lf 2023609) (lf 990890333708189708) (lf 2023609) (lf 2023609)) (node (lf 139103053717661) (lf 792711605111881742) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345131228) (lf 140750776959046) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 122606352326799) (lf 94568469331996) (lf 122606352326799) (lf 122606352326799)) (node (lf 11806492703664705503264) (lf 1112497971423395888) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 59930430971973) (lf 9932668948) (lf 59930430971973) (lf 59930430971973)) (lf 3277077)) (node (node (lf 1026915284316102818) (lf 9298167911833444024360) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1679555) (lf 666609715228344332) (lf 1679555) (lf 1679555)) (node (lf 7449976939) (lf 8191093047033168429088) (lf 7449976939) (lf 7449976939)) (lf 3211609))) (node (node (node (lf 1812111379) (lf 878297595452440606) (lf 1812111379) (lf 1812111379)) (node (lf 16040452239) (lf 123159664394326) (lf 16040452239) (lf 16040452239)) (node (lf 5839069209) (lf 8781641047976964751372) (lf 5839069209) (lf 5839069209)) (node (lf 16443547829) (lf 9445777891021384646692) (lf 16443547829) (lf 16443547829))) (node (node (lf 837756402579759250) (lf 1135030264486920288) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362543129) (lf 98415820701710) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862871) (lf 78070694838286) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445881521099734106334) (lf 140753327095916) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 4362346527) (lf 9298113862040845713436) (lf 4362346527) (lf 4362346527)) (node (lf 565315) (lf 16577691740) (lf 565315) (lf 565315)) (node (lf 1099008066820260004) (lf 8191345242015231868948) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3440943)) (node (node (lf 57727649128485) (lf 109962706092076) (lf 57727649128485) (lf 57727649128485)) (node (lf 7315497029) (lf 9445426597056309575692) (lf 7315497029) (lf 7315497029)) (node (lf 68726792429613) (lf 122056528871456) (lf 68726792429613) (lf 68726792429613)) (lf 3539301))))) (node (node (node (node (node (lf 90119) (lf 3309929) (lf 90119) (lf 90119)) (node (lf 10920940896786848227364) (lf 123156845821996) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 15906611405) (lf 7305631306099873546252) (lf 15906611405) (lf 15906611405)) (node (lf 110016824868412175078228012) (lf 891800691847757856) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14161191059) (lf 1026927928028200990) (lf 14161191059) (lf 14161191059)) (node (lf 26941189365801) (lf 139652339056726) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120868937) (lf 9445732841830971326476) (lf 8120868937) (lf 8120868937)) (node (lf 974951) (lf 120958090969136) (lf 974951) (lf 974951))) (node (node (lf 1286173) (lf 1117018065000661092) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 1112510063769780238) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612319) (lf 1071934784022282254) (lf 140202699612319) (lf 140202699612319)) (node (lf 2105473) (lf 1062958370958917700) (lf 2105473) (lf 2105473))) (node (node (lf 4362346521) (lf 8412724189696705167388) (lf 4362346521) (lf 4362346521)) (node (lf 1728707) (lf 17181892736) (lf 1728707) (lf 1728707)) (node (lf 61029808365639) (lf 9445732846229017837588) (lf 61029808365639) (lf 61029808365639)) (lf 3424565))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 12550791341) (lf 139649654702126) (lf 12550791341) (lf 12550791341)) (node (lf 16040714439) (lf 8781388846397831544844) (lf 16040714439) (lf 16040714439)) (node (lf 140203773452463) (lf 8560280130087163756576) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339626131) (lf 1008913530995081268) (lf 99516339626131) (lf 99516339626131)) (node (lf 105564995961000) (lf 9298276031209849946212) (lf 105564995961000) (lf 105564995961000)) (node (lf 6107586587) (lf 6051225688587089690638) (lf 6107586587) (lf 6107586587)) (node (lf 2056315) (lf 8707755012281399296048) (lf 2056315) (lf 2056315))) (node (node (lf 86322065875085) (lf 8265042148516679974936) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004372998078618) (lf 98417028661280) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329681) (lf 8707908115977032499214) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358969537) (lf 999907975236288582) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1008911880453079192) (lf 8264898036627138740254) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 963883583378350274) (lf 135805658841168) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 66527500755045) (lf 8191093043734633545754) (lf 66527500755045) (lf 66527500755045)) (lf 3522881))) (node (node (node (lf 11544002701) (lf 3408255) (lf 11544002701) (lf 11544002701)) (node (lf 15906250925) (lf 8412670170690432434248) (lf 15906250925) (lf 15906250925)) (node (lf 6241820741) (lf 127552744914956) (lf 6241820741) (lf 6241820741)) (node (lf 2023635) (lf 8707655926492527198244) (lf 2023635) (lf 2023635))) (node (node (lf 14429708439) (lf 1116999922857476160) (lf 14429708439) (lf 14429708439)) (node (lf 1098979476296319140) (lf 1112485874379390988) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725718556701) (lf 738668408778031118) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889492573) (lf 14764703812) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 52228882915351) (lf 8412426952121298173980) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325103) (lf 135800692441124) (lf 12819325103) (lf 12819325103)) (node (lf 140752589652128) (lf 8117306064141126238228) (lf 140752589652128) (lf 140752589652128)) (node (lf 3383707) (lf 1071986461069115472) (lf 3383707) (lf 3383707))) (node (node (lf 88255274414891845003001860) (lf 8412499016312405999656) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15570903238) (lf 8117206980551277395980) (lf 15570903238) (lf 15570903238)) (node (lf 136904835915977) (lf 84667764604954) (lf 136904835915977) (lf 136904835915977)) (lf 3260747))) (node (node (node (lf 3288457229) (lf 774704900767711243) (lf 3288457229) (lf 3288457229)) (node (lf 11879702671) (lf 139651399532616) (lf 11879702671) (lf 11879702671)) (node (lf 1108003719927611542) (lf 8781541968785162420236) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566517) (lf 8707755005684329529380) (lf 8389566517) (lf 8389566517))) (node (node (lf 85231410240267290920763402) (lf 1008923977362178134) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564823) (lf 1062947927746248716) (lf 1564823) (lf 1564823)) (node (lf 9298154428528259072156) (lf 8781442890692871716878) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1153060609204256988) (lf 15972810832) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 122606218076303) (lf 8412553052910864777244) (lf 122606218076303) (lf 122606218076303)) (node (lf 141300197744801) (lf 1112516663121346608) (lf 141300197744801) (lf 141300197744801)) (node (lf 107598382910851810972958756) (lf 129752305074196) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3244315)) (node (node (lf 3154452519) (lf 126455112319016) (lf 3154452519) (lf 3154452519)) (node (lf 1925327) (lf 8559955859918876213260) (lf 1925327) (lf 1925327)) (node (lf 16846266603) (lf 792721499911225376) (lf 16846266603) (lf 16846266603)) (lf 3244381)))) (node (node (node (node (lf 286731) (lf 3309933) (lf 286731) (lf 286731)) (node (lf 15637749927) (lf 9298185928430976794668) (lf 15637749927) (lf 15637749927)) (node (lf 1695823) (lf 8560009903114404757516) (lf 1695823) (lf 1695823)) (node (lf 1135037413930598572) (lf 1044923081460056096) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1220629) (lf 1144021518340046878) (lf 1220629) (lf 1220629)) (node (lf 4362477615) (lf 9298194964217533874272) (lf 4362477615) (lf 4362477615)) (node (lf 8120967193) (lf 8781713105571002810380) (lf 8120967193) (lf 8120967193)) (node (lf 2023655) (lf 130853695766576) (lf 2023655) (lf 2023655))) (node (node (lf 15944730714125) (lf 16644595832) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526441) (lf 1112485874916261908) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161194654) (lf 8191246159524894654478) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023808609) (lf 122052099571780) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 106113677910173) (lf 9371954881531346681884) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926090784102505085681668) (lf 135804584968260) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777123) (lf 6051252716781923729434) (lf 131407277777123) (lf 131407277777123)) (lf 3359031))) (node (node (node (lf 1376408) (lf 3449251) (lf 1376408) (lf 1376408)) (node (lf 102266259734690) (lf 9150539925943575281722) (lf 102266259734690) (lf 102266259734690)) (node (lf 16040714383) (lf 7305703363693911605260) (lf 16040714383) (lf 16040714383)) (node (lf 1144045712696787118) (lf 8707863089876363362336) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 810733705035423890) (lf 1144021519816441908) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1482931) (lf 139654620758136) (lf 1482931) (lf 1482931)) (node (lf 14832853147) (lf 6493974567954688507918) (lf 14832853147) (lf 14832853147)) (node (lf 8523833403) (lf 1062946276331094064) (lf 8523833403) (lf 8523833403))) (node (node (lf 121506840682645) (lf 9150539907251877609496) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362592287) (lf 98417028759584) (lf 4362592287) (lf 4362592287)) (node (lf 6510321697) (lf 6493974571253223391252) (lf 6510321697) (lf 6510321697)) (node (lf 141304224555201) (lf 8781650087062056714310) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 11208532131) (lf 109961766567966) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 1112518865231642718) (lf 1646665) (lf 1646665)) (node (lf 66527500754985) (lf 792718202181648410) (lf 66527500754985) (lf 66527500754985)) (lf 3227973))) (node (node (node (lf 112161730035853) (lf 117660831105035) (lf 112161730035853) (lf 112161730035853)) (node (lf 97318390243469) (lf 8265105225299742343240) (lf 97318390243469) (lf 97318390243469)) (node (lf 134155184283858) (lf 891789696731480076) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056371) (lf 120957285662756) (lf 2056371) (lf 2056371))) (node (node (lf 10330428900450345598996) (lf 1117002671837872200) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 466983) (lf 16577036300) (lf 466983) (lf 466983)) (node (lf 105181121517887267174711324) (lf 8191093037137563779086) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 141304224768237) (lf 15972810820) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88521357615255) (lf 7822176177757792567324) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325167) (lf 1112519960850972708) (lf 17114325167) (lf 17114325167)) (node (lf 15772459235) (lf 792714902841458708) (lf 15772459235) (lf 15772459235)) (node (lf 3260685) (lf 8707908158857985982556) (lf 3260685) (lf 3260685))) (node (node (lf 99517413499043) (lf 109962437656616) (lf 99517413499043) (lf 99517413499043)) (node (lf 647235) (lf 8781289767206029213708) (lf 647235) (lf 647235)) (node (lf 136904835899561) (lf 1044919782925271066) (lf 136904835899561) (lf 136904835899561)) (lf 3211601))) (node (node (node (lf 5436219407) (lf 1008913529384468508) (lf 5436219407) (lf 5436219407)) (node (lf 105015240155279) (lf 8412724220483030745172) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167561) (lf 1044912086343876620) (lf 5839167561) (lf 5839167561)) (node (lf 16712114405) (lf 1071946878650286116) (lf 16712114405) (lf 16712114405))) (node (node (lf 85232590957989897410068490) (lf 1135024766928781398) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361316282518) (lf 1153057303689166860) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701911) (lf 120955809267726) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457138711704186634616894) (lf 129757136912476) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8191210140627843104918) (lf 8265042150715703230492) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197630113) (lf 1112519961656279088) (lf 141300197630113) (lf 141300197630113)) (node (lf 130307497681061) (lf 999880487445495828) (lf 130307497681061) (lf 130307497681061)) (lf 3440927)) (node (node (lf 11745435815) (lf 136350717116456) (lf 11745435815) (lf 11745435815)) (node (lf 1053962173398220994) (lf 6051225687487578062860) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1958123) (lf 8560081971703559094304) (lf 1958123) (lf 1958123)) (lf 3244383)))) (node (node (node (node (lf 1335443) (lf 3244399) (lf 1335443) (lf 1335443)) (node (lf 12416524453) (lf 8486457132691753697326) (lf 12416524453) (lf 12416524453)) (node (lf 5436465167) (lf 90169349013516) (lf 5436465167) (lf 5436465167)) (node (lf 1135037413527748780) (lf 8707755003485306273824) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 46732801155093) (lf 1144021519011135528) (lf 46732801155093) (lf 46732801155093)) (node (lf 11215908654132681343016) (lf 9298276029010826690656) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12691900407449786155032) (lf 6051198666989325418510) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 113643749955258445950943288) (lf 990888681219326000) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129505521685) (lf 1144050657881211000) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622825) (lf 1112518860265586708) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 1062927584633421838) (lf 1843297) (lf 1843297)) (node (lf 70926889590849) (lf 999920069864292420) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 123708011454623) (lf 126454307012636) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 130853897093188) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 7305631313796454940698) (lf 131407143526599) (lf 131407143526599)) (lf 3391803))) (node (node (node (lf 13423149208) (lf 3219847) (lf 13423149208) (lf 13423149208)) (node (lf 128655344124066) (lf 9150485886046581620800) (lf 128655344124066) (lf 128655344124066)) (node (lf 5839167571) (lf 8560081960708442816524) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 8781713116566119088160) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 954862087519273109) (lf 13087752250) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1482805) (lf 1112467182681440268) (lf 1482805) (lf 1482805)) (node (lf 16846119067) (lf 8117288046444081840142) (lf 16846119067) (lf 16846119067)) (node (lf 16980598971) (lf 8781641067768174051376) (lf 16980598971) (lf 16980598971))) (node (node (lf 990879889489084564) (lf 123155503644696) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8523341883) (lf 1112516662047604768) (lf 8523341883) (lf 8523341883)) (node (lf 6510223393) (lf 8117288049742616723476) (lf 6510223393) (lf 6510223393)) (node (lf 9482770506747171569856) (lf 1044956066809086032) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1859747) (lf 8412724190796216795166) (lf 1859747) (lf 1859747)) (node (lf 5436416071) (lf 5460875833932270125068) (lf 5436416071) (lf 5436416071)) (node (lf 66527500509225) (lf 10335322138) (lf 66527500509225) (lf 66527500509225)) (lf 3162439))) (node (node (node (lf 81605370723245044522893318) (lf 954870333587488792) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1062946280693858444) (lf 123158724870216) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134155184283796) (lf 1044912086343778316) (lf 134155184283796) (lf 134155184283796)) (node (lf 9224480056518695862450) (lf 130852890460196) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805780629) (lf 1008922877850550356) (lf 10805780629) (lf 10805780629)) (node (lf 1564857) (lf 1112497969007476748) (lf 1564857) (lf 1564857)) (node (lf 139103322218709) (lf 96766553096206) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719069) (lf 122059079008326) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88521357582479) (lf 9150341751067296202780) (lf 88521357582479) (lf 88521357582479)) (node (lf 11806208975238511067168) (lf 98418102403120) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1876069) (lf 8560081965106489327636) (lf 1876069) (lf 1876069)) (lf 3211535)) (node (node (lf 125906229469349) (lf 8265105207707556298792) (lf 125906229469349) (lf 125906229469349)) (node (lf 876635) (lf 6051198665889813790732) (lf 876635) (lf 876635)) (node (lf 1117020816129196200) (lf 738678304382681120) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3162451))) (node (node (node (lf 5436219425) (lf 1135014318951071772) (lf 5436219425) (lf 5436219425)) (node (lf 16040452263) (lf 125358553464916) (lf 16040452263) (lf 16040452263)) (node (lf 8120967255) (lf 8191345237617185357836) (lf 8120967255) (lf 8120967255)) (node (lf 16980549845) (lf 8707863092075386617892) (lf 16980549845) (lf 16980549845))) (node (node (lf 102814874558611) (lf 15033172035) (lf 102814874558611) (lf 102814874558611)) (node (lf 3825639449) (lf 806241099852414990) (lf 3825639449) (lf 3825639449)) (node (lf 105785658228184424664186958) (lf 130851414065166) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358887615) (lf 130856782774366) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2214846493) (lf 8412670146501176623132) (lf 2214846493) (lf 2214846493)) (node (lf 1153027620231053472) (lf 1466448) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1099008067021611234) (lf 1044916484390387732) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3424553)) (node (node (lf 15503581351) (lf 8412580083304722071596) (lf 15503581351) (lf 15503581351)) (node (lf 7315529805) (lf 693631313797922828) (lf 7315529805) (lf 7315529805)) (node (lf 68726792478821) (lf 108862389141536) (lf 68726792478821) (lf 68726792478821)) (lf 3514795)))) (node (node (node (node (lf 1409392645) (lf 3359091) (lf 1409392645) (lf 1409392645)) (node (lf 15637815465) (lf 125356003328046) (lf 15637815465) (lf 15637815465)) (node (lf 7449862223) (lf 8117306059743079727116) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538450182222) (lf 1044923081460154400) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 83418980840616371454885892) (lf 13087653934) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106114751766697) (lf 9298194966416557129828) (lf 106114751766697) (lf 106114751766697)) (node (lf 6241869907) (lf 666610815545278478) (lf 6241869907) (lf 6241869907)) (node (lf 9445854497302812360888) (lf 1071953475719954480) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10478164982626875817996) (lf 7822131139562495524888) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11585104751532957909018) (lf 806241101060374560) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690051105) (lf 8560280120191559106574) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304359002361) (lf 1062977062656868420) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 123708011454617) (lf 139648446742556) (lf 123708011454617) (lf 123708011454617)) (node (lf 98531217821735768159698950) (lf 127555362160720) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076843046387410583718) (lf 6493992588950267789338) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3350935))) (node (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 136352327729216) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 108861046964236) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 7305703376888051138596) (lf 2007251) (lf 2007251))) (node (node (lf 10671562903) (lf 963877535526600768) (lf 10671562903) (lf 10671562903)) (node (lf 93091568007182266614972436) (lf 1112477078286237708) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 68725718605853) (lf 8781370833098833657870) (lf 68725718605853) (lf 68725718605853)) (node (lf 9372081034554964132026) (lf 8781695110963702595632) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1302559) (lf 7379409283991684235292) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 1112519960582537248) (lf 12953575611) (lf 12953575611)) (node (lf 141302345474209) (lf 6493992585651732906004) (lf 141302345474209) (lf 141302345474209)) (node (lf 3162371) (lf 1071978764487606352) (lf 3162371) (lf 3162371))) (node (node (lf 55528357437477) (lf 126454441230366) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729796874309) (lf 78074720927756) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757233557544) (lf 127553684439066) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3293511))) (node (node (node (lf 13825851535) (lf 1116999920173121560) (lf 13825851535) (lf 13825851535)) (node (lf 11142112670088899641358) (lf 9298185943824139583560) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 122609976631495) (lf 891789697402585100) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131093) (lf 1071946878650187812) (lf 8121131093) (lf 8121131093))) (node (node (lf 828750302635278484) (lf 1117009268907638868) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564851) (lf 999897532962947084) (lf 1564851) (lf 1564851)) (node (lf 9298167940976811344076) (lf 8117360104038119899150) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1153060609606975724) (lf 14764703824) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 122608365609119) (lf 9150359765465805717532) (lf 122608365609119) (lf 122608365609119)) (node (lf 96718788228421268019740704) (lf 98418102501424) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 59930430971941) (lf 9932767252) (lf 59930430971941) (lf 59930430971941)) (lf 3326229)) (node (node (lf 1026919682362613922) (lf 125355600674856) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1794253) (lf 7305577262904345001996) (lf 1794253) (lf 1794253)) (node (lf 7315742819) (lf 8560027928508030550048) (lf 7315742819) (lf 7315742819)) (lf 3227993))) (node (node (node (lf 5570207763) (lf 878300893987373086) (lf 5570207763) (lf 5570207763)) (node (lf 131403384938639) (lf 9150593984532266614870) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120885273) (lf 9445723834631716569100) (lf 8120885273) (lf 8120885273)) (node (lf 16443416757) (lf 8781713118765142343716) (lf 16443416757) (lf 16443416757))) (node (node (lf 981871590655615122) (lf 1144037463741677664) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120705081) (lf 891811142040076302) (lf 8120705081) (lf 8120705081)) (node (lf 123710025162911) (lf 990869989521653774) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445881521099734106302) (lf 140753461313646) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6509830175) (lf 9371900838335818137628) (lf 6509830175) (lf 6509830175)) (node (lf 581699) (lf 15839158380) (lf 581699) (lf 581699)) (node (lf 1099008067021611172) (lf 8560280123490093989908) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3178801)) (node (node (lf 89464347826477860678582308) (lf 9150485875051465343020) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5167947789) (lf 6051252709085342334988) (lf 5167947789) (lf 5167947789)) (node (lf 13429788191944845590604) (lf 127554087092256) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3359079))))))
set_option maxRecDepth 524288 in
private def p31425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b1c3638ed0a18b0ac47b747e98fd220643d850c382a2417a35cc6b90e0108a611483eea18309e417750bf816604ea193c2b106920c9a85ec27d1ed942ee0b38fc6a1731a2c4eb50b785620c9a85ac0272167112c1c750b18a5a1332857c249215b06c411a44678d22119a401c82f100542ae0d281a306220dca854c311005d429e10b909f81b600ba832d06508221074676841b213e3b9a410c8210c6d42962f7862ea14700bc12c81fb052d428613e80608ee31fdc3b8509f881e41b25e2cbc500e232d284ec52f099540d605f9034a137132c3f287cea133059c82d480b901620dc3e7509788b2125284ac075187d1a0634086568eb7209c3ad50938ec620d43d550918362077a847c3890be20fba813c4a9204d4036348900c8bd717b42f58656a11b0b04177508b9e5e3cb420f8f269e5f10542098f2ea0cb4194769508998be019c685508789660402842c1b7046d411629e90448df71bec28850838cda1b92840c249009d41fe1c48656a0fb17bc1f7507b84923f4a83cc1b103b540560919015009141de1888370a0eb1474266507381b60bba80ac3df01fd0f561ea83d1202941c606b8030a0d706c4835506f8f3e1d4a832c41719d64194209906f02ba3b5a837c415081e01dc70c906d84fa017a3f2c8370fc941ae12481daa0d312a437a85390a21419e13e85ef1fa5419620b8ceb20c7103c02e50618cee1b7a82fc0850dcd41762f78236a0b7021425980fe9f8b10247e250598d221a3428a505787be0f6c82ac6910d1a142a829c3e104ea06d41184e7f8aba158473f505185c2194c2ce504f87c20f6c2c8862ca09b085c01a4fbf9f7e0e42825c27300bd1da640c8768a09306c412b5047836208da822c6f50a21410e2958bc6a0830f841ed85910c5140fe0d881dca07b0d9c1b682eea0770f7481cc2b5056600727bccf790c09389629585371c493d062958c768f031fcc3c04f3b82ba143279acf351e7614842958f4c9e773cd479d85191e813cd629185350a5a3cd281bc22101b600d27cdc4071f3540d60198031062a037a819c15702b60bba818c405003e010c7bc8602901f1fcc40745138a260f94287502f818a11927f0c68d06963f82380c68d0e0140b635b86dea0570abc054830b059140a616d82d702e5409e29d84e48f971f2c1ec5025a0261f3a811c34506e51a8634586a088af1a2c22b46a58d161a92810c30f005d407e41b880a9f1f1a2c7c74fe39fc60af280ec3191f1d0c7e15680e3063d2116156831e90872114421501b977a01cc66e5019894a05240745017833a0dda80ac07d01d1404e41b87aca02303a4807cf7b0e91115e2e98456a01b10ec233500b8ea61e7c3da50098fd620d43e64787905e1e1a3cac8450f29401e64c8d5300d22f62802c0691c1134ae0898d2a9d4b3ab475283b11d35400e0f8859ea00315ac32b4fff8d16173c34f478d815a13823a2c7450f190af615582bc9ffb1a3435886fc9ff70abc183867905913fc67f882048ef320743bc4ff98f4a20b6417882c9fef1aec37f4ff58cea1b827f9c6b10dbd3fc63bc881d10613fbe157830705913fb63c2882a9a5334a40898d609fd71ac437047a78e8a1e9a7f4c54d0aed3f9e345866f1fca0b6434f481f8d1619cc186869e8e8f1d1c40f86369fcb15342cf4fe38f461e1641e87849fc31aec380478f8e8e1e3c16947778f4a20bc3bb47ff908a1ffa7efc64f05dd3f76358865686af1e841ab476181920bba3a1c7430ec13f6e158868d0d76195a163c2af058d0b2e15782ca9fb31ab418ec2ad06393f5e2f48fd29fab04bc0d44fd3836208c27e8c1af03f13f3e3d88fcd90321d72373c4af01fd0b1615782c48dc71b9c31d86e29f971a44060843b08c93f26345866f125d2abe33b86e493ab1a2c4ea457f8d1e07d42a9859c8af315e431e857e86f7111c2258ca086ef0dec16b8376947f28fc556870d155d3f1e04280fe9f8b04c40244fc38cf615da7e0c12d00910dae1b5836505dd3efe3d985bb0e831d044034fbd84aa3eee205804a9f7320347dbc8270f5d3ed617283729f67102409980489f630c4c3524faf8f5a20dc3ee477d85a61df4417879287530e141d44fad8d16115e18b86a488a3114431f84569f5718ec326844e93b7093c02549d983e21682497c3170d4524b6496892f126a11b449c49d786321a924eac3190d4527464e889d913b611b44ea49d193a2275c23889d293a311dc24189d0925b24ac4988471125924ae23b848312553ea6337869c9f4f017402f80330062031c1a683151ee13e96134862c9f470ff42ae86029f430c1c1ba4f9f90321fa27cec37d07fa158c01483909f3717a41f74f998bc60fba7cbc0d7015d3e563d987738fe61dca7c9c4b10cad3e4625983ee9f1f19b43504f8d805207f42b081c49f17099c02f4f89843e00ca7c3c31504453e1641a87b69f070b4c3c188450f1d3e0610980329eef0d443588f769eff20d43aa4f7d81aa0bba7bdc8350ec53de640787f30ea13dde34685010e421c027bac0a300393dce21586309ee31a3c0f882ee9edf0d2c35d83269edb10bc0314f6b8622066406f4f698d1a189c7b3c1f70b453d9655585ab13dd3d8e2d48a629ec307c42ce4f5f83e2172c1d2859e83870bcc15581c305752a3654485a715193d7606084649eb70bcc1ac4f598a9216227abc1cb0039) (ReplayFast.packedGroup 6 0x3d9a2d1c68f0b45166e347859a838719a40e14f618d1e3d822cec68f0b39168634785a087570e141d543a7870a0e9a2aac3890aa93d7e3488f5e9ebb1a447ae44638d22118a235c69108d51196348846488d31a44234427f885e09fa324c64920a13f5e1258fd69f93173c7e447f184ce054403083e71fa5022e742808b21e51f762148f8a8ec720643f8471d8072043c03e90110085022e772840501163b4c742871d020e201c6af801f021e36e43d78e4d04823b143b18ee51c9a3b142b1837d095e0e145bd8b7721d6176c2ee8ee7084e09a41f7904f1dc61f74134837d03f63efc2c0862c8fbb00bc06e80d50fba005c0da86e702a60bba3eed05d06420bbc2cc81f88457005c11581028f5f357c00f8213006600bc1d783c501ba3b14771837d0fba1ebc413880d123a3e8c2ed85dd1dce09a4877c2431fa524765bb8239036207740ed867d0591201e772840501ae00c401783af078a07ec1098ec51dc639341be80230aba09041c8891d0f6606a43f9853f100e43b677490e98d2a16fa871c1db0cfa3fba86cc42707dd264625690d88e3b28dc38e875d875e1d74762471d9322357c00f8ee5080a00e41c28ec50e3a0df42258079071e1ebc413874d0086090472690e1836200724c8cee501ae00bc109821f1c9a15e47628563132128de092812f1b72357c03e8ec50e3a1d8e1d7875d878243b238ecec506fa007c77284050072112c1c787af0f62209c40c874d0eba010c04f823904820adc726821320f1022e7428b7b16ee43c4620871d19da022c08390b31abe043c6dc81510dce016c044826f04d60bbc3a9c0dd043600ba045cb7b16ee1d4c8598d5f01161d8c51b408b96f62ddc0a884af02023dbc02e86e70a7e14ec217808b205e3ba47708fe11dce116c3758984a167035c3aac02f043608348198755034128de77290f11882101401c837f003e3b1451b855d0ac63b8c726821f109a010c80587dc8ea71d8c77290f1188204940978d5f1d8a007c202803906fe1d4a7fbc3db07ca13827b7c1510dce0694044836306d2016c79dc26b05dd206e3f9881a8ea728dc2b18e4d109a010c3a9879f0f6a42ca426c239109928de20280390722275c3d78e4d104e09043a6804293af090c426c267036208bc7e983e70be60c9c03048138dd6188a3dbc45908b63b8421684a90a763cea3d6c42f20951d56819829d00b51c7638e853f1d0a0dbc015837f1dca101476280230ec61d5408381a50352035c6af810f089636e41c781550f563b8441a845b10991d8e1d98ec48eab3b1429f836f005600ec1bf8ee521d23b8c10f82a70ec6096441a87550f6e204c1cd845908b63b8425490fc8e3b01441cb8e851dca1c7408387ad1882102487747ad9d8a01441cb8ee50e3a3a141d98ec5004600ac1bf8ee50f5a087c3ee87ab106a1edc1cd845b12de14ec77047dd87fa0e3c22587dc92df041c5bd845908b63b84254850f1b72043c3eed0f71abd143e0aa81a50a1a143c080836308563fda3d6cec500463b941fe81071dd200ac1bf839716f63b8c2ae83910f5e1ecc3d587ad104e1fcc41a8837101a201c3db87dd07360e7402084590b0a182477386c1078e1a5422d85bf1dc207ec254853b085600dc271850d0196275c221819309321c6451b491d84260a7c2bc8a0a8e970d8c13882a68e3b1c7466b8cf90e9643c45df474b99da0fdc1bf803919d20ec40118535086a1f3c41b874b0f5a010c1c882390482155c6628213207d1c76870896f075e00ac1bf871d07ee01a47e28c3d189a0f1c10f90e3086a1f3c3e68837106a1eb43db839b08b6311429d891d071e009c87b8bda923b112c2398bdb025e035c48e471d92de43cc76283af005600ec1bf90e91dc6087c3b188350e3a21363db839a8e3b0dfc01d8ec50ec620d43aa802b08b61c74770476380460ff43a487ab00860e4411c82410aae40fc726471d8a7612a422c8ec500460ff47748b770076204c87e825900aa43e43b183db07c2143428581550dd23dbc38e8043047208ca38ec7510ea61fcc3cf884d0f6a0e3c221847108da138c360871ca1fb00ec02b813f0a1a143c21586e91dce43ee2ee8622a1f314ec2548ec507fa00ec02a8763204e138433b86df0c9a114c87bc0d7005d1d8e12c87630e7e008c092812f1b72357c03e844b01ce00541c7831b03561ebc413822f0e9a08e402150e980460ff41bf855d07221ebc3d58827106a1d343db804321d20e7287ac42b095214ec286496f92de438674280691f8a30aa4b7d0e112de43ce62090f1881204c4877c245009943ae1c890b59f72180a4b7c02b21c20dfc1fb83b71f8a30f462690e3086a1f3c3e68837106a1eb43db839b08b6311429d896f025e42d45ed50e1a1c200ec0348ec521d643b67c48ee2a1d70ecc011840506fe157434a83910f5e1ecc41387f30e9a201c02185b921d308e412085851c9a3b9c873c1b121b943962258d5ea1c714d462050e180d23ba286fc21f006d43762f78269046109fe13f805ea1b7058417750d98956195a845d08b0832106c79f50d786220c1c05950d584420bba841c73921061cea3b2c8370ec9434e13e90a4a0cf09248335085802e02ca2f8c5f1210943460b3805ca19f433c6018bf3021a310a867d0cf021604646dd50cf9bf6044c6c950cd906e1d2a865c38707dd432611c8fa2a18f)) (q (ReplayFast.packedGroup 6 0xda433f802f04260b1a48ec40521fa0904726821321ee090472681b1047207740ed867d123a3fbc06e81a081b3177420280390ea21d2440780d90c0a1b1c774853d222103663a8881b0bba101401c911304b2098c132862300820362881c49d0f2103663a78f9f0a2e17745bb8b7516f22dec8878d5f01b2440c6dc80851f8e02c424d84430995440e3a78f9f0e92128c88a84cb099a1ab419b86652205443e28b910f1dc2127488bc4490995444e1208e4d036208e43a4840500723f4c11783ed0636444c6af8fc71b72044c88acf7b094603b4009c0130f21444e3a78f9f0e92101401c811b221e4446770849d0f220df4762510f8a2e14f477486c708921342886c4a300fa03b2882cee5080a041c0cd91052202442e02180231d8944262c2839ca20f0e74310881b0f7d441608385171dca3b9c2ee808b1dbe101401c87510e921d3c4078f7b1f3e441430286c71dd214f4770849d0f22132c00984491046357c0908db8a20b066c7729101848243fe41a8e4c900f084c154439f81163b7c77291011dca101408390ff020e3b9c1cf8ed31dca17740458edf080a00e45bb8b7b0ea21d243a6880f10361d6c40386050d8e3ba41b781a70196035406b80dd1abe007c224809b00261e4424d849d1dc2109428886e90df2188c30f901905de09642c081b503f1440e7bd84a30f220e0c009838101da18dc3ce831c900f201c772439f9dca022c76f839f2203068c0d280d706de357c77486e302361b1c296898ca0b7044c08d8db920b6357a1cfc405020e0e7c87fc80721fb010c00f80211abe43e672689b981ae20d6109802e900f08e41208e4d042606c40ed81dd0cfa0f56815802e873f041c015837f050a1774202803902ea2dd45bc87510e92203c40d8f850f22128c250849f093a36e477081211abe0e7c2c385851dc60f5441386050cc61b1c25d86371dd21e9c1b78a3913720cbc1ae43d5847209047268215123a0da4154439f8c3e0e7c37484590a250f3e80c90f68117022c20783cf07aa33b43d7c15d1dc2107c8368ee687ab3cbc41a8ee5080a022c1e883cf027e108477081551b721c746af841d1da60f5440343cf8116103c8228f2f01161084770841d1da614ec20784a90a1a11842118ee70df620d41e983cf07aa3b945bb8b7b100e40646af87af0066007c72683af146e40bc76250f3843e00ba834d01920d143ae09f815f02a63b846dc90e7894a1c72869c0bf01ba0d34868c26305dd430e11c824121ce393206cc0d101b20bba834c2ef04da0a9a7b6d0bd19d9284e2b6858f0aa91ede1398f6c81170f547728405007e2ddc5bd883501160a148348ced0f6e05446dc883d1abe035c01781ed2066088410b830f062e3b8c12b81a90a7e284c77441ed850a07bc10581ed00be095c543c3e704611ede8348ced07aa3b94202803916f6430c29f853b1dd23b8402e83e5085e10a402d8ee71da609642ee86eb06fe1edc31188150f8212946dc86e7020240447f08a86a18741a467683d516ee2dec0d181a501ba035402d834104ea0bba845c42900c541a6033808a94271a545095051810a02c2827c59303f141262f7905d209208ca822c05d19d916462c883a8a0630f1401b5019841a086c1774fbf8896026a7b1c42900b93d66133805a906f085415443d5825e357c0928db9003e041c7728405106a010c3a48f7b106e3a147ac840f07aa04fc02e806719d93d660838ee5080a04bc6af801f106a010c3a481251b7200e47ac8ced107a0174216842f08523b847738ed3094a17747adc37f0f213d6641b8f2f80ce3a1251bc5631d8924ae1c290e0907b04fc0ae871d10771294770480190021f843664837820e28da41acee50472090411f8e4d1d0a022c0d8840f21ba3b9c20f84231dc233b40ae826700c520be1be8fbe904f00e4818471d803e1c723f8c2430fe1209621590448df710ac37d4823807a4062410c48f12551a1e3438f588b171a1c2c5458d8d0e16322c4c6870b110e3e1be838e87270df41c9439586fa0e521c6c37d07190e461be839088bb1a2422e46978d061a5a377c6850ddd1bb634286ec873f0dfc1cf40ef807a03ba073c03d01cd03b601e80ec81d700f4075439986fe0e621cec37f073920762d38f6281d300f407442bb85560aea15fc2ab057d015e01d805687370dfc1cd481986563d6a021c0390085201609090c28ff71f1484547f9885e434a3fbc42d21a11f162088f2e8f5310ac834479d8f521e723cfc82f0f890b4e41782d28eeb1e7c3ba476b8f3e1daa3afc79f0ebd1f0641b87c08edb1fdc3b647f3903a1fea3f5c83d10411f8641e883a8f2f20f43cb454b8fe6152a3efc8190fc11f5e41388048f93209c3ef47bb904e1eea21cc83508711e4641a8790802b20d400a47c7906a1faa31bc8250c6d1f1641186368a971fe42a544398fae10e21ecc7c707b11f0e3e283d88f831f0c1ec47938f920f623c8c7c107b10b4e3c982d28e7f1e4416940158e7e0052817c3fd21d54076345901ca0071a3c8015011887e40ba7ffc3171ffd3f9e2e08fe69fcb1a3c7f24fa98d163ea27d8c68b1f6124be345892e93b31a3c4ec43ad870a0eb237ec68d0df91c1634687048dff1a3437f4441870e1102351c68b0d451a7e345869e8d3b1a2c34e47038d1a1c0a046c2b501190b2615782c88b3f1a3c2cf4f678d1e) (ReplayFast.packedGroup 6 0x177487f8edf106e33b40098c411ec63b4c1bf910b0ebe3b14888840121f14446251849d1b721fdc770475f906e33b40098c411ec63b4c1bf8ee521fe3b7c2008ee70bba048c0968db91abe00f4251807d0f961e443af87ab221f1f8c7628027089a026c265848d071d442e87f8edf002631047728ee70bba08e476280471eb7004c6208123025a36e46af803d004e3d6a87fc0131f8a3102875c7e3099520de7728ee71356100401d85dd002631048758837020e4114762804907be442c6dc8fc71abe009c12490fea2170df420084a302221e446af880901ae180c7d185631dc6393487ec219005d20de41b90eb1dce3b944d584010bba004c6208ec521fa36e480a80851abe009c42590ff9c9a158c7dcc6031f720e0a87ecec506fa3b9c200803b0bba128c87cc7911012180c2b18e4d1097092402348379dca3b9c4d588371d0a43ac0098c41024636e40968d5f04ba3b141be807d0946100401d85dd0f821f2c3c888150ed62024311910d1046181435783370d8e0c7442586eea1d73b9c4d58ee50bba412a861c245208920de77285dd1356004c620904b106e41d61228046906f004c6208ee5080200ec2ee81231b72128c762837d0f2220247d188371dc5416e2b18e4c906f004c6208ee50802181430186c70ac63ba4726836f049e20da828d0b1034d412e01d8013188208e47629045008e04b47ad80271abd411608380469eb70df4772840100263104091812d1b72357c251844d0f221eac3f183830bfa133a509cec506fa1f2c2518db90246011a4d5c01318823f1476f491d87da18a2461c217005d213613482a68eff06cc509475186de069a31bc5191dc112f60908fc6892f099417743818d82126c24e84bb097a3b8429e850d0e7a069c22c86930196125a0f6c4470729020610f82a6802702046768013081e1ebc009840f01024112045c35b0f2e1e8a009cee5010233b41c0808b1dbe101401f8b7716f61d4409f815d02a23b846dc849d0226004c3a4883d0086357c01086371c9a3a1406b802f03da085c8194381847e0e04742401381163b7c0898ee5080a00fc01c8f7b002603ac2ee831b1dce09f4217904b20911d460408ced01163b7c772840500723d64742823f109a1b146af805d01ae10b4217842900b600c40178ee11dce3b4c12c81fb093a17741bf87510f2620243bf881b0c0a0a5c31186210d821b1c1a986e90b0a3ba477185d30e692136772808b1dbe0204676884d217a3b9a1cfc39f1dd121363a48ced080a00e42ee805d0ea310b42148ee11da612747ad4637804243e21c0c2411c9a1fc4426408181163b7c772808107a6108c2108ee71dc23cbc31b84050702181440688111f6e41bc3628d5f01ae00c41d78ec50046111c1c743818d8e230c29e8ee88103020479740d9835e0072040cee501b218dc20283810102022c76f86c51abe035c5bb8b7b123a10143628d5f01ae010c01090fe8103022c77287510e921d3c3b98f9f1356357c0408f2e946f128c075408181ae3b7c5bb8b7b010224760898db902a6156e0a790d2810304fc7bf80d71ef618dc202803916ee2dec48e83d70bb6177c2f0826921de393401080811b72054c0a78121010a4064058896b08863ba436384ce81032dd45bc80eb01d20044004808100ae0ccc017831d03f6087c3cc81c51dc6156c3cf49ab8e921d3c7cf8ee501163b7c79784050c6e43ac08d813f00722ddc5bd891d07ae1c746dc826902aa053c770901912d63ba4363907492d70dbc15343819dca036404583811e5e101431b8edf0d8a357c06b896b1356041c82d8541034526ae202910a90971e74425496b880a18dc3628d5f01ae0dbc0d381a10a7a041c0908ee1008636e401081491c9a090c4d546c58236007c0214637847e430c742438187023cba266c12120a111162cc8fd0870711341ca43818e9a3edc3a8880f01b2022c76f8ee5080a00e486183810bb609a48778e4d00420e0c51b8609098e0e5476243838072101476f90c3070209a42f085df07ae0a143a78f9f02ea2dd45bc83830d8a145c26584cd0cca1b1c774836f12c625244b5833906ba11143d38636a1630dbc77443838072101476f90c30702176c13490ef1c9a00841eb874f1f3e1d247bd87510ee60e0c0908db90d8a145c0ce84cd0d8e17dc774853d054e3b840fd882300220712362c039080a430c1c085db04d243bc7268751101e1b1451b860891871b043638ee906de222637a8738870700e42028edf21860e0413483d70e9e3e7c01f8d5f02760f3c1c18ee10d8a146426646c596ee2dec36086c71dd20dbc39c81a7054e1bdc06a9018879f145c88b43838e9e3e7c25988251dd21b1c8584381850a1d44407906f02ea2dd45bc86030c0a198c36386c51dd20dbc1cf87cb07060e0444488c30c6e0cbc3d3835c873f126c24e88251dc103660458edf1dca3b9c06c8f2f16ee2dec1cf8113023636e46af8153029e0f3a869d019005d0e7e86985dd080a00e448e8809073e43f2882c24303b9440640d8620923b04fc009891d1b71434e09f85dd080a00e43a4891d1b72044c009491d82aa4442009cf7b0946004c074439f8bba10145bb8b7b047209047268213036207742ab85ff0d8e3ba41b7910121a60a8206ccf2f1dca3b9c0458edf073e441406c891d0226046c6dc8d5f010a035c0d080b1015e))) (q (q (ReplayFast.packedGroup 6 0x8ec742826700b6063c1524053988208e40098b7716f6014c2f183d504763a1486e8269002e06dc0da823305460a9410d8363031e0dbc0cc82ef006203247af862d0c5610ac7f043d584722ddc5bd8e4d1e5e0f2610982a30e9609b41d0c1c7005d014e62083d51c9a08ec7428ee71d8a0ffc011823921463b4c0298ee3043e0f141548199006d014e0298e4c8703127426541c781ba3df20ddc4610191024624e9112802b027c0dd801480a73b142b08c4100460ffc77390a31da6041c5bb8b7b092e083410d83c107221eac3d88f7b0fbe3e7c1e48edf00a6099414e82ef01aa00c422380911b72128c26585170a32069c0ac8ee081233b7c044814f0192069c1d084610a2e1504265838109a1014e7628c4100460ffc77390a31da615841e083910f563dec1e48edf020e1ec47cf87b30ee63edc5bd8b77092e086c10681fb0b4a004c2f48423046608c418d8017035615fc0e382b700a6024409080d7016636e422184a3099603ac28b852d027e4142048cedf1dce310476283ff06fa00e45bb8b7b1abe04ec22680f3064a0c8417780d5019211842288ee10e0a285c50d849d0c361f0a029c31b1ef60f2476f8c411d8a008c1be8039020e014c02a80150122048451b8db881233b7c7628b7716f6357c09d844d012203cc19082ef01aa114448f43c9870a041c009812f024a357c6dc807d10460f2224bc02f0332037406a82a104c6125a851c4230056283c7719063843e0aa4820c199005d283e2b083b5141d3ee67c287aa87ab014411c80130bd23f5c0d88235068e0f54109820b05050f560ee81db0aea0f52507c3910b0a1eac7c2839c8f5f0d1c85b479f89f21d6e3b187bc8b7b16f40df85b8879f19dc37043c99dc207b625484251f35004e0f6840f0eb6004c62083cf1d8a43fc76f81ed07a60f247728423083a10847738ed31dc2212c72687af0052158c024879f141d3db67b68f5a941f442c7d18ee91dc61bd48204a05849e011a3cfc80d1f6e1e7a3d7c239008d0f3e0f6840f079e1d6e67687af20c607b21e7c0131882048c6dc812d1abe01f408390ff1dbe07b41e883c9079e04fc50287671ef61d6c7db910e879f07b40098c41025a357c87f8edf07a60f247728ec5079e283c2ab85630aba39347718249036208640ee4a0f804e3ee21e7cec503da108c77385ef08423b840098c41024636e40968d5f00fa041c87f8edf081e0f441e48ee50472446c742823d1c9a42bc025831b218a0f7c07685111ef61f8c1e749ab8dea142a0f6cee5135633b40f685dd1dce0ae6217906c83db43fc76f8ee5002631044d58ced141e3b141fe837d0572057477081511b72129401e87c31f6e011c1248e4d0052158c0f64f5b80fa04440744a0f857226ac676815d1dc205446dc84a5007a004c620813f1dca041c098812d140a3b7c6af876b0802283a35ec6bd064d284e061801c935726ac7728401002631045098ec5008e08e412282491d0a393401485630f3e1ecc7ad8773001600ac0e28f8d1da607ec771904b878a00ca7adc0131882284c7628ee5057204fc4d585f9008e0924726856300520914742823900920f741be840100761ecc3d587731efe3dec3c880570bba0a3412c8ee7038a00440d5905d063603bc6dc80f90039284e15c89ab0bf23b94200803b027e004c6208107025a28146af876b141f3b141be8f5b0f9528160838123025a36e46af875f80fa03a22fcc4a3093a36e40aa8ee0873f114c27342b98ebe0ae41ed839f214233b21cfc2b907c20f6c7628ee5135610043af8013188217e483a8e85073e357c502823904923934014856301ae06840d18353088e0e543d9880f0f0218dc7748729214618ba502c5f90026011c620439f802631042fc82b907be3b144d584b9011e11341cf81111b720404822822708a226ce4d980551431209628c84c88c6f10043638608873f26ac762844d004e004c620875f0bf20ae41ef8ee508020e7c1eb8047049239342b183830f623e7c26584cf0d8e3ba44128636873f3b1401385f900760df477289ab08021d7c0098c41008e412c1248e4d0ac60e0c3d987ab101e0e7c3c845f985720f841ef8ec5135612e43af801318823b940838123025a01146dc8d5f094601f42268a130bf23d6c886882306363b8411a90af104a06dc7268ee90dc6158c3638a0f140a19ec2be4f5b889a009c20087671ef63edc3f183830bf717dc26745f9889a009c20085fb0bf2133c3f4838294273b943af89ab1d8a0ae40838013188201140918db9025a357c03e84a300760f7c1be84011eb6284c3c8876b1012208c8858ee1104a3ba288dc02700fa128c200826921de08cc726831b0ac603b47b6d09307050e7e885839e8f3f0e0c1c88d5f075e41c221cc6c71dd10ae63af8f6d1d8a0df477289ab08021d7c0098c4116ea2de401d8fc10092012c6af810702460924013844d1b723934251807d0ac60e0c3d587b11ef61e447e68f9f221a208c07485df0bc2027c1e784cf066a3b8415c86c7063a3ba43cc86f50f3e144c22c8438a233091486e51158f56128c3c84f9188563e42889c5190995442e20086c70c0920de7c2839a8ebf20dc676801318821d7c08390f980ba219e1ed80488ebf20dc676801318823d8c769837f1dca3b9c2ee910b0ebe3b1487c800310ce09247268563076640ba87ccee51dce) (ReplayFast.packedGroup 6 0x3b9c2dc8e8500b2393411d81fd1d8a0ffc1e08561107a20bc7b185851da501665bd8b77099e3dbc06e90b11dce310406b8d5f003e450477080591dc600cc762820b07fe0f0487290330f563d8c7c28ed312db116c7e445b99ede035c02c8ee31882014c76283c10b723b8c7b78059099e45045bd8b7701ba3b141e080cb01ae357c2258ee11f0239342b08c41003e0ffc1c887b10fbe4514774836f00a600cc106853f2066069241ec151107a36e2267c0591dc631040298ced1d8a3dbc06b83c10b72133c79745b99d8a357c2258edf08a2046c4b644cf9d8a3b8c8768e4d0ac23dbc06b8c4107fe008c1e08d5f08960e3c3d987410ee601640098407099e3b4c01981fb0b71133e009840721da39346208ced1d8a0ffc0118ee31ede0f0406b8d5f08960e3c3da906f0f563e14029841d005644d4267839b1dce116c8318ee10086409c29d86d912dd43b66208ced00b23e047975001815e19fc0584f6f80b200c22f2c6b7064d16e6800914b0752091c7b085e521d9133e1098e4d1d8a0ffc0118ee30056446c89a87b31dce1dcc80040599882014c26780591dbe45047708ec50b72035c6af83c708a2046c22685191ec606544ba45b998823b1401180591dbe100c2dc8e85099e0ebc771805316ee2dec8888d5f005e07ec7b78e4d047615841c887b30f6a1dcc83781c900860adc08980af010a36e27b7c217041640cc7b751118046014c8888403023611341c787ab0f623dec7cf84cb0a2e068c09f81511eb636e28a0c15d227b10b402e50b1885e09fc7dfd03300b920ee397860c80b3133c1d78c411d8a008c1ff805901ae357c1e3844b1ec60e3c09f815d02a21eac7708db91ef612943af405998823b141ff80230b723a1426783af1dc6014c0098b7716f620ec726823b03fa15841c887b30f561ed43b987411ef641bc7c681c9008600440d582b70bd23dbc09f815d02a23b846dc84a5021e03bc6af831b015e08dc02c83c720220eb42c085ba9edf3d8c1e3483b907600ba4bdc53f09c9246e0da801c9077082c10b903300b606840d183410a7e0dca2dcc4cf1dc6014c0098b7716f642cc4bd891b099e2dec5bb801300a642cc4bd8e4d1882357c00f83af1dc63b141ff856107221ecc3d587b10e823dec7e687df0b723dbc41d8db9019601f40878fbe8b733b141d78ee30a7e0f1c774844b08521a5489e85b908b216041d6483b80a62ddc5bd8f6f034636e409f815d10761d7a7e4c41b0b0a0e624bdc251042620d406e83c7228e3d8c0d79032899f310467684cf1e5d20968058390899f310476283ff00460ebc77180530026450c76f914f1c9a15841c887b11f3e0f1c1c28447048e17a448d80d7005e086c412897b099e044c6dc80850bf302bc058867f058d133e00984cf09960f7c2fc84a3228125ee02985170a5a42c40d444cf8c260fbc360849b099d20961ed84250c263b84360849d1049246e7628edf088e0ebc620802307fe39342b083910f6a41bc3d88f9f1f9a014c6af845102361b144bb80911dc2246c4a7c0cb005a02840de894e9237014c017891b1f9225ec34a848f1dd214f44ba514f802645361288213106a035c06e81b1228d450e6208ec507fe008c1d78ee30026450c06b8835005e39340fd856107221ecc3a082470bd243b2800ce4d1d8a008c83190010356091c86e514b87ce091c876514399da3104762802307fe0f1c1c283af1dc6004c6af844b071e1eac7bd91431f3612a42578ee11b7201f40878822a0c7178c11c90630c2619d486e9149836e15ea8a3c1db03ba15d4164514398820ffc01183af08960e3c3d887df1f9a1ecc3a0801307ce109477091431c9a1584123840721da07ec01780cb228a3ba436c8612a28b1a542918498a1db101c30986d921d9450e0098251042620d4065892b002e01e40ed82b70139450625e8db8a27f116c1cd513d8a2e14fc24986951dd1179e4c886570bce0fba89dc2470c2144e63e087eca26f12bc6dc51358836283a899c4b7064a040a898c30d0d4144be00b81dca25b12b425790b6a25717a41238230a25309f47eb50cb880e183436dc6db0da6264486586568ebf043c3af51218bc609443085063847217a430840538026014c828c40b049a012a7bec3fb20a1014e029906319d9014e6208ec507fe008c029810700861d347db91211efa2ddc893c4291f4f0ea47d383a6a0c731047978ec51882008c1ff8053020e010c3a68fb71efa004c8728ee3048e418a892c42900bd448e123821f054544867698ec51882008c1ff8053020e010c3a68fb7223e00c4029810718823b1401183ff00861d347db8f7ca23f035c6af83b3223b112c1c7511b876a428a889c18d02b6055c869510f880e43fe36c860ca1cb00c41e080d721c93df61d7838f088e3df2872d0e5071d428e2b08390a0a311341c7500183f6087c0e285611dc50f2612883c89f770c241644f7d8896357c0978ede9ebf01f46dc4a378e7a1cec358870494370d2c35d8704942f15c4800491f8a9a16723e1c3db07ce1842029c01304723eec02944978ed20f621eac5e30c21014e11c801316ee2dec620805319da3b1401183ff07aa17a47eb81b104fa09e413a82351dce071c018802f075e07ec10c82171dc640cc02e8f6307b60f8c769801d0b0a03dc41790b70aae1adc30a43d580a633b462082391c9a)) (q (ReplayFast.packedGroup 6 0x3b146af80131bf23db421c8ced0fee3b8424f8edf0b0f10240958048893f0fec2268f7d07031fa41c044399eda09cc762843907e20fec024812b1dbd10e620e802b1d8a357c139913707b60f7c1f0840908163b7c772844d1efa1eac3d88f7f1f0a3e7c1ce839b0b02116424f8ee7087204fc02b82590c5910e60098df907023b8428685150a2e1bd421c84d0893f004c6fc8273226e102476f8ec51abe11347be87b11f3e0e04770802b083a1eac7c2839b08b20e747bf840b1dca0f841ef83db00763db41be8f6f0b0e17743c8849f09421b24286813f00ae09747428245229e011a364c0131bf23b146af844d1efa1ec47cf87df1f9a009c5ba8b790a2e134436486c70fd620ac06684990142457617c8696a29f04fc079805704b208ca89bc0131bf244dc8754f6d802637e46af8ec51b723db4676827322be10248a7915d00b9453e139804b007a3b141be8d5f002637e4207842d085e3b847739157094a1da48b083d907fa453a8b0c2730bba453a8afc2731abe36e403e8ec500263b7c09b8f7d094601243d583db1ef6017409f80e8a0b715748174f6d9abe36e4762802704e6004c6fc814100d63a1489b83f10812102c76f81371dca128c7b68a0520b5457609f875980fa009c3aa91090eb20f2c7bd80e8a2b70ff41c7515980a63b8a8abc07d204d455635d834b0dfd454e1a481029efb009c7be514f849a3b92365c7e10d95094e129804aa26f427413950ed848a3a1281ad03500611206240846d073543ae0358e84a13b09140254f2f888e4272620c563222109ce62080131bf23cbc6768273085243b2139cc411e5e33b40098df916ee2dec13981070216046408a8db91dbe357c04286e702c20594875914f213f3cec80c909ea1d731040098df904e604546af810b1b7202147978ced16ee2dec1f1915284e709cc620801321da37e2872c4070c21260e0b5806084e7310413983ff1d8909ce7978ced07c643ac62080131bf22ddc5bd91551e5e33b421691371d8a3cbc676842d1dc20f948758ed304e636e40948fc702c211a422d898284e73cbc676842f1dce10b4770837f188209cc01080131bf2455c77190e51dca3e9c8a750e5988209cc010824121ca41bc0215157a23644d43d580091ef6409a8aac08522a700740da914f04ce016c8a8c16102ca40648a2d09f05dd44de00985431da63b8422d8df90a4a36e409c8143130225140638468a1d731040098df921d643b6876914ea223177430150ed9e5e3e2c67650eb9e5e33b42168ee11abe3b4c62082730042004c6fc8ec507fe0ecc066844b0a4a116c7d7c38f1f5e125286ac20f21a9425e25190270a3e3dec8754fa784ce448a139cc4116f62ddc7978ced1c9a44dc214827321da3a1400980711bf109ce7978ced226e10a45bb8d5f1f4e31040098df9022a007c8a28f2f19da44dc2148385075e0f148888ec500f2033422583ff003a0e3c3d880710fbe3d8c02f8e8502ce09cc770857f0a4a425c1d651459e5e33b489b84291c9a31040098df916ee2dec8a290ed229f01c4742514b883e1e42876d0ed1069451662080131bf236e40858f2f19da44dc2148b771abe01f47d391119882007c0098df9075e444289bce4d1e5e33b462080131bf22ddc5bd8ed300e23a147c08835075e44dc06d80d31e76103c1f1842d1dc2149422d87ef1b72021400e81af05de0594137805a8fdf042c252814309f21fb43f787650f7603a4004839a9e77017479d805ea2871dac81351379882004c6fc80711d0a310476283ff002637e46af8115003e20d40658f81075e084c225838f0f621ed47e6906f0142010c15b823920f144c61e38f80a23f0c2c16451119d8a0ffc884c44b0eaa3f3c1c74825904a010a882c1b104960772860c275218143b602e805f01b6034c79dc34d1e7543967978ced188200e4207842d085e3b8477384a50bba1f2a86dc43f08cd0e0628f8380a1b304a422fc0850205021e043845f0881418e0e8801ca04f050c25280e89edf106c8844f5f82ca436a797cc41002601946fc496f836a0bba02cc38500b11d562258754929f01f404d4755819a026a2dcc1b1220916460db855480a7109c2c840158816095402740138026014c00a804d8816093402640598bc6436200ac0150b7233b43aa80dd00b22ddc5bd820f038e40cc41ec27900b520ee1d98ed28b73016400a821f0b71005600a80328eab005401845b99d0a019c620450f8ce644c2267c1490e39005602c8c4100a6004c1d783c51d8a3b4c01183ff002a33b48a08ee10832116c26780cb01ae447c6af87ab0f62112c7c28fcd0fbe12541cd85170a32148c0048edf1dd2026c20386d9021e44dc27244cf802a33b402c805300262ddc5bd84cf005e088410785d12066017402d81a103460f6c1f3834110760dca267c01519da014c5bb8b7b0ea9005662080591d8a0ffc01183c51da60ebc0298013083a00ac0338e85043e133c06b80dd223e357c3d587b10f6a112c7c28fcd20de0e6c1ce85810a1e393400a8edf08a2046c4a786c48a1f15cc12885d503c619cc16444cfa1e6016200ac059078a3b4c22d8ee108b2310476283ff00460ebc225838f0f6a41bc3d88fcd0f56087c1be803900a6004c5bd8407204e14ec25486d912de143c0218f5f002901666208b7716f63b8c2678f6f01ae03746af90b1003e) (ReplayFast.packedGroup 6 0x16d455151798b6e16c44ef49cf939e29742d98a62a2ef116c61a5175895e0f9413e87ad21421af47e29048a2e7177420a8790a2e31bd431744e9893a104c3e044e380560e72192c4e307be13a2190c321064a1bfa8b7c0bf006145b635b80f29f0f00c401981ef1f0d45ae37584faa2d3102484e4f79880a3de4021516782be056480c5165824a1b9a8b1c45b22c300ac1cd4f5b89463d6a8afc5e9046945662248090a2a71d24021514f871e1fa4265514381ae0d8c1b485f90106434a89bc15100b917ee1f9838e872b17ec1ca50f1806200cc05f9018a1db219c02f477785f61dda875c2250039094e2058252a17710bc02f46fd8e061bf416b90978c761a8230bc5d3125d183e30783e10c2d07ce00e903903e60bba3bbc2050eee0d7a832c6b30d6a0fba826c33b0dd91a1e2d3868680a70f14029502f881204c42704f958e761ce4336892e9f1b17bc8774f73867e42da7b6c19d06e93b9e33c86b7216e0b5c1a38fd7058d191e198835a864f18e4323845281e703cc1934ee5882610d480484f69dc7178c3094ee18d621c0276fd0f118793b6e254842b07dd3b5e28d843493af1bd47b947f18fe2275a769c6b704693b1612181b107da12bc2568fd3046a099485b4e85849e013a726c3510e0937e629884349b7310d425d85fe9abf1de43c44b7ba2a63f1a5bcc3ed09c12dde29c89ab885626aa1ecc3d91f3e13225bac12102aa3f1a4fbc68b0ba920ee092883a89030e6c24084790135248636c853f09ca0fb4306483b82aa0692408c36f05511dd63ba88108fd71f3421a47b7882e1eda3ecc4350f971eec3e847b78822104c20a8df71db63a0c6758ed702ba1eda3aac073002110e606d904c84e71654177407f805215847c68f950721004e2598170802309cc0088107002637e4024804707ba0f7c2048edf022e04346af8db9010a01fa0a2c5ef1f2104ce2f1862e808b19f421c401184e62ddc5bd8011008a04cc024804707b60f742058ec50472017c1c08ee506fa0514018802f093e3934014856304fa3b9c2ee83af205d051602282730266004402483db00ba04fc1c0805f1f663b7c762814507ba0fc40098df916ee2dec06d80d305de3cbc0f987e3003a3dec03c808501d236e224fc21704163d5c04182ee828b09cc2048edf07be04cc0228011094612746dc90bb1dc104ce02282730022004c6fc8b770266049c76f8db90eaa3b8424f8ec507f60514893449f8eaa3b84139801102663b7c0098df91da63b1424f8ee51f7a39340148447076601ea3c9c6b7216d127e7628ed307663b14139849f04923934014801102663b7c3aa8ee1002637e43abc44700f5127e1398045002204cc76f8ec507f61d547708ed308320dfc0938db9094600f4025875707ba3e2c02f849f1d0a09f47268ee70ebb08f43ae475787b6012c139449f84e600440998edf08021d54770841906fe049c6dc84a3007a01140098df90362127c00e87cb00f2450a3aac273002204cc76f81271b72128c02280131bf22ddc5bd842d0456017402f81690eae0e148938755075e0bbc76284470a5e036c1fd84cb005e1f9c10b8fb71c9a00a41c7475784e61d5c8288ee48eaf09cc00881331dbe3b141fd8ed306fe2dec5bb8045045610b402e8169213e3a1402f81271b72128c01e90650eae08e413e82491dce39343aec5dd02c631023abc5f51d8a2dec5bb8045002209cc115842d00ba05a484f8e8500be004c6fc804b07ba1d5417780db005e085c18790d51c9a15e42b1823d1242061c4fb475583e607bc7ba802e8d933e540e24559803a029c0f0454b9e7612860b4805c893f176c2ee8fd304fa3b9a0b1c80f0f25011613980131bf21b241f884091dbe3b1402287570fca058c770849d1e5d058e25080450eae404c13986c908163b9476284091dbe0f7c1ee83f100222ddc5bd849f1b7202147e381030692058c2a580db05de111c00e84d1035e39322a5cb7716f602c4057844309a2393416080d905dd134601485630729127e02287570fca09cc3648ec508123b7c1f88013093e37e2250c0450eae1f9400882730d923b142048edf07e2004c6fc81271b72127e2518f2e808b00440228db904e6049c24f4045808a09cc24fcced002637e403590ed008d05161d7844700f6001484b404584e61b242048edf0946004467681451d8a0fc40098df9008a108c20e8ee71da6111c79787e30fce3dec7db80e9000a0e3c1d783c122b101160098df919da09cc364849f008a102476f84a30022051476283e107e2015c12c8f2f0fc63dec075831b0465127e13986c908123b7c251801119da051476283f1002637e400480e91ef61f8c7974145802637e40a081451b7111760938048828b09cc09380131bf204fc0a28fc709663b8221cc1d9058d02862f186f50c5100465bb8ec500220ebc050912710750e0602e834d00bd08ae216816b00b9028667680131bf243ac3ae801080ff08ac00e401184e6357c7628027002637e421c8ed300221b247b18049027e112c3ac8db902561fdc76f8ee100f70fec1c0838e802310e47698d5f1d8a009c1be8273002637e45ba8b7907b60fc42048edf089a3df424f87b30f623f343ef8f9f019a14bc3aa80a10996134424a801100fe01ec1eb84a10cce116422e83ad074e1f642c083c50fd63b8c2ac854a8d9344dc676443984e6)))) (q (q (q (ReplayFast.packedGroup 6 0x163e188837489ab030423344cf883a4582256c50106a21c0a193c327198e33442ae8cd2864f0c9c2b085631a4d0c9e682855f1a050b4e341830501720b4a13dc1af07d2007213bc3fd07e631c2098d00f008503b68bb8c2e809f03b42c7804f07da0f94098872314d209ec3174131809e03b436b813109aa0692098c4af09521af48c5892904fa02fc0b940ed9f8a1704098858f009e12b425784cf01da1644534867b04f617c2076c131095e12b426780ed009e1cf41b385c10b1e412413b80d7064e071a3b3d0c50c65182605e801c8c0318041e686088b8304c4027832503321cf22c7c641056224a413e82691f8a1cda098c131009e3f1418c86a30d1624b425783ed07ca163c2e0862d0c5209a486282350ece09f439b89908ecf1dfc2b582568e6f2f345af458f925a0fb42c78991056a0ac4494823504d21cdc12b85918db245ea2c7c58f0b2104c602784ab095a12bc25483e50c8218f436b86710d3219bc192917b020e04bc098818d20da1d9c5278f5d0d16126c1f683e501aa09ec04690490e6e431485b82570c660b94118859f03560e9c1d78769200e256449c8a6d1932338c2ae8cd892b32ef4616844b13651da64fa876914b1208e2ae89268ed3019c03a8405199633f403f8d1484f709dc13d81c68ecf013c36b8671064a0664320868b07da0f94134896b0e7218b40f886f7038d1cde1f490e08e3b158c2af8c5689a71da43e944cfa18a3dcc39b40ed86de1cf2027c3e5009e04c4836893101d9122e0378bbe85c70ff42ae83bf072103b625784ad009e122c1ef83e507da04c483684d501da0b8c11c823304d23b8c4ac8a4e81db12bc256804f09160f941f6812f026241b408384a9093606c47628235200e08e412584d301da293c5de8c3517e230b41fb807d004e208c3b38fb7036208d41258a4f21fa00c461b83af0aba0e42076c4d3200e06c400f806907f2010c6548ce10e9201f47bd80ed063608d4125802f043200c41d784ce89a730c45368cdc85c70b8c31e864107ca0fb4257804f025e04c483684d5020e12a42698ced06de09a40d3896b0c5e18b439e813f205207ec0f886f70b923dc42cf80c7074e0ebc008826907da0f943168581026204bc38e8ca507ee36bc0348ca3192e32742af8021105d36be1fb8bd717ce2f742af8029105d32965f4806919491c76098871d1aa731240348cf48e3b0fb41f282690c5a160409884af09360fdc6a980251b5e01a438e8caa9b5f0fdc0988edf188e15844174d53982e01a46624ced802230ac4adc06919ad134e24d83df22f63b8c2ab8571048e33b2171c3e507da12bc027812f026241b426a84d3020e12a424d895b125209a4313892d05c608d48bd824b0472155c4988b5f132215ac676cc99185a30c461b8bbd186a2f645f8802707e60efc0a4807d0722424c0744c9994da330c66e8ce319b200841fc83bf104929b60348d531d5636bc5368e9496bf2d7c57b806915892f365e6806700ea2c0a498c93114b12f3656c806f156929fe628806f178129665df895f80de0042498c06700ea33b2410c56b1321189e348868b10410b8e1f6804f0262256c4968235125209a412b82e303aa00ba2cbc0c500390b8e4ad892904d2013c09883ed125a08d412b84d5025e189c2cb82e3212124b615981b71321189e7f782c9061a1cf22cbc4ab095e0fa41f2892b20720234062859713210b8e10c83e507da013c836895b036208d449884d3125213541718591125e189a267c92d099e10141fc8f12899f1c74267918100ea3362496c01f07fe010c267874d1f6e0e44527855d19c601d468a42e3895612a44c8900305c611ac0d3892d104124a649485f092b712bc256804f091703cc7b981a6809f12bc1f2804f04fa24a48ba90a10db245ec35e848b0be103be03e80ee92530fb41f289238d1e1a34319404f895e068c35e8929005e12a425781a320520fb41ef82350466013c00b82b3036206d40db826904f6088c0b985f905da031c16289910dae1a647718a4f124627d44acc9391855248e52c895900ea019c8be8923193d25664ac8d5300d232624acc92312b6256423b895e94b330ac8be892314ab2edc0378be0949f293c61c8bcd00de31c2527ca4f1d5e01a46724a4f80ea019c68b4939848238ea49ace8d04763952494c4af03461af449886d7125124c625784a907d2462c0b982ed018643ac2f84929835212bc25483df07d20d9c1b7804902e60bb4061801d0362089412b85f1091645ea493cc230ac63222492c06f186d124603a8ce2891b123463783f318ad12361ff83f91e21122e36b867b064911f61a6834920b911ee23d847d0916249c23b8928891711fc23c8a5888fb11ec5278925091e295223dc47b08fa24c4245893488fb12442468a7e88f711d423d847d1271462e174834d0be1015e015841d00ad165e2cb83aca313019c67e518799e246160378e88a307104c2908434a3033c3c0a48cfca2ff40941c649cf804e17ea2dac5b5139d45f64ae89f5847e08f460b49239246024c4fa517b87da0f7c306515d8cc245724cbc5af132d45e63ca883894db0ffc2674a6987da0f944f7c68f0d1a18a2027c3df009d24b61f683e50e4e18a22f8d05d0be20acc4c846278c4e1cca410c92d104227bc23c847314e527be536848514fd2086244882108fe29a22dad17913de) (ReplayFast.packedGroup 6 0xe148e0802f2072036c84f91cb0d1e0eb28e2c21b043e4494137826b1ec610a41c287ad2072472c1d6868f0afe471270ac3bf076238528efc3c70065179e20385e6a36b0f6c8da51dd882a10d28edc41323b312943c8454b885a152a075c4a5028603aa8ebc5e904ce08ca8eac13f0dd213ea3d7c2350f5e08c224cc6950931474e216815d00c147460428104a39f19f416351cd8c76192c2bd51cb8d22031c17749f78d1e27da8a4c5e9046a29a48a451c98faa10d28e3d12304c609941d040e7821e039a409c41f102547165099018a38719d42bd49cf8896273a8e0c0d3005d46fe05f8f3aa2e702fc06f46c980521b2225ec1210979442601391088fdf10643f7516387ee45ca490c407124144d620a8df89fdb00a489a475982121d6201ac251006931361fe8c4c81230fec04842f985f23fb237cc53d0df1107620e9162927308fc49c404f8a7e013a7b6c3071ed9446e014911a98830ff46204383804e0e0a5c3c24b170d18c61a18630a3330be48cc44e3883a138a8bec33722f909de1ff827689a30ff426846c588061b12886c111221942d61fe90b5072129a62f48a68a37b1cac80e51bb8cf240aa806c0c12019404634890109fff19bc7ff51b587ce184a890c26304ca071a7b7c3b51edd00d6203821f0ae6078c89081dd035e06cc30786d9006a417e1e285a30a1e175201ad05f006946c6034801083db0e140f651af895e0494272505fa03a176277fc34105053bf624e84f89df7111c1d989589df302144954ee98cfa15da266c0d709993b760a9836303493b462a685c51ec13a46094905e9cb3041c0244c41847a3102702c3f3082a446c6e2d025086935a6292845b083213e267ccf8500160e6a626c44b09a12e1e10c81b1170b15cc0ee4a0f893e3ba218cc3190d411f9e0ad90d4893f127c62683f90fce381403a80691d2233e43d691411dfe3be420a8ed106fa1f7476e8a0f1df6148422d8f590f5a3bfc24f8c4d007204fc0a88dc5094a13e43f687c10bba3e9c77e4a0f893e31340348cf900ea3a443d68eff0b4a3b4420a87e71c0a450477c83f91dba099c02d813f02a237142528a0f22623962507c49f189a008c3d68eff170e2e1488d8a0f0f5600247bd80e90ebe041c8598d68a35b1614417500184ce32923f3c49f00e6313224fced11dd2127c6b48027235e371403e9001075e0fcc3f3810922113bce11c840900951f9e1f9849f1ad246bc6e29001075e46c477984a31efa113408887b11f3e14ac265449f9da246bc6e28fb31de6128c80083af07f6111c008852b0fce132c083810d235a381424f8cf90f9e45048c18ef88fcf40041d787e71f3e3edc3e9838f071a00a472c8fbd1dfa157477d83c51dba104421a4f2f87f63cba24fd01320020ebc5c38b851c0a46c47798ed11efa35a406b8fc1025a0f6c1ee840b235a011c77e8cf91f3a00bc1c0849f1cb140068008e05236a33e40368ee8a36b400470291b5170a449c0198edd002201dc74887ad043e3bfc77d89d90b0a29828dcc04921da0f6c848805ca0032e1c5c291b9235a012467c83db006643b402e8381200146e67e28ef3002214ac1fa91af1b8a128c8da8107025a35a422484cb0fce3edc7be8ed089a7134c8ab51b59dd22e141db83c31dba3bec893803319f2087c0378e90a35f46d467c91af024646e470251afa36a46ba8dcc06d002146de1d88f9ca36b428470280110dce01dc7484091888e0242872c0a5003942362f490e481b3036484646cd8e8e20e4366507f870e41fa8abc10922ad46ce2f78232a3633f1470251afa35a33e27d2c5ef1f4917b6316862b06a217b4280870096eb12cc5ba46bd8bd208c207dc0fb0d791b263648390a35b00440378047048a3a428d5c43b08c5452e24e914aa0b70df482d51a987723dba318c1930b1d18ae31883e70c553fb68cc8fed22b9469e04280fc81b30e1406c513f883244fa7c6c2691f19469635686cc815b19fc056911e8cbb19742d991a386061a5a8d0c6190dd945ee19b917aa33f1e543c1519d8ce2185a8cdc6670579466633082baa32f0c1c8cac679058d464e39683131f1d464605480dea31f02a409a518d842607728c5c34f0e05460635486eea2cf459c017517d8d5e1bba8bdc6af09e61bba8b0c67322c145de1a18374a2eb0c341645161861a1a8a87cc30d0ce60b1a85cc3ad078d42b61c2838709a9408e1898727204542860a8812321f142461a68031006645bc81a80db03de0bba836c03322de4352814c67113a91be637c815f0a21403e85c8fad006d4006018916f03de3fbe18a82ee9dbf115c85c802e9d8b09240254eaf88523d8c1d3813f08b213e2162c30b0589189603b8e108c3f1f54312881b07ae187a274c3f509d13aae0158f6e9b5f0fd4693c52b0869341629b843499db0f8411a4a5987d60072373c24514b112f604284bd096a1b9c800844f0161334e2bf83a8994b086c106903300b5328e044814f01fd326618482c496bf082c0d781da94db020c06980b28c4b10a43ea87cd10361f1c27d84f7027e116403183ad04b21604312419183223d8a2c5c5490b1529a612590ac87ab15cc205825507a9296602583db1f1526ce251810d01d125661ff8023071d24b60d8822e88cb031c23249298ae6183a3bfc15d1ec51da62548f9a8be3106c1cd45c1a122095a2c8c429074d)) (q (ReplayFast.packedGroup 6 0x240648080771d7a3b042c2891f878e00cc4ec8a60920310bc03b8b69102f0f1c8ff475d855e0acc32086530aee077a078c0f10eb9205606980830161200608384ca8f03085c10582ee81e301fc1f9800f123e30bc600841101e230547ce8fb708fb1f4468240f188fa03c410c807f123e30bc2088c01158a0fcc00790fd0a6e10d43e79013139e2f648e0877381b6430223ec0f1043201fc48f8c2f0822300456283f3001e0df487e805f00b602fc216842f186a03b461d85290bba10d43e787cd20263e1470a89cf07322fc45ec858102ca036c23e45e1847242d22efc9cf17d5163622d91d8852f177470a4281817e0bba078c0f1186e01fc61784111802003c14b82590b1a30ec2ee85850c42205440b90130f760a022c6cac5085e01741e39090852f30dc14b90bb18750a5e1f9805f085a30d45af87cf0f9a404c7c2828185c600047b740f180fe0fcc0078297165a15740788077180e2ffc140827d0b0a304a078c00f165a15741f98077180e2ffc140858501e113fe00e8083218112ee0698083019111f67e882ee852f01fc1f9800f00ee301c60784110aba09cc12c827d182617742c28621102a205c80f87d722220a442dd42738362072602f83e307ce10b400e823700b6030c90140f1a176304a03fc3f3001e0e141cb842901e211f402f9039224e0f1403f81c91c8e3af46f880290ac214dc1c88fb70fa2477413e8ec083930e5c214805f00ba0e1481c9127078a01fc2bc83f300ee3784719802903fa158441783910b021ecc3d88fb7075a1d047e687d10b7e460c71787f709fe366c0e4852b091e120c71484091f66012469d8107129d07265468e32835b112c2238d891f663d3a03fc57907e60df403f81ad1bde374c2ae8f9d0f661eac7db880f0fa209f46f989010bba458c8ee8fa30bfe12ec13941ad87e606b429b81c91f3a1ecc3d88fb7101e3e7c3e891dd086a0f441e98fa30472011c025810708123cbc13e8eb6839314dc2ae83f303921ecc3d88fb7101e3e7c3e8843507a20a5c1e990c8852f011c025810708123cbc72041c987e6273c1c68d3f088e3ecc72041ad9c8a14dc7ce8fb70fa20fcc21a841504fa3afa03fc25907e601dc71a855d1baa3e74014823d050207f43d98fb7216a01fc40787810ee61d043e883d30bbe17842ee81ad0c020a5c0e485bf086a163438b86610a56200271acddf0052158c11e90b50bba09f471a447d88fa1d7277ccf5f1d2111f6078800f1df2300460a8f9d1f6e1f441f9853723ba11f461d4ef9801e03c403b8ef8a06f40947ce4ef997fe00a42b1823d216a177423e8c129de7177485a4c398f9e404c4c1c9cf1f3a2f5a140c02901f307f441740f181e203e2139cef31bd5059e0b3918282d340948c140f18852017c1c2903900ba0e04078816b04ea05a20b5c7f70492212c0258409026d03c6214805d070224ac42580c301e205ba07cc385207210a41f9800f123e300407c8c3b082a0a0461a8537086a1f3c80f9013139e2f64495808302d60f1481b898304e505ae61c8c3b0bba30dc864816a9d4b110c1c64273878a40dc13983a88503247c61c80f91876177420a8c0107e6003c1be8b5f0f9a38545f882811df22f62140c3f318022d7c0b3c7cf2026273a07cc91f180230e40078053186e059c5ec80f905020e1481c8f6304fe05a20b3c3f3004e0b8c7db87d116be30d47b1813f02ce1d645f84b5f882614a421a416982d22d7a6e6d0a71ebd2e9e1e28b9d870a40e4893416b9256020c0d8838520720b040b590c121150b0610b82c09737005c0ed491f80ee300a0b5c16b02d20bbc860820b1fa2247c8974b5fa14e0bba140c16b0502422a07cc429125609f40d8908b018603e206cc1291d22021405a816102ca0362596c077181d0eae21491f4801f003c3478691075e0eac59683b317392d6e4078c4105722e9a596c6910d1e0ebc1d583b1165a01dc5ae475d982201dc61c400f801e1d7481c838507662e6a3aec3b1081e2d6c03b8b2a881f0e1481c400f877a3a945af83af0766003a0e2c37d0eb9003e1be8ea118be3cac01991b923fe0ff40fd8219081e10b42178e611e4e3cb411e8c410bba0714404800f1c2a440c6e65209a2c61f32903c08902091dd625784e6838b00a42b18c410eea0712902ce150f990b0616081daa3b3050c25284f8892f00f4252849722ad1cfe42287970e7d3c962578100930743044c14ea5875e10a48ff4e15807a47625afc3af240a0f6c1f18429085a2d7c9008033237200c4025831504923e1c111805b05d60b940da816f01e200726e6cdcd02563c925afc3bf1c2a01dc752447d84fa449207cc27d20ba018407c847d02dd247e2a6891f0aee19f45af5205875e47fa901c34901f205ba900cc6f076a317a8ffc05d2122017a86cc4af21b1440e3fd91031e4d47f62258d7aa3f70d0c15251d1827a474409c51f99b4615846e751f787be0fb430951f58d1e1a441d64d319bf6046c69851f38876113a8f8c41523df14d421a51ed84de47ae0ad805aa3d3471401b50939efa424c7ad51e7882a104c7a5477fa24a09bc135877f085247141e283a9074e00dc3478f5d0caa071a10ec369043a0aa28f2c44708962c4a8f1cf7d2017402c362513b8bd244ea70cc4150822386271cce390a4e38c2713ce27023634e28f0d1c5224a09bc1358f630852) (ReplayFast.packedGroup 6 0x3c54680d5118631248a08b3d08d20f1c04d803314a6082c3c0903300b626bc1a784f514cd2cf61c28429224a3d8c0ad903303e607dc80883ac951b230c546802f070a10a41d5820b20723efa461c0dd11852b761f98ac115be2b747ce851b08263712599c34106e5026e8a08c630822026a4d9ccf90f551f6e6108b331909026e8a08ae117ca318c56f8c81004e42c404d8c848ee743dc06b820b042e2a348198f628eb3020c00e46058eca409a2fbc3450e051786093804681e3116c078445f88b203c2048c03d01210a1e2ee860484f3092481f417987ae404c3f2838d0bee1322079c12708bd01fe01e91da801f003c03f817915b62e945b080f316963e745ad87b282f301fc1d5868d0d22003c1f98279050e2dac5908b5d082205e45b785dd01e62d0c7ce80290ac63edc85a87d104722d7c21a804b16c6145c1ed83df0a1503ce32180f2850f190c143817900ee2cfc2ee8b69163a03ce124884b00960f6c1f0805d01e642ba143c077167509f6372873484f301fc55f8077158d05e6217868d0d1e09f42f78632818709240d8804b20a60f6c1ee838100ba017c00e80c30fb61dcc3ac802e80ff01fc0084109807a129489c91d881e3033448040e980fa042488440a39c2a2fda04dc5850aba17741fe8391216a20bc3d98287220100160028f7b136502262048ec480ff003c03f80f101d205e40448de48123128c8b1408982f20fcc1be80a30572386404480cb0122026c59e8dd91bba378c13c85e108b614848c185dd0b0e034c3e785431bb611a447284e8967b0fcc7ce8b691f6e17743e891831c61026e06583f306fa10b43fb84a100ba04fc04d8fb301b62db45b485dd167a43025b6cde31b1e376c01e852b09462cae90484348137026c7ce8b690f560f5c2ee8f7b1b3a34f4849807d180e38aa04dcd8f1a5a009c4e7844b212601f43d88ddb1f9a102472c809a812338641f9837d21da017c02d8107085a02fc59580df1f66049c13c8f9d16d21ec42ee8f9f1c6202447154b2b817e032c1f982d701b605bc2c385e11f3a2da43d885dd1f3e38c471591591a7917861f98dd91bba08ac696408982f2028c15c8e1907e60df40178031078e083c2e885d3044217845b68b2b0112341402e80c702c23262682c3db07c63412044c3f306fa40440448c9984f2158c49d8aa308fe2a0a599c5dd16d12cae8608469165640e4599845b11d52db6018802f0ba610b42508d9b0caa40e4233885d121e20f623f88ea8bc30fcc1be805f00b60f8c2169039102e3d7c41e856304f337746f18d8f02d7177405ece150f9a460a051ca8d0bc205ac051802d0eb209240d88279009607740ed80bd07ba418a0b5c42d02d508ae290822a96831ecc4078600951b00c487e83c69477158c364481786860dc213cc279102d26fe2b1855d1bbd213e6e28f9c907b287c1478a3a8ee707bc10b87da8457116c48042258dea14e439d4179844a01dc1f9837d02f208ac51e8773107a0ae454689bf16821f3c3e680db20263e747218e3f1b6a39047248127010a1274069845b21da07cc8b18469109d2a362048587009608e45464b4187e635444df47738ee602fc64c805c8ee708642f08279102e1d66185906a8bc3017c1f3907a845701dc112842d0fee128402e805f027e08ac13e85e10ee61d622f0d03b16822db402580290ac617742f04dad8ac63bca3acc3f30a6e1d6420884351aa31f3c8098f9d139e34fa115c42d00be05ae250822b02d6036c40bc2750fb70bbc12487da8eb336b43ac8d5082f30f1c40b80a30af2288c52e40a380660c540bc83db07c601240258f57014602f406f41798066082c1c0805d22de05bc0bc9034902f00cc216805f102e3e1a112c07700620f1c018802f0ba243f46c48d9b147a20f486a8dcd00ba42f402d83db07c6012c11c8225151a37c6044801c9b9b28f41f981611b6a3e742b18fb712761f440c484349b6b28f47218e3f1b3e14a45af845b0f9a1f1c8ec483d87020f6c217804b04722a340b2883c9b3710b411584a121a9362681c8b411ab3158c4824d05a1d6012a64cc3db1d892da60148563047a42d259cc2af0566077a546c3f306fa2a347ce80290ac63edc85a87d10bba2d7c75d4a8d9c8639246cf8b5f0bba481251ec41108263a8a511c5630aba39124dfc43516be20de2998eb2902f2d4c54647dba076012a3abc1d3193104ae1c0816f00b903a6700800f00fe03c407483f3025601dc7538eb9082214a43ed82191c8e00a422d8817030203346ac8fb30eae3ad240bc901102e3eba3edc02f0196116c4808d591f663ad422384951f5e1f6c00088369203009c2258fae902f35642238fb31d6905e66e6812720760122095c0e9085a1fdc11584a100ba017c09f807716d236d486a802f0eb21dcc6ac40e987e605e43d58fb71ef63e143e889011c66385c2088435102e38bc28d8e2908123ecc0248d3b020e04ac6cd84a500fa03a409f84f1217a3f2471b417987e6288c02e83db009605e47198e17223609246f04179a17a477c4ec80771d4e3af4760858514c226fc01681791279288e1f98901167237c47198e17223637846828e370b0a477c4ec890d21c2030c3c08343069a28f41478a22902f2ce421688169a0b2ce42178816980f03a4596c4091cb1240648080771d4d2a36216822b09421e024a7c0292145))) (q (q (ReplayFast.packedGroup 6 0x8c1ff81a9020e010c3a68fb7077a39ac6268d7694770ef44d74a23875e3e023e2c3c107663ca239dc60701ba0f041de8d148d271a2c346873a8c03090466245c38aba3bca06ed1b10f8a181c1b785f500460ffc19383910f663edc40787410fa2037411c824105520a946658cd103f609a466a91dd0a2e1a4a06ec7c50022008c1ff85f50c0e0c9c1c887b520de010c0838fb70fa21ecc407857906de33cc82d860114ba0f4c36084350a2e13140d481a514761ce401680dd14460d442e182a68f8b0dbc3e24a3b947606a2222c26d0889288e5118324947702fc0d246938bba16fc2ff86930d821cf2511d0290e791dce2688447189a35d23a7cf390ee635ec80584d08c0f004403483bd1446181c2b1836f043e0aa411c80231de633da303c36f043e0aa411c808104b21d3c1ff83bd1476332402983c519aa41c420a8a3d0c0d28ee3a7836f043e0aa411c808104b20ffc2088a2319aa28ec6668a3d8a7e0ef44028c97139e1ecc407881b050e43ec36086e90e7128ee20883bd07fe14ac6e28efa94470dbc10f884c8c0f33348f18c96897f00e43d987ab0f6a203c3c8906f0c0e12fc02149b3877a0ecc685495987b61432402c0d71fa91f1612188068ee7111c79c474f86de085412182a88b872c1458390d0872b0f5c3a78f9f0e9a3edc1fe8394801f003c3e28e8c897b253c061d02523b9003e3e2800f07fe00441de80c3097a170c1208d3f139e3edc3e880731ba645048c18e428b870ae45b69141077a0ffc0118773139e3edc3e885c28ee734fc6d68d5a897b2d9c00787c500220ffc25e8fb70fa245041de85c3a3063a2225ecb67151a035446181b9018600441de87c5001e008c17189cf12b21dcc5878b0d088e43042e18d54818700441de87c5001e0ffc01c837d16d62dbc061824122820ae47218e490bba460c00187cd1c82476c4028d9e8187003c3e2801116d62dbc1de83ff0046450483880d721ee07ec061838508520eac7b19125078a40e40f78a2320660e4477983090f6a41bc0218107015e40441d68581057220bc75f40c3801e1f140088b6b16de43dc0fd907107fe008c1e385d10442083c15c9141147a0ef40618e491d763aa47ce8a3b08b626ca061c0d722820ef42ee8ef31b12158c5a18e43206612f40618d9e96df2db412080731ba52db61de802300e6374c2b18ef316d92dae5b58b67801e00440398b6696db0ae46f94b6b81ae2a325b3c7c51bc912ee25d843b88c618fc21d82c714d92d96087862122a52cf64619141070a0eac81c8b3c8b87170c02d47c58f8a00422f5c3ed088217aa5b1c8c321612d762ae83ff00460ed48d64b5b824a3c9259fc12f064905760ae8e6902a2106470a8da295bb046c3638f7894cf106470a498393063d120d9c389036600724d7c5630aba39aa4c1c3b51e5924ee33a857c82d710540b545f38be608c23f5c30705dd1f6e2b086c88f8b01d4007c00f0021188620f8e14852f009c88e41ad8a7612a437d400f877a003a0b5c5dd0c41030e20983f306fa02f204dcf7d0fd2128c22681110995003e007809b057206b41f9837d22823f1485080c302d6000c6d98ebb0a56024414b416b9d66479c6d8816b1d6d030e850914101861f6c0018ef7082a1f1214bc4150fd5030e8508fc522820fcc1be91e701861f6c8c187cf0f9a404c7ce8e75052e3692061cfc522823d2c5d485dd16d2030c73841ad857242848a083f30fb606b449d84130a36260c3e784349307404c22385fb0052395249dc3f31ea639dc20a852b088e00a421a8815a04a17ea0d6cfc522820fcc5d68bab1e92479c7398521005210d43e79013139e17ec4a78d81088606b47e090f7025a20541ed838121a91dce5b28b671aae1dcc7294823a06e460a3e2c7c50bba2da46d347db818609240d8864300960f843d747c5894600f41f98ef7038a394204dc3bd0135056e21483a91ec616540ad815721aa071c01b409b813630aa0bcc5850b75000e223852b07e60df48c187cf202605e42fd800309d108ae2098ed681370fcc007837d22823124115809b15ba299c3e290f720e2035c59f88230442083c85890330fb612f48c187cf0f9a404c7ce8c1f17de02446134823967e2b741f9800f0af2208c1e391251ec607bc819831705721f6c551893b230612248bf47c587e6260c0b48b5a8bbf1f448c1409b84563124007914111862a3406580d701aa26bc228809b043200cc1e284690bbe42c481c8adf23ca2b5422d88d28bbf0fcc1be87c516b6460c3e787cd20263e142ef89cf0bba2f8c5ef84e9000e44fa5adc3f318ee2f942958a0b9b8a3df2115cc49001e4504115812f01ae2a3459f8a0b056a0abc0574b3f8d2218e432283ab15ae2b84561857d08b6158c5414a0b801e08ac06b8a8d20e243dc0978c492282282c110820f078a40cc02d81a10682435425d91ab102908ae624800f228208ac15c83f30fb630e48c14a0b904615e412b89f51415299e1e9841316d23082115c00f22820fcc54680cb0136086401983c50456450406589af01aa230c52985c3843200cc06a88c3206606540c681af11b2077c2e190c103f1236605682c90cf20c9204dc00f22822a3406589af1892026c32a86410ca640e455c8ae308a615dc225855d11b108ae56f8ab904562b52529d0c100b526be1f983ab15ae2aec1158ae08137) (ReplayFast.packedGroup 6 0x190c7ef4c4d87ca0f6c7fb906109c92c1e02d82a715f302fc18880de900f041409d47b59b82044c77740138026040a24cc53509311cee403856b842606c48718606897f16047d2421180563fb2104c21104120bba10ed1b119e646c4583821d189a087c1ff8c9b052e3edc3e88d49097d087610f8bb3160e0ffc01184071872155c1c887b51f6e41bc3e8821d1a7e342c02182390bd22b7430986d90e7508765838bb300460ffc61c855707223edc3e887b520de15c42b5821f193635240218107021e2be457d8cab132208726a4c23905522b741b7873a843b328c891824704c6099410e82ee9a7f327c0398c949a1704546584bb3a3622eca67cc06919f1341676987ae99f3019470f4cd5a03a464c0d44cd18d62326633686e0992f091c3094c4d969e0042580cbab07212bfe57f8b010cad30e6203913a980f0fb42734bb581ae20d48a14bb38b8633d25d6c1b5046d2eae2ab913a973f0f141d34b07a3621d54679821f21ee32c2300c423094a05248b541db8486084c30381b103b619f42bb83890c96153c3d780850039170e0088073160e1eb45cf80dd004618042e18e028c03180406e8dfe92df0e14017801d01a6036c4b74b9f8482004403980dd1baa06c45a78267039118063008b0716df087c24d4b4f80e62d3a5b6c2ef04da0a9c5b5c3450c5d2d7610f904a8c032c1c30087550f5a03740118b5d0ac63bcc7014b5d81ba37525a8c91b1df12c1e008807316a109b61368b0696a303745a7c0691961180610f8239092603741208dd500ca18025a6c5351b89175e347868b0bad2d268f091de96730abc15981da960f09c41774add84d20a8a546d1bf00b9126e133849a94473e3c350867109cd1fae15787ea925f09a482e475f84d2429224dc243054509f642186ee82bb1cac28740dd81ba057424d912514461b120aec0dd1446126c892913101ba126c02d815700be0f9c8f685f502ba0dbc153836f0e9e406434586930a7e09f2291d12523bd057654680dd0936016c0a8813f14461eb48a0815d00460ffc5b6892f0a460e445d98f551ba21eac65284a51ef643dc3af8d8c951b037424d805b02ae017c1f39125144647b43d682410e9e14b40fd9019169e2d245ae8b4c9447126c5118a7586de0202511c15d141d24be5a88dad176909f631c86430d1a09f23efc68b0b9a2ce40e3474f85620acc11b4623946e3e54497863b0e09148e2ee8b6d2169126e13380dc850f47b43d68429075644948f483a904d619240e3415d8022057406e85f5077a0a1c3d68b6f078e3e042bc8b6b14b90a1e0ae80dd050e0f667c08a8d078e035459e428782ba177401182871de6416c5a142878bea15e406e82410a5a47141e38b0714b90576143815d0972037429183d9144603743d683bd043e43dc24d874f1cdd148e3bf91410a4514b611c849384ce0a8a143c49301ba087c87b87ad22820574363852d23c60a1c3b98d4a850f1b1c01183ff00720df42ee8ef3050e158c404914b15b914b638380dd0f5a45048f6870302ba12e410f90f708a21dfc3fd854107fe09043118e510a5a111c3758a7482bb05743e0c3af1f11148e1de83b31e4d126e06e82410efe0ef41d98e6082bb0574249c7f101b9057606e87ad02ba03741ff91410efe087c87b87fb0936188c2b18f9d0f663edc40787d10f823e747db87d10f621f7c3d587c70ac6008c1ff8773216a2a641eb8f2d23fa116c29184930e1213da3e0cf3f0a6a180a311ce6f1cf2352c5cf8a98893703748a087fb00460ffc77985631756126c54c801089371bac0118ef30ac6177406e83ff00720df43e787d50f9a433480f90130f82206c3108043050e456c24d8623020e1b04221825900be016c1ed815109ce36925d5ce691a922ea68f88b9fa04a0a5a5b7c7dd01b9057606e87f102b92a66293843482bb03743d6824101ba008c1ff837d15320e443d58fb70fa21dfc72b85dd23e2099c730815d00b52a66120870701ba17f48a0821f23da43dc3818e511cae393c120823901ba1bac54c82670542065c02d4a998a462a64020898f09ba35042258a7496db158c2ae8e7c96d7158c2ae8e7a95bb2b746a443d9883e0f625b3c6c7050d2d0e2b18e5296830ef400840dd81ba004228ec67d223d03761de80dc87b31b1c2ee83ff00720df428e849d22960f64404838b0bfd2c1688a8f7c8c0f06c4121918c81bb46c4582860701ba008c1ff8cf30aba0e447db87d1141e3e3467b91f1002117fe2ee85fe960b46c45824b0f893a1322586c563160f15747294b058022008c1ff85f50c0e0c9c1c88fb70fa21ecc40780dd0c02180c24fc535093d180e30183d3086928f61eb84c88c0f46c43034a3b848608d23e2c0d721bd1dce2b18b411f391cee0088a0f23e233da303c607043e03740ba83ff20960a1464d8011141e0a5c29a87b71b89181e10f90f6897f326c8f18cee8783155c2dc43959f6e1f448f840dd8c0e03741ca824107820ebc7c083bd1cd50e5606e86070e760f04511802307fe0df425f80d714760e541b78a23097e035c06a802307fe1a4c0348e6b173e35dc62687b520de010c3b99019020e043c76e8dce8ee72e7c1b7869322420a9a362c3bd0f8912fe1d78a231476008c1ff837d20e228f41cac53d0a7e01a47358d771e7a3cdc3b9844b08421b1408d8395097d28f61d7907106de)) (q (ReplayFast.packedGroup 6 0x28c6364ad78726016c0a88f9d0f5617748a0800b06fa2b5c3108c4490470e4c143800b18e22fa45d48c9104ce29d23acc75915c91f066088c8316363222249c0291b590e4e1c9847d885a3e2a1c9c45f00160e4c23e87dd150d11f60058adf1f6e1f443d689f307b22f545af8be488bf002c1de83b30fba317a1c9c00b08be30246368be1150e14941c9445f850e002c22f8be510462fa222fc00b0f5a27cc1ecc9cf02ce3edc23e8c0c872710a41e2845f074d0a1e0058253092647b41c98287137243dc5618ac1043608345d242878016124c1c983d9050e0fcc3e043d984a61eb46138aed07b11f061298c1d15b60f6641a821304a21f041358b16850f3e9c1c984932282094c005828707b22f5c6108c1d139e030e29080c28727124c1c987c3a3c21f0c8384ba5994a2e947df43938926094c00587ad17fa0e4c5768aeb20010e4e2498bfd043e47148a0825300160e4c6964d3582a23d621c9cb4b07e612341c98be09a5b2ff410f91c5078e002c1298b4b0926450456f8fb70fa2099c2f4874f1a7e2b6c8c18ae0850f124c129800b075e0a1c5a54bfd9f1610a47d391de963b099c8954ad797fa2ea45e94a0187120f741f5861323861842249c4931f151d660148ad7157e1d645704551a04a253a01bc3c715f200da249ca0104722c742498b4904262d24106821b07c640e42a8826f23f6016a249ca010472087c249439398be0e4c6364bb180be09bc56d8ad9213d2cde02f826f15862b0484f4a0184a62cdc5d7826714012ebe8f0800b075e3e245a54ba587c640e4109821b043e0a642a84a019f4e2cdc8f087ad16920f1c5004ba188b604225a5d20107620efc6324b3b983a0ec460d4b379f162c762148b1c966b0fcc1fd8c6a963b099c7d3874d80b60f1c81a43938ac2009c225845b0e9a0e4a58dc94f1f6e1f445af4adf80520e3c4a7844b17cd20be4178c12950f30245f08c5f18da03c629280f0905f2fac642882f18cd27ee5708adf06d62ea464349f3882a104c642482f8a6e03c23edcc8117ce455c60747598a523812075c26f1636016a073c10f1b75002e073875921ee4784075800a8f8347b441a8b39038d1e4e06584948eb31e4c073914100161f042e183ff0f5a1f6c4f989fb105e1d624ffc157167927ee7a38d8b1ea23d4c4e787e922b120be3e085c30f26039c1ff801104ce29d441749f39ace046c777482f9ace2ea450747db80161d64073821f0f2600bc7c5826700b629d40ca818d189a3fdc326863b08a51f0e07590f68f27002c7d387598fba0f1a364c05b03260a9a322c36f0a7e06a230ad1c1228915461f187c3236a19d42bd86450aa21d6417741aba39e465430741318b1e00ba075c21f078d039e00587c10f5a3e2c13387dd07b60f9c02d90ef01d608e454381b5036e04c40fd821b043e00b407386c90eaa099c11c8233069243bc2e183ff00461e4c6ff86151bc215843ed40e78f82170c1338f8b07ce016c0758239150e06d4098821b03f643bc1ed87dd0f5a06ac4f9801100e6099c11c8233063604fc87783ff00461e4c0738de31bb216145d5882e81cf0ffc0118561129e1eac7bd89fb01ce34f48d68d3493f7365c8d68d9c8f271d3c5928f5e8c2b1e4c30a40e780fa039a4f9c0111a920ffc011856100e61f6e71b91ad1c2d06ae13380eb0262087c00880731bfd04c611c82a281d73e2c1f3826721de016c21683db00161f042e183ff13e607ec10d820d043e00b40e481ab036e27ec36480eb0fb604c489d83ff00e6352a098c2670e9e43bc7368b4b048e475c30a8f5f0bc903ae133874f21de170c075813113fd1b262bd867d0cf64212098c24723ae0d24133874f0c2a1adc0398b371ebe42da075c5c307fe008c7358f431c3e2e8479e86c9048e475c7af91f90636042c09880ea93f7099c1f3874f21de10b41ff89fb0fb62cd458e80731a592c7609f842d07fe01cc58e8ddd1ebe439c6c74b35827e2d2c6a28e691ebe439c6d149fb885a0ffc59a8073027e34e471690e713f52cd609f83ff1cd62e8479e8d770d923d7c87391f893e700bc3e085c31f161f7400583c71f4e2cec133805b07ce1d3c05f81c9036a27cc06d82ef16370d0c15349f384ce2c1a005c267001647b44f98033041a086c02d81571a16054402f83e7047242dc1194b1780b6064c1504a879f16099c54349f39f12002c143907122821f042e183ff0f5a3e2c13383e700b61d3c09f81510066276465289f3175e2c6c8738b168017099c0054a5b81a600c24ffc0731c65002e7c48f810f82170c3d6805f001627fc008805f07ce1d3c69f8073164927fe21683e7224a008c4ff80730af208e47a38e6d1e563d0c11885610b0a15fc52d400b801644947c487c10f5a00cc500c9d913e51d363d58f851f91002e02f842d224a3e247c087c10b860ffc01187ad13fe1d3469d8b4903f601cc7a38e6d1e563d0c0058e6d0fb63d0a4ffce331c42378471b8e2f1c2e148470249fb966e2cd47af8d9893e7017c21683e71f021eb412391d70e9e34fc4f989fb143618e4322868b140215ec4ff861d13f2169c5d84b3b974a01cc59d400b80163fb23a6c3ff00461d326a5ce330fb637823a6c11500861d347db80731cda253c7a14d4980e6378269dcd7900e634ea69fc05b048e475c1a490f0904f09042ee88268f831f043ee86c49a17) (q (ReplayFast.packedGroup 6 0x2c70391e1001601cc78040eb81d647848f690f72166406410d9113097503ae21684a10a960b5c84f403984de007c13b800b18a2301401c839300be016c216813f18aa05940758c5684ef007c042803900be016c1f1891b22a109be00f800b04ce016c0e481b522a209bc1fc83d91c1109be00f826700b607240da91511f1610b41f391e100161eb41c983490466091c202827704dd10162d285850776247a13bc00b083609dc2ee8ecc87b3371c1fc800b0072017c2168f0f08b614943f783af07763e242464277801609dc24a80eb843e03aa1c9c03900be10b402d91e121e205bc1e3821f238109de1bf8e091b8e14945d0426f89a63c3a01cd1e104d609bc30a821f20320f1c52d402184ce32948ef401f803e00841338ca50a4500de20283f718a1007e3738277003e099c8928c3e803f09dc00f802104ce016c09f805f085a0f641c9841b00723034021803708b614841e5879e80730e4c1ec823900b6017c21687ad027e16141cb816517ca40d4066847d007200b449e4165877205921ecc393083608e4607826700be10b4640852900be10b4640805b181e11f422d821b041a3d7c5fc87db23b21dac3fa4393847231bc133805f085a31b402d813f181211f41dd821b041a0f647af84a517ed059624b804387720e4c01b403993b2168401782d922e500de1dd896c803f1f7400f80390042002c01b8bdd18ae30146278c590772099c02f805b085a04fc62a84970016017c2168c5500b630142dd87cf0eca455c5fa816502c2406412382a2806f007c010826700b604fc02f842d07f2002c0398d331c1a439c6ca816502c2406401b82a6803f1f740058c511c1235ac010801f1e02099c005805f085a3c3c02d813f1e2204541dd8043092f0f2c1ecc45b1ad21d6c7e4404380163c4402183d90e9111f60178af905410f667c2896c87271eec2ef4179877205e201cc00b004200e41ec847d00160e4a23ec00b048230f201cc7dd001600841ec847d07ee125c01c91110abe0e4e1c98c1880730fdc20a8809101e3e143ea852d0b763014703803906fe0ee48b191dd0b0a13b41cc45bb96be0ee40398c4e8a5b3154269c0731c19125e62b849580e6383a1eccf1118a2382472d8d6b0abe045441340218dce00821dac4d323050a1e22d8a7c8187030423440218016030c2ee83b522821dfc0108c5118aa313c1fb837f076e460c3e686211a6a2fd2010c0c300160a1c1da91ed2282030c00590f3038e09ac02d813f02a235742028020876b09dc0058c3c84ef09dc008439380e6375a143c2411c9509de00580731be9030e0058fa71d99008676490e71b6d007e00f8bdd004a306200fc021003e350a051c37f092d002e051800b1f0247841e38b6f00171b9c0518baf00161eb40618aeb15da028c133805b04ee1eb400580c3184e0a1c647826700be10b46428c731f3a3edc3e883fd16be304a13bd1132165030e06187c30145030e143827701462ebc8f0800b01862d240fd8393183a31c463789af18be00a48d643938146030c5a4821b03f60a1c13b8baf23c2002c1c983b515862b0460d8bff1846152c2c2855d184216ec5af87d70fa10ed623e80a3175e124c11c91e100161d647c5826703920f9c02d82b304660d241e390f08727028c0618b4904360a1c13b8baf001630945738ae90a961f02061c28704ee028c5d791e100160df410f802f2382032c06d80c3183a2b6c56c8c7118be2ec460480290a9617747ce83e318da1eac292845b14ce3ebc5fb8447010a2d4463540c38146087c01780db019647041438277175e4784005837d082a030c6128ac31582306c5ff8b370bba152c29b83db07ca308421a845b00061f440848c1f0f922fbc24a80850252110c05a919509cd030e051821f175e030c296849281870a1c0058c4881471e441ec8791042620d405183b50726002c3d68c7301861b2460980d5167a477a364c0a3076a0e4c3d6800b17d6009c1438c8f0186322c1718fb70fa20ff45af8c850fee03a45fd40c38f5a028c1da8393050e002c64783fd15d62bb43c88835018647b436481c68f23028c1da839300161eb43738c26876b0ebc7c08033238a087c3c88e6b076a39823c8c3b1077e39921c9c6e707261e4441a80d5167a084c7c091ed22820a1c00587ad0ff609dc8ef86c90fbe20bc4118abb1572071a417cadb15b2071a411c2971f6e1f445d4843502ce321c28b89fb146d1b26109883504d61b223c8c3930146002c5eb8c1d2282002c6108287184a0ff40b343938dce0e4a1ecc9db07b601741278a05106a02fc1098f6b05510e4e0518287001609dc1ec8c1d04261e4413383928f232f84604904b150e1fdc0748bf687b3099c051800b07b22f5c1098b0710690f66143827700be10b420a800b07b1028e37380a28e9b0ec41df8f32897b10b4250445f8a6e12f21c9d1250e99028e05187ad0016312a061cc1317d6033429b80e912022fec22c87f7105e10a45cf40a3850e09dc22f83930146030c7ce87ab0bba158c0dc82870af24504005837d0f5a1f7413387fb078e016c0ab815108d229443c88c6d0c422fda3c8c37d0bba3e743d58563037215e446587911f6e1f4421a84ed1889030e051839322820a1c0058c7119063224061894e81470e4c8a0800b06fa1eb43bf87fb104617747ce87ab04ce016c53a815115ae) (ReplayFast.packedGroup 6 0x1ecc3a085c30bea13b45df8eab099e312c1348af712d6127a57bc1fb08ee16fa57ac5c3004e00a45ed89b9182d2bae008826f15ce170c2fa8c0309da2baa578cc0315d701b45df4ae99d86170c61f4ae787720efc761426f9d963b641378c4695bf09a48d94ad78d6e3b9c36f4a3f83a628fa562c249215e0f84025477d92ee121c4c9475b80a6336a365c1ef050518162c38ca884bf1df412f458d885e3e62292c3e116f10136026800e8833136c37143bb8cc24574365882a828717a411940098a4a12940a183bb083216343ad87ed00121812561ca671c1d26fe4df8a671c652af631d864b0af92ae6328863d089d2ac605f850102dd2a1e7ca82a693cf2a1c4ef85a713cd2a1e2d985af1535299e5338de10ac23842533c55d0abe375a2e4c5c92005296e1a1837294a345e44224a3f8612465251dc2af06120bba1b0c343032e05c21aec1d321f10b361b082cd06b920be1ac8ff922b9209e4178a3f104e290a46cc9ab13ea23646154a37a3ba3a3a506cb431d95045608c81151ac111d62368474905f1ba441747f5880e1fd2074c3f301d1059e1de8166902f0fdc888409b87f6026a115c3f504551e460c788168d9302145bd44b18cd61e4219bc3370d9100e61f98038810f12c4043400d87f20032504c1b1147506b60af81ac939f0ef44e749f984a224a21c1c3fb0705031606290da8fc70d24597461f892a2e8a297c41f0c3d0016297844707f6128c797914f000a1f8a4d5c01113563b324ecc3f50a56445a210c149094a148421049ab877a13b467a83f313f231244ec8e0113563f146b38eef00de14ac746809b1b8227ee091907493b313b40368cf4935713b467a89ab13b23a324fcc03f09da354a4d5c4ed1355276602883bd176631244e1c12d20e926be27883f0935701bc67a491d8b02116437a89ab085624724bdca2700aa270a268c42b22e10fc600883f1188a1344744800b00d233c2268c01107e201d462243f187e2414477a43f187e233c42fa84ed1d910fc60089185048a00ec00884d1082a01b402580471bfa3b241f884090816041c091812d06fa3bac77a8dbd1ac6024422685dd09462c143f18433099525b610c904a927b3ef427644d189a23bdc00890671f1a461a268cef70022394449e8ef51d9213b4678806f00da3a246fe8fc51dd625b426887ab1ef6091483a82692366048c096831b1b7a44346b1496d9f8a111c775493d8022094c74482b900de33c249cc7651eb524d60968a04925f04b402349278bba058c888491f8d8e283a48dc50f015d240617a87c088eb11d423b8a4a91b324e449a48cb9112314c2248bdc9113112c2238be2905f28fc41788278e22209a417c7091481209e38b8ab090470a741878b329043249c2ae85611849202e50489f90b5a28323fdc3fb0766146404d475ba27e1d6c6b4441d8f9610723fac6d912f51fc61d48ed100651fbe0aa91648fbf14f4444455383ea154c2cf44ff836213fa3cfc00b04391086210845b0f3e133a21dc43b08d1030606083a521b6167c0fa801c8fbb0c4c33787db8e621a823ebc19f0b1e0ddc1a082a28f871c5c17c47c18576357c101479185ee025c15f477f9d0208ec725476b889611247634769933e266c387898882cf0fcc0b34759817e01723a4cc4317b604445f947378e6e389c60747378e6e31e408a8d7e8e6f045c08c8be68d931abc18e465583ba37c43c045df880e1b64771443f887e031404645bb8ce21a821f3c24307cd168624a834901ba168224ac4950bbe01a432a85bb161119562ef807500162d4a327c3e300bd177e24a8aca8b77100c39b4495892a2dfa296cfb3025a14b22d0c06915f914b63208655055e0ad422780b4842b094410a857303c5148e2f184071db513b6005800e89a712a4273434989a60d2403b80751579134e1a4828500ee01bc5938af1001e12562f482b30562093411a4349869212540368b228693002c1a444958692194c3278641056619541588af100e62ad41298495081e2c2457a8aff15fa0ec4269823919da012a269c2b30926446458544a187622eca24bc3bd1765125612783e688fb0acc158892e880b09441f3440385660ac4123915e87cf084c59c4059880e0162074c3bd01d10e4e1798fe310310d2658f834900e60e4c56243d987be04121c9cb5720a2003a1a4caf700da2c7a006c40307fe3c32003c007001a458a01bc3fd006d0b5e2ab8ea484ef1f3c8098b0084e715c4410426f8762170a0b2c3ff166900961fa84e90f9e08aa010c30b11b1007e1fb9135101610045b3400b80161fc4005826704e5002e00587ad003e2e6400f800b02ca007c005802122822e3c5c683ab17122d1c1fc802500862e4a012c00b043e43dc5889141171e0eac5c4837f04ce3e9c02d8b9502a2009458c4021803e002c594802102cb1b9c5694021803e002c0398b8c803f002c3d6801f172e008400f800b0f5a1f7478440eb885a1da2010c01f00161eb40108d7101d605943d6800b1c2601cc78a40218f5a002c00f802102cb1b9c62d40218f5a002c00f8e5f072e3c540398e1302ca09047918fa7004105963d6800b00e6384c8a08f1b07f2099c02d813f02a2439c6e5401f803e40e41f18f8a804b00942ee824116c9007e373801e80730fdc1fa8f18803f007c075803923c2002c627801f01d600e400f80eb23c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a0d5c5a522c206aa009d0cf0206004c4c2c3e51e75256e2cc85e3084e099c31744bb9336265c4aa4441868626121e0c4410d7e195a133c68d068a1faa117c30b059218e4157863106d606bc25d41ab878208bc0d5895b0546076418581cf120a439416481ab058618fc1e0822f12b60a8c0ec85b504ce02b44ab819f0caa29dc541846d1511266605281b321ca0e142cf495b92b608bc0d5830b1352099c33e82c9014a266444a9062933316bc486833292b708bc4ad89a91332099a4d4c3410d1e07dc3f5499983560c2c33e82c9014a243c831495b835601e44ad892c930b004c0b6498186860d8c8d390ce92b70f040d581d9154523be0cc9190845f06ac03c822e878306ac03c83c1045f0a7414f81cd045d207640e88ef14c112ce259890e92af0c2c06f494d928632cc0398cfc92870194802480b980a31440368bc087830f040d5449b81523daa130c30b055e0b2431c81c7035e46320dfc2c90c7e02320d5c30b058e18f431c82c5015202948cb90f9239e169403c82af09361fac1b58343068a0d041b180fd101608e40d581bf15be16720dfc239008e06fc1308a9d153e2a843fdc709141d09863fd85af1396271c4f189e50d5a07ac30e82608ff728cc55489e114422a9c356861d03d209820dfca0f037e16ac2d38957139a26a402080e317e506fe0df85b313d61c244f641bf933227a402081bf182d06ae18582c70c7a0b1405490f9239e16943fd81ab005a250c4a2ca5d153616b4551494394ce2074477897302ee26b2477c5b11555202e1a2830b058e18f487c91cf0b4a23bc14f802d13fa1fec405881d0b6228423fdcf610ff6167a477c34506160b1c31e90f9239e1694133859f0b3a1fee213875e89370b1418591cf21f201e43fd849a8027004c07e41f583ea43923fdc01b07d61fec14e82368ff7099c0fb877b87d617ce00d8236896716cc44a449b836a4392133c9e71eca2a8a03cc33f00f20b1418582c70c721fac0da849b04ce035c1b8449b870a4392133c33f061601e416386390fd618ec0da826322563dcc31f82c50152465c87c80ad09aa1dec5ba90990966163c106907521ca0f741f580fb04ce139c11884d1047200cc1d785f3098e126c46f45f38be63b1a3bdc7eb036a02a415791430152002c872817107d23f1a0e4c1b5039117ce5d98c1f18f6124c63e453980da31ba24dc8eb08e22372133c8e111de11c448a40fb90da21ac238887480f30c2c19f807906e206c412180fb1a16098c2f940fb86160cfc03c83710ff61dec4a181d701f6126c0b840fb867e01e42c7826701f60c2c0d883710ff6090c25d8539140a046443990e484cf0c2c19f807906e206c412184bb05860abc83f90e481f70cfc03c830b06e21fec3bd80fb0362090c25d8267163a05c482a83e321c9099e056833f00f20c2c1b887fb0ef603ec133868d0d1606c412184bb0586163c372873284cf3fdc292905521de099c0b849438c0e0dc23fdd02b0cfa181a3bdc7fb06160cfc03c83710362090c13184bb0be61dec7b947fb86160cfc03c83710fd6342c31c8f73059240ac7e3824307be0fb47e98e8504ce2b3c57d8065164904665678b7d02322c923bdc77b1f8d01e606b80788ef70fa487247558eaa1dec4c084f5131d1dee27984f113091d564a2894309de2532135c26b00b50ade03a801084f729545ec41f9986601bc5e34079832609ec113805b0332090c4258079013b027453f8075231102766168e9500d2336203cc0ad06160b2431d86390c7e0cfc0cf8193033209ec12190ab044e074c4258f730fd619cc7fd80210362032c15b803303f2195401983af00b605943aa8733143612cc07f807913a21dec803844b004e02747e782968ef70a3450c8a1d090628923aac1f9209e16648ef4655874a119a13dc33f06160b2431d86391ee619f40d882af04f6006432a427b8326066418582c9067e18e43f5863b1ee609ec07f44bb86160b2433e918c8667418c8e74289855e4062130c3330512098418e87970ef501ee1fb8b2a809b00440268c2b00f63794074914112b503a607483f100f6379400890f70ea903a600884bb04323a2c105821707e20134615807b1bca2d545a983f901d2335c5b190331d1e3d8c0218e8289770134615801112b63a043fd83af009a30ac00883f91c760fc425d8e83078a3a2c290894f1f6e1f4415c8a3689770e5c3fd801107e201ec6f28b5516a60f1c110820f2066016c86084bb0ea91fee1f8801100f63794838875595d23532074c04d00d230aa026ce8100f637947e28e8701d2335c8a090a107e236a428c804d1a9a026c3fd83af15d50136096804c81d300441de807b1bca3f147438011082e03a43e783fb1a4d03a603d8de520263df46a68fc1025a102c02389ab20263e741248e3a80f73a0403d8e870eaa30ac2c38fb31b523534074801080f70044740806d19ae01ec1d783b115d72e74741407b888e01cc615806d19ae003c2058049020e24f471d80290a660fd403d914f07e2128c3fb8da895d3059c740461187fe0e4225ac5e9049629a40d886110c2615d42b78d050d6e41fc32b84b507dd2b9e34e8fa90cda183213fc42f04fe00c401983810eb23fba4b5cfe10c5509be008826f187a002c2e1c06919d109be008826f15ce2ba420883f70aba2bac57a82e31f6e1f4421a87ab1f0a) (ReplayFast.packedGroup 6 0x1484712436b86d6130c2628a7886d729bc2638a8a814b0b0c05282af21ca06cc1f483eb215a0f02135cec71b6e04346fa406181e60d0c08382090026008407d80ad06163ecc024804707b60f74030826b232a073c872426b84d60a240bb81851362131c4dd43339bd6386c0378cb685130134008806f19610826010895681fb08240fc8c6a804303cc1a180fb002601e406b8107004203f402483db07be0184080822f845e09ae026895f19dd08be008822f04c301bc026422f9936044465540fd820e076407e8101002e0fb411b420999de019c02641ab87b60f7c28840f380260c2c07940fb80260c2c1a080f386e21fac31c801f81ae0b22009c22f07c201e4185828901e641d407d807901e6007c0df830b045e0f6c2ec82af0c723cec13082090ce618fc1ef8013075e06ac01683331eba09ac133836b0ed21622199c50d0a22119c1a2896e837f0c2c05281be85132824163426183261102104c20906ca08bc1ee830b0bb2067c06f80a5066600b41ed826105460a244d4869113ee42e2130c209045e0f74185819f01be02948728079055e073c163863907b1082611783dd061617640cf80df001600b41f083db075e06ac2a38fb30fae155425b8208845f0c2c11782c70c7203ec0528079055e09841ecc36b04d7098c0da8a59046d0986318830b045e0b1c31f80ad232e03cc02480130bb20ebc0d5826104d601442b683d90a720d8c016858f209613542c4854509a6151a2c7cf210f3e323229cc53901f516263aa8513190e087478e456d81f60d1429cc0d70b1d0f664ce8709133d09ae13085d90c620c2c11782c70c7a18fc31c91cf232e43e4079804900260ebc0d582af04d6099c3f58363001600b410483d92096417c3b4854509aa10ac5b683ed0a2909ae31882e504d6163c0cf83d913121c544ce43d99a1208745e84261845e43e40798013133508be18580ad002603cc07d82c3045e21ac856886d08e211b443a87db10dd08be0d890e4826b200c2c440fb803e0c2c164863f011a19f433986390bb203cc1628013015a0abc01680df06c609840e3829b039e3f4432a80fb003903ce00f8199015204dc09a82c50812276a00fc5d900f2007c01680f3205602a433e82c5049e276c117912f07b103ce0248a0507be03cc162401f80f2007c05280a9234e064c0058440803f0c2c00f80de896f046467c85388413002c5e5879f1a05046665d8cf9181d007e18582c90cfa19cc31d863f0c720b1400985d9075e01e4157819f06c6064c0cc836f16b60824843870102323d7411c87550ed23d346438d8723c63c72009c1ab00f20c2c1578107003e004c2b686b5096e0b14164822f03a21cdc31c867d06c6082408c44b78ada041c03c80a5234e4364081819307be12da35ac01f208915b600f8107008e004c0d589cd033e035c0ec428986160a240f982a283b3041c010811a83a30c2c4b04119a34e03f489782c48027087c08385d900f20c2c0ec867d239e07442e685730592004c17486430d1a04642b686e50e6618c42c791a7140a2b3c5b980dd0f6915b6185821f03b2473c0e8867d0592004c08c80a5020e02b483181dd87ba0fa4270411985d2041c056819f0b1e2814872872f02320f741f484e680270c2c10f81d90cfa0b248e7856d03a2007c08380ad055e004c4c890e507ba41fc27084e70da21f5a009c30b043e076433e82c9239e029400f810700f20c2c15782a30682035c00941d9803e0abc4fb81d90baa43e40ee850f035e0daa0ecc9d1003f041c0ec819f0d6a007c06b80208d6b281406b82c4803f01e40d585d9075e0a6c0ec836303260dbc00f80d702371d2469480e78236039a00fc239020e2d6c08091a7210e0f941ef83ed0d720b1403080490c5e094435a87750022283c4d5801f18951dd65e38c7d18ee31fc375897a8d6b08744c041d9820e01e418581d907be1ad408180a501bd1ad635a8245219d1ad60ec83e107ba0f6c0d58409139a155614f830b055e037c82590e5014a073c19982c721f227dc31e85d5036a2db42d141d9820e02b40ec85550092433c27383e903b2155414f8107035602b418582af064a12a406f804921ca02944e681cf066627dc87c854513c217522aac107015a1dd425bc30b01be041c03c830b055e02940248119130907660838079061619e48ca8ffb04a202940ec90d9020612dc37241d9820e0c2c8ca8a05039e271c12881d91ff619e414f81ab015a0abc4e690cf13ee138429283e90d6a264436f855513c307d41b549c79ff61cbc87286310b1e0f8c1f490ad068a14542a249ad969e2bc24cbc26f135526168d381030326261422049819d8e30f408d8d5c927f0f8460345d9835601e405689ad0cf219cc33e8f81058a02a449f90d91f6617644cd8973090e25e22ecc325033e273410f85d8927f26b47c082c5015218e41579143132e3e0416280a9014a26b433e86730c7206ac03c80ad055e24fc1b289c6927f163c4f0829f0bb209142c7834513021da449f8f2093c30d1402389810ed2283a4cbc9ad0c720abc0cf89c706ca151a49fc00b0882469c4e689c70682265c49f49c7a03200ca4cbc9c70ef92586010819f01bd24fe0058961127e1e7c4cb49d193520a8a4e6cc471b7e042c6ff49cba18e26aa2f5c5eb0c5d271e1c58978935b0c2c7c082c6932f01545e54013940a)) (q (ReplayFast.packedGroup 6 0xf74309857c8283346c5e88073198104061a2870081fb2fd4629811117b9030e0618b2100ea2cc207dc0751e2503ce0078a4e818701c40398b60815b08744a640a59696315a03ccabf158e01dc56d4063981631ac0368bc680c32f8c6ba80751aa90086039807500d232ba00fc5a71e41004e185801300420b941b8801f01ae082c162401f8616004c01082e506e20184185801300420b941b8801f014a018c03c8a350616004c01082e506e2067c03c84831461018e052830b002600841728371033e018c1b98707032602b426386650d5a469441f8839105a1e5406b82c90cfa03040618483134e19744db40c380260c2c01082e506e2064c4e040c1866a0c7a056c2ad014a0c2c009802105ca0dcc38383710326067c0f280ad152e277447e89bb0d06197c1818335018207d454785af234620a441887ff0f1e1de405d8a8101860b1c0dc8202818718fc33e846715160e5c2c540c186060c2c16282c9037219f454585b30cba20c43bc8202815b0294185801300420b941b88193015a120c4e240ad80c60294071801306160084172837101ae01e4009830b00420b941b881930332067c056832509860b1406081d91f7a3724007822e8183130c08083e507be017402480fc814b02b453d830b0026008417283710332067c056832500c60dcc383819300f202944e98a73136228ac32d833501c61ab4422804d0f321e74148882d1082280c32e91a5008a0daa052c0630616004c01082e506e61c1c1b88199032601e405684c5014a26d4517833501c61ab44228dbb0f3a469c42082c90cb24692052c063098a0c2c009802105ca0dcc3838371032601e4056865b014a03042d980d7059219f453b40c18e0e131432d91a310561f848d28a2c814b26944e4833501c61ab452891a480c70c2c009802105ca0dc40cc80ad12f20c2c009802105ca0dc40cc819f00c62624241899a80c70c2c009802105ca0dc400fc673003d018606b8ffa8043030c2d291610186018413583d9037e008400980630b4a0c2c111802d03ae073405280c10b6221d400e40c190e20072052c8690039018e061806104d60f6401080fb0616018c33e8147239d018e010806104d60f6406184bb0b4a03ec00980790616018c163863d0b3a167c4ad904880c70084030826b07b2030c2da84bb0b4a03cc1a180fb04ce0c2c03182c903a218f42ce859f084e0e9431783ed0a2a037c0cf83671e6a0502031c0630186169403081bf01e60ba407d826700f202b416182af014a06cc00d85530afe03041d185ea80c70084030826b07b2030c18591951ff603ec33c8147038a16940e6802d1332018a0e2c02100c209ac1ec80c3061646547fd84bb0b4a06c44cc41478b4a075c25d8fe50a9a16744ad8fe881870c2c0a3867901861cb435040c38026051c194806104d60f6401080f306860ba407d8267055e073c144903d0616465433c80ad0186016c1048219209626241fe81c50356144c233864d0ca210f437d84e10b461b942b985d48187030c845896d04110ff60bf848312810a26009814705123fea194c19f0e5e0dda144c0d706ed073e010806104d60f644cd4147839e099c0a380130512035c39983768513073c030826b07b202b40a38325004203cc1a180fb04ce0c2c06f83670511030e27580c30ea9073e185840b01e60ba41338079015a19cc87c82c9039e02920a3c40b00c209ac1ec802101e60d0c07d8267002601e40cf83770e0e1cc44b1830b015a0ca4022899d0846259c4a3899512ee264c1fe814712a61df40168970884702b4194899d0cc625e44cd89691292267c0a38955005a016c4b9838b0139051e35682ad0d06079c18191a310521e54421878f2302051c422440b80c209ac1ec802101f6004c03c895d028624b446c43fd8cbe19944d043d98332463a135c49b07b210247d9826a87b30f6407d830b232a19e48dd80150dca1acc83d43d9804203cc1a180fb04ce004c05683d906ee067c0cc850f05130ff414489a109062632144c50f0512263c3fd898a8513120c260894b13460a2438584f31a42474c7a643fd92ea25f44bf870b141d0f6603082af01e60ba481e80a9002603ec876825c8513252c02a896484d7420416240a9815204da030c0f3068601e4185806107da23bc0804209841209ac035806f1c3d09ae68a807719750976008804d00ee0a22030c30b11de0182119c51f0a3637a2104cdef19c601b475641c59c3a37b40378cb88283262c4c385b312a1018607d807901e60d0c8d3904705890086079834300f20c2c0838021033e01848d380de80c720744a24061815a0084009819f06ee1cbc083806307c20c2c03c80fb00920182031c30b015a01e400980fb0042067c1bb872f00c2018c82280451356102c3064063861602b403c801301f600840cf83770e5e0184822830b015a01e4009826701f600840cf83770e5e01840798343165a05040e2862f00c50716083886682830c2c05680790026099c010819f06ee1cbc07982e9039e029406f4063861609ac0228063009a05046e18cab1b4209742b18a1e82830ff401e81411bf637547018cb10946108c0e24141821a393c6778563028226f2030c107219e24fc0308233208e095a030d10f008a101c3094021820e03cc1a180fb00f202b418580210412469c03090cf064a149482391948783) (ReplayFast.packedGroup 6 0x23143da8a0f0c7e0fac00d823707120e1c1f190c51fb60c8431687db0b9619dc48788cd090e23723f0c3eb07ba173c30647df862e3e3a3e9ce8106aa37d23e5c23507d6006c3e9830f0f951f6e1f583dd07c618b42e2860c8faf0fac1ee86128fa708d4854858a8f972ccc3e583728b17162c1b947cb867e08da3dac7711d951e7616c8fb48f1f13f4231477f833e00ba3bec1d5044516be2d7890e8ee316941f583dd15ce1dc22d5c5ab11291dc64878695141d1da634686b120fd0dae179836a8ebb025c6a145b780961dfc61e44b58cde15ea11ac28504d60f7411a85b7048e28043ae83e309691d761c283890b362e245c98b990b0a24322d7c5af112916de11a83eb07ba0f8c1c289ef0ee216dc5c887690dfe1d7464b477587d60f74309829b0ea91dc61f583dd15cd16de1f184bf0b6d1da61ee913a8b6f08d41c48385121e243480188950b6e1d9e1e388cc8ebb0fac1ee838907c61b6c3588ff4846b283c1f583e907c608d416e82e90d161a344f78b991226243c375870f0e222e3c47c88c520b2065c1ba47559222243c38b88c48e930f8c14d805e8da71b4c47c423587d60f7411a8c968e1b0fa400c818d100d1b4e4888715121d08d6142826b046918fe4898711121d18ce4538713115d08d631983eb0036091c11a463387ba0e1c35b8a1722751886489870d122114561f483e3215a14522f8c1f10b45179e12983768bb7136405584508b1b0a64316456f8cfe114a06cc3e90c76036226ac06f17a1123646b88df070e0e14247847710ae1354469443981a606ea20ecfd9233e18fa031cc6b1816018c03b800b18650e7e20e91828483394c1208c4680b312bc02c4111894604444ec439b8a76201206cc4070c9a1b4c1cf40878ae631bc0438bcb096e01bc06b8835186d021e2b98c5718de0ef424686330ae6315c63783bd15ca15bc2ba8ae30aae1d2463c8991080e12341be87cf0f9a404c7c28391071a0004221839b191610e46328385085203642f383ef17f2021c2ed8621190110e62b98c6f1916315c1de8575072e17c41e3847108721a8c531439b880e315c63783bd00b2163463283c7082210e41cd86a308e2233a3a4cc5718de0ef42468447071a3edc3e886338c6645048c18c80829f053c903474388262a6239bcd850a4e35f2073c0e71a5635b237fc1f71fca18a236ad0f901651b3e2f4860c8d7f407c3f283f70a621b1c51e910a8837106c8834281862a0a0235cc6b10cda1c7c36f41179bd614ac6f441158d72045408b8c428d7334c460140cf8e86033a197cfe305990c0605c832f0f1d080e18082031abe12c2350c3130d411ad60bf80551969037e06f82e706e91ace1958fd88d3f1374557407b882a01ea339d15d233216940dc82228cbb0a3c196835e8cab0c3c14f83728ca7066483b465187ee10d2324c30f053e0dc223dc30706e1047e7d8847a823b0474087811e8297038c0a5463f85ee466a31ec30706e50346068801283ef18a40fb862e8c6b47347264117822e2f6a2bfc75f0afd18ce6078077001630da2b4c5530b3e0e2400e45678ace18d42b4428183de0a02304ca9115261c5c51c45d98bb21fd2087c011021e17ac0058069195517ae03a804c8bb309cc49045b582ae1f9a2d9cdb701ba26aa2d8c0bf06a23dc2220c3c30a56477213cc2490362110413c45a186e241dc810458f860e0c3c0ef458b87d6006c2c4c33f068208da2b6c5a5078d155611386be8a9b1b3c36a907e8a0b19e416444658a0a11920a5c335108a052c3b8879a8a8b0d0c0b843ed87e60df42ee83ec8137004472583bd22d2393c29585451baa41d40968123013635022a2c5450021151e88c826915be048c2a987668137026c6d045458dce01b46624539843e14961228adc841f087c3a5820e8a3f1b8c48f8a788a33091c15444d384a626aa264c23d00991316682861289830f6c31944bb8e4e1bfa060c6ad0181126e80d8cae88fb01bc65e44419f760782211c3f5213610d2205c60901bd100e0f180a910690fb620a8db922c503a61f6807501d10ff6007802087db0fe429583bd088e0fb403a8d910fee00821f6c0230226128c8a743e787562bca1f2c2ab065e3e0c1b543d986261a7a1d1c3130e6216ea1a6c9ad00210a061a6828086d7199c15d43678ce20c62194c67322e90b2e339830d05950c961eb83cd0a32111c264431f88b60f5c1e683d3076e148418f876309ee186c8c187cb07310c7e1db83cd0fa6460a107c0310066083c0e342c5882e10545e742b386de1f7a144c4d7089d09ae5a982b3056209ac122828884d72d4c2018b710c3e002c13580dd058909ae18f8b5307ce100c571821f0652187c56c8b710ca61904157857d1582158c1358a29037a277a18fc32916a6100c30f8b710c32002c32986410b4a1574192857b0c922a6c2c28367063e103c56a431f8c3e037418f43679606168455a432996a611f45c1432596a61014109875c863f01943f142c586921f8c0328b02858716040b542b5832e0172144cced213909ae24a8267877a124a119c02b235108be28f8efc841701d456541f5855e0ad47cb41d1908614848be41cd979a073403a81d083b3125400841d189da2e2a0e7c3b7086907362768ad0818714241a880c70e0219342354079818601e20e2cded046637aa0dfc06d177906ce35f907e828f))) (q (q (ReplayFast.packedGroup 6 0x143c04aca0f012a1b6a085c3e90032040c25980fe81a315bc273409583be041c06c8a0f07d2006404a846f055e19e43da81030ed2042c06887110efe081c07387c109ae218c24488e2840f041c2b940d1855e19e43b480d101b2283c464870f11821b8c88f84d710aa122445e410b81b21ed40ef80d1141e1b8c15786790ed2006408383e90206081c46488b10e1e230426b80b11182041c1ee80491b6e30f4071810b110206546fa4207855e19e43b48019020e0fa408183dd0e221dfc45d84d701620c2c6db8207058e1ae4447446f83be041c0688a0f00320e1423780b5015e403436f84d70cd222fc23b88c08dbf077c0838019016a138633b8387089d11be3ae8a0f070e1c44237867708a511be237864e87b3041c1ee83d888df077c08383e907ba13846ae810707d200642378f7701fe431436f8207114a026445946df90fe0264441446f91c60264457409583be041c0688a0f0032231c237864f09ae237c04a88ab016a02646ae4095941e077c06888c708de135c46f80d90f6a1b7c3e0885f012a35723e0c679223d1b7e08380190dbe02c23dac67920591b7e185867908de041c1f483dd0032040c45c82c71b6e038c44686b9832a1f4c6fa8e85021630f21ecc04901cd077e0688a0f10e60f643ae81df0eaa136c2378a0f01a221cc1ec875d03be1d5426d86698e3623e2237c7b511f50b3e3aa8a0e83bf1d741ec887301b2283c0ef84db0d7218ca0efc46f059e06e43ae80d90712006c1c2850f03be24443378fe70aee243445488950b4a07a417986670f8111be507875d03f619a431083d910e6244438c846f11f10b3e16790f9059e1d741ec887301b2283c36f84db0cf23fcc3bf42cf81a2283c1678755059e1d741ec8873141e136c3efc8f90f6b1c6c487478f869608da3bfc77f11fe1c4447d477f8e361c4c48b42cf8efe0b3c334c7df112918ce489871311f10b3e3bf887307b2136c334875d01b2283c35c82cf0c651dfe48886690efe0b3c454477f8eba283c38c83d910e6188447c889508df1c2426c845711d6237423788cc8cd31d741ec887301a20364507877f0eaa19a4482477f8712136c3bf893b11e61c6c483477f8cd223cc38986b912151dc624188c68ebb034446247459e0e1b1c7814709870e0e143c745fd8cd2226c48285fd1d991b7e50786db81a21d52350c671089d19a61c4866f0af9193e06c86e2879f03644e54329941e0fa41ee8387003221dc273871710ea0d9c2878671026302bc22940d1826203440cb819d00320fa407f8329218a00641f480ff10e6222c10388b6865304c4068819f01b20e1c1c283290dc614ec26b846311ba21741d1c47311d50ca609880d101b2283c1e7819d07ba0fa427383a3057f243c48987091221034650780d10c9e0afc1ec832911f2244c26e870b12210f6606c83d8865304c4068818f07d20f8c32782bf0a220664097832911f2222c42e88dd1152244c04b84f31add193e06880d9141e1b4c37184dd0acf23e448784e58906237215fc0d90d720c4c1ee83e90b76137c1e740d189ca04c406c8a0f003223e406880af016a159c1b386770dbe1ac432740d189ca04c415f8019060e034487e85f88c9f244c31fc70f121d13961f484e501b20f7437184e10bab19dc1c3845289cb0fa41ee84e5009226044394567941e006405780b5033e0d9c369413187d6006c2b3823106ee0a741a081308acf0ddc15f85a5053e1d2412285668b6f006c86e458f87d60f8c1a08b6a824f049c094837522ee0cfc8e8457387ba01222b3c033075e02b440544b38a023f8215fc4b301b20e144cb84b3048a12cc1f5838900360e1486e82310b360a7448682bf1d9512ce1bb84b3070a0274327882323bd03ee07d8c58896703647e283d98dc60f3e4e58910857f16ac2d789050cde0f6215ac9050bfa244207ec4b31209039e07380fc81b303643da424d870a477a11ac235049a23fc38488fc849b1c3c38a8918846b245448b870b11f504ce1f182b481b318fc1f583dd026618342b886a107d60f74099860d0ae215cc31f8235141e0e1c36982bf049a036450b82e906e5036650786d306ee0b1c0cf80d8849b18fc12681fb046a0b7c3bf83788643122446e42bf8c7e08d416e82d506220c1c83f80d9941e1b4c1f483dd00320ddc80b819701fe02bc02480d9023621ca099c24d03f608d41ee81330fd616dc44d41338c7e464c11a863f0f3a09340fd860b13ee1dc42fa83eb07ba0e2400d83e3070a175419085a302660d04599863d05aa0bc42c786db115224141c381c10cd2159c72e87fd0e8a0afc047844911ba19dc22a4321849a07ec30589f70c7e08d41f583dd07120f8c00c83450d6218f41b9832105aa0c4436d83cf01662414454885d11ba07043ae47eb80362e1231fc63f11890b3e0e08e4a840f038c6db4201840e0b3c10047e7876e3a4a31fc24d046a18fa3e5c47111cd18fe14a8e808643006c2b981de849b0934190866d0d160fac1ee8389070e0f8c00c8f8f0a1e407416a831710a61b6c448844f112602cc04b8d5c86431f2c1268321141e0e1c31f834f1dc2243c38d88f909fa23ac23887d78512237231fca0f0c7e1f2e3e588c4851319dc144424d846a1f5c1268487987a0adc7404321912a1ed41f5838900360f8c3a7823706421a2c2e787e121961adc64c43218f96) (ReplayFast.packedGroup 6 0x1a2c39887270a1609ac05d80bf015a23fc473888504eb13d41f840ad815a222a05fc0bf0a8902b60bf8cb100aa00cc1d780ad07ba23ac44f84f10536012c6064205840a42b447c88eb08ee243a102d0ad046a22544888093049a169438382850e52002c487891304ea0c0c32d91a30d5202fc414883106c2210c3bc84eb040a0b44377427581261c1c475890f1226222c32d91a30d520cf427a827d1051097e45c8393115508d64888093049a0a9c44a85a50e0e0a141c48385046a1cd47b488c5121e243417d865b234607a47f84235850a2444049824d05520a9c11a87250d1609ac1c483870d32195c1f583e90aa908d64888093049a1a6415388950b4a1c1c1428389070e0e1439c8f691fb6243446288f9116e07a40c5832b0eed05c65368170840f0e2425a41f5848e15e20f3c6130aed03c61d980f0839b07d45da41b3868a06ca041c0830871072618a85b0832b0fd42204193839a09aa0bdc2750391033e1de80ce8297008c30841338e5e106208ec43d08c9024e3608092821b0fdc301410b87f6453a002c10d00090406121856a81c70f0c24c40cf87e62ea2061c74d1305000e1de8002818310141e440b987120e142e44093941e02e436980c10406244c067885d0e1223ac04980c308e223742ed810b032a222c439838907c60e1400581771962364c02a80e3113e22dc7b48fa522a9033e060820312261c2441e40c382f6080c489834501260de4188847f10b9030605c890e81770f8c1888a8c817305ec18980930406244c1a28374812702ec462809304060fa41ee80b901a20674273819d0032067c05883dd00920fa40cb80ff0d16046c43c834520461c2414280c904d6434a05cc20307d20e1c1f1838501720b9c1a2834311fe223c288846b135e23c205cc0b901260c4c1b940b98406244c1b18093062602e484b84ba81730fac2db829b0be6080c48983e9003600648628fe122aa055486e80ff053e4102049ca0f059e024c369819f10b9024e5078093059e0a1413580c10da6033c06180b91115033e00c80cb06c60da40f282bf0d1a0bbc38480c88187033c18282cf141e1a0c06086d3057e222c0ce810b218a21cc45b80e3055a1ab419a873e8183065c3694093941e1d5450780930da606744394093941e033c38a8203020e030419f8093046a030c85540938d06065c0cf8101044e067c0838019023a02bc09983dd0092226c454885d0082024c13d411d867e18f2080c10700320fa407f83eb003608c419f863d06e6195486282f1112e22bc44788631146079c14682ab0172015419c825e818322dc00c810707d2040c50783eb003608dc1a0863d0da6041c0ba82030032065c0cf80af03260404060885c8203065c44540c18d5a0e1c07180c101721e6c0a5876d09d6047408084b9098e18ec22a88dc832722bc447886301260cd420e40c3870a064c061885b08fe239a067c2030176231c48b8345019e0c1c1b980bb118e283c10380bb118e080c48b8a0f10ea15cc36981970266042c44690c51172038c6558bf300aa16cc3ba889e840f067436940cf941e02ec46388ab019e1b4a101ca0f0dd2080c15f40cf82ea065c0cf819d111a217c43a80b905ee024c8cd80cf0f1506ce1f583e905d20cfc0d94203812a283c0bd820701a22374287828b115a19ac7d887dd0b4a24241c5820311a10a2e507820701a22374332817b012a3ec43ee85a501b22334101c4570b8e244434286a91152241444a890d05560bd40e0854903d2080c85688eb086e1d1c3c182ba840722a4101885c840f244438588f882f7231405dc0bb122103461c3801906ce19c42dd830b061a04c205dca0f058e02ec068820702f60a2c507809507120e1431088dd120a03643848f690cca2334475890d08ae1a2421b85ab0a92225428788a9055607041b587830f121d1c3f986c30ac90a2e507866f0632188446e885d0e120e8a05dc0d1040e283c05d828b02f6188404a83eb07c60e14256832906023f9c316432987c63b7c2e385ec86030364466428b858e283a05dca0f058e034405d417b870e19c41858329089d02ee1038a0f07120e1c4398621113e222c1858709065a2374475868901760f3c4828fff0cde225418c8fdb05f6079c145885d116e05ec156830106ad0f3e04a838b119a115c44a850f05f6079c45481c107c90c2e1c384d90d410346507835301a21d54083801906160d9c28780b48617041c00c891a832b0d440ca8ab081a30344103ca0f06a61d5206cc90507162372068c0d1020e11bc22880d9098e237206cc10708de3582068c0d90a1e283c38b809501a2081c22588de840f0e1c33f845481a3041c1f483dd070e034206cc107141e0d4c06c846f0ea90366228809991ba02644544095941e036404a86210eb9077e31988c4812b193c04a866d040e1a2c0ef810707d20f7400c8a2300920b5483f86b70206043e6ae810f1879081e103809503be041c00c80b506ce02ba06cc30b012a077c08380d907d20f7433686b10ed21b7416a8a22861702540ef810701b20fa41ee830b06ce139c4e581df020e081c00c809506160d9c05a83dd07d2139c45688e1013235b426188fd02160f62185c30b03be041c04a8207003202bc1e7846f87d20f741c384e70ce2114a185c1df020e081c00c80af10c222b40498d5c858f244438c88f8840f)) (q (ReplayFast.packedGroup 6 0x243417c81038b4a16b43b3408b815224440568097044e022a064c0c901c217d448880ad03de025c1f5838907c6040c12b8205028e05342bc85d10c720884018828100ba07841a081c706e107861c483eb0bea095c10281470c72024c39a834d069e071a081c0a901c217d448880ad012e0f740258227020615e42e880310116074e1a0820682070f7402580ad012e089c02480c90152244404981ef07d60e241c383e301160c3c1a08371040e1e441118fc5033a3f04018805d08a2174c0f08efe8117024c383804d002201dc46288a9116e0bcc195808b0d65032607085f5071219042be8b451ab22dc2054c0e101520fac1c4820503ae19f40a340a9855e03842fa80ad012e0f740e9875706ba095c7e08fb308ba0124054803101920d0423d40c99222024c05687350e7a0d3c064854281c3025c48883eb07ba26ac306814d0206076405680930e6a096c070834f01260f8c0f391cd0de21744365906d00b9079e1c38385142e0f1c7c3410381c2244404980ad03de025c1f583dd07120e1c1f1830f0682088c081861f03ce012402582070f220dc4018805d1f8a3f040ce85d30ba23bfc228875703c31ccc4f786f10d01040e05681ef012e0c3c11183411222024c1f583e907ba0e1c00c860d0c261f842b885d10062081c1b8865320e2067c11381030fea046c22990ad10de11d443640e1815a07bc04b83eb07ba03840ea804b0c26078418781e7849a293a0f0c3dd07d603840ea86130096244404980ad03de025c12d8a4f042e080a070c911012607ac12d83eb07ba18340dc80ad03de025c0f081d301c20c5c10181e681c3024c1c483850e6a3da4070425b8d161a3439a41e187ba006c02581e1149e0c2410141eb87d60f7430680ad03de025c18781eb1dfe09360078b95040507ae18783eb07ba183405681ef012e0f8c4f781eb0407187c1f1805d001e40cc74e86251e2507ae7628a4e83cf092452741b3921e04d648685a71209038648688c5121e241412688a8815b2444070891301c20f8c1f5862f055606cc0a681e7053e0f7430680ad0e0e025c354889f121a24140f5861d0406152474f8ec11092157409a41e787d60f8c3178913113e0f8c02f8097121a187415a41b381c202b41f183eb0c5e0aac39a81b31222244c383889f0d5224340f5861d04062124401890f0d0e24120d9c91101c21ccc38383e307d618bc04b81e705be0b940d9867d113e244c155890d0d520c3c101884710921e14416890f0ce622a20f3c707061e079c4518371070e0e1429e819708c621f413a889c83cf0f8c1f5862f05562434487891303d61aa430e833b04062e0442481e7033e065c42e82d31115079e1878370829b173c0f340e181c2006c1f5878e81c30fac1c483e3070a244404982ad0e52038431681f10b3e1f6c0f88389070a167c2e5814d0b8a1a341f1805f07d6227c482825b00aa222c3a7906c84b733f468b85630432332a0a6c8f908662332070c0e114361dea035c06b00ce3022070c91101260ab439487270de6038444f40ff986201946f440e185560c3c1f1805f012e243c15a82bb01c201bc14e40e191f2025c187890d057610cc46681eb07c6017c1f583dd070a038466d8cd90b0a338c2e8860d120a33942b182191985038627583e300be01dc03a825b19621dec85b8155111632c41f4801901c203fc80a814d03322acc3b782d310b90aee1f1805f07d6006c00c82bb19fa08dc85b837116ea1fbc64f8d13089a114446e42bb87d6006c02a888b046e42dc0aa8370856b0f7415d8eb11a3201ac03380551c4631cc15a888a857733dc1ee806f00da01540348df3111630ec15ac18f00910aae1c483850be103263468019070a0f1c15590d5005a140427e80c8855b0a7c14e42ab870a1cf42e983c6853f227c14788c4853b025c026429b891a0a6c244848511f50a6e42d84e510bd08d614d8859046a215a14dc29b046a11e446b429b91ce1214469427b853609ec473848f11d90a6e42d885f08ee216214cc3e9070e0f8c1c2846308ce031c288428b870e0e14063846a84fb245c27788fa84f711fc23c88fa849b169c3e1423588e611b442d4231868e29a2103c3dd0ca60122101c61d2099061e101818703122302101c8550316216a05dccd907623372056c0930406246204bc097070a0e2405680bb0b4a400c1f583dd07c62434118890f03ce183448285a90aba1584109800b1cce2ecc2c28c251cfe163402541e787d60f741c482070cde07540f34231870a0e2405680bb0b4a400c48685ad0b4e233448282130461025e1c28389015a02ec2d290030426243404b890f0b5a169c4668905046300b42bd885d0cf60c8204bc385071202b405d85a5200624344888213012a1c1c1428019040e24142d48663119a00b48ce885d11ba08c414f86d5118a0b2c0c382fd1152025c197423187d60f7430685fd122102ee056821f017507d614f829d046102ee1f583dd0176183411a824d048a07d2126c0ad046a02ec482824505320f8c02f824d18ae340c0348f10849b084c586423581760fac1ee860d009607d4102c2b5113507d6644800b070a3cc478f84a11e85046625b81191a2a01cc5e540bb815a081405d81d503e902ee1f583dd0c2602ea102c21f015902ee1098578815b00bc4888093046a0dbc12685a5050a0fa41f190ad040a) (ReplayFast.packedGroup 6 0x9ec1f483dd23761e32020c04507ba01040248093055e19e48dd8769011d024e04980b380662312049c8f9008a024c38387130e36244c668890e812701141ee80410092283c06480b30d621c7c34f890f01260a6a059c0450166023a05fc35f0cba0cc445140b3941e032405f80b2819317d40ec8138817f011435b80fd115222dc0c582f306b61e84421891322fa0a6427788ea8167062c02283dd0082012c02483e907c61b9433680b31156245c05f88b922da089c02e8511111a228402a84f3051e091467040bf85e6245c32387a1108645f48bd84eb04fa02fc44640b3808a19b41ee804101260122020c033118a0324020828504d6037c50780330272011484186b711f202cc14c84e1116a11b445940b381920104142826b01be23e40c58011059a1e840e88912811f0a64270823480830114064828504d6037c50781390d622abc047804111b9023e02280c9050a09ac3b4867901be283c09c86b1155e0fa41f18019011e036c2868115027a42b4059411587d20f8c2868033215a069a06dc08f07c60324142826b01be283c02280330d2604e43588aaf01b6069c06b870d0696286c1348fa5054e07c40e340db808a0a1413587690cf200cc1f48019027a47440598a6d01b60d2c8348a1a811f0f8c02e8033034a0d32020c04501920a1413587690cf2037c50780330d2604e43588aaf06a2010438287ad011e0d3402286b106a21c14142826b00660f8c0d482691f4a0724153408f850a09ac00c808f031a02cc2ad813a811f05c409e404180820114064828504d61da433c865901be283c09c86b1155e1c7c00c8509022a45b408d813d011e02cc030825e823700640c68155217d045600c80b502ee04540aa811a82ef21d4238886c80830114064828504d6037c507803302721ac4557871f0082230206fc033008a077c06f80e0827300cc02286930a99032601980c9141e1a4c02281338022013403a806f159630f45df854d001d049e01981e1053d024e049806081fb0cc419588ba819300cc06480e18fbe2312064c707006601143368feb03bd02fe14588ec81330a4c44d4061891a42b4030409791f611b4476406189061f2a020c771117900ce1f5801b0b1200cc2d0806111ba01048388045012e00641c280d7015e00bc8cb8219078d01062ea80448067011404c872f06ca0dbc396872307ba025c0248061008219243a4802f00660ebc47c80c9196202fc4a18bb30f3e182c07e40c9808a026439788f9030a038205fc3e907c60e1446e891310e640340c2850b11d613bc6064041808a0264397836f0e460f7404b804900c20fa41f18385019221bc46b88990082300c0c0817710b602fc44240c9850a011404c826b06de0f7404b804900c2032443940e180c2025c435809906de0114397872307d20f8c1c2818902fe214443280bfa01a142c7c580be819306140648041113503261f5838900360e1c00c8abf11ba19dc32b91331a0902660648a0f0132038431f88f881330a141358045013219dc3b4891281bf19b43b440d3808a0e1c14440c980c20114058c3870fad025e0228387012e0262049c0ab0125026603088dc812719dc04940978cee13742274093870e137422a4061812e07ec0308045012646ec0174093808a01847fd8443003202c4009c0d300250186221801901be02d406481dd07ba01240228873013223e40c284c301262f8c6ba80611a6e2c4c58a80690e6e0da42a58ca081bf03240228093012e07ec0178199062218c41ba83450a2a0d141a082e507c601740648389070a227c445858f122623e40bf85a303a638e435a40c9888601141f480190e5e03240ce84db026607a42f3813921ae049a064c443008a006406f8ffb019202c4173801281bf025c0fd8443003202d401780450e5e0c440cf80de837b22a40de889a83d30114397819d09b604cc2f3813c83ab12c43c48779040103267fd872f00323db47d0819f016102e61c48387019203f434780a90cea3f72054c389070a02e42cd4097812e225405483eb003607d20e9c61d121903868c9804481530c3c383858a812f0114507872f01271cb447c8483121d0116022829c8117243c23888ea808b022c44a8093011602b4183809707d60f74148828d1136227c02283410c1a02a4024801100ea01bc61e800f177d02a604580ad012e0752049c08b053a02b404b80e10b4a2444054890f01262254146889f03a600ba049c0930e0e22a417c81b9112a0a44146889b113e095c2fa822707761ab445b41e7801e339a0eac653005d05360078c2c828f008c41240e1870a022c8ef40c98b5e243205cc3eb07c600641c281f70ad218a2056c895052a2312054c08b070a00cc1e385a50b9a24442e38895120a22a448681c10cc607a4480408b812e0fac1f180ad03de244404980e10bea02a406481b90116051c0ea814d01721c9c3148eff001e092424341e1844e22da0a6c0930e0e0e241c288a9121e0be42d28135a00604d20a3c0ad01160d0406481b9015203842fa891101261c1c0f7809707d60e241f18385040a05340a388a9121e0be42d285771f861bfc31c864111ba1e0477f84890eb221720a3c2050372024c39480930e0e051c45482f9121d051e2fa83890b4a3f0c2b3408b819206e405480e11222024c38380ad07120e140458205029a1cd47b488a9121e)))) (q (q (q (ReplayFast.packedGroup 6 0x7ce828801103e60ae40fa41f780ea2efa0fac5eb177d07ce0e980ff84c20042035c06b01fd07ae0e390de82ff04d40bf417182e211a2090c085024217e20afc15f0df5049e0e681a0811b0bac16c808d024d021e2ab8087072200a472941e9886204520f2c4470aba0e3204cc1ad06de1a4c04c87a9044a056434d826d2396164c4eb40c184a2178c06082130c72190c4f788110dc246d20c3c407030d07861fa851b161d07661cb81d883bf14d463f41dd87e60fd462941d9877202920ebc0cf17c906de0138be48267101c2f18269048e44ec35e8ee30bbe19d42a981b704d22b7c099896a83ab09a412390dd15be0a942a9836306de3e94315842b0d761c020e9c269224507460e387608393002c66641c3825e07341cd418b831642320e0c21f0bae083a0decce1028a339a0dcd1ab08c612ac26f40f7836229a407b801c8367048c50241318bde04c20cfc533012d06762f7826909a105b617682e902da41620c5c273022906265f88e9117b1061e2f190fe82bb05740174185813601320c1c00b0fee3a620c0ccc7001638f20bfd0d50c2904ce2158133085627bc7c9810a82fb0efc851417780460382071d0bd23aa1fe2065c0cb01c5006600c8a1282e300642cb415d8032102a0a2c0190a4504f600c90628273006483e4135803240e2099c01920c904c600c8eda824f00640f9411b80323e4208ac0191f35042e00c83ee820700647ba401d80320072080c23915b903f61fb91ee81d7006410981b120f24394080401384260854009802e81d300640d8824b1fae0b0427f409781d2025c2f58c0281d3025c005834c81b303646f540e1888e20546d740df804230040378bb881b303a460040979bee036412280970426034c08082a881a7091412985e101a5025e06f8df501b2427420483db012e0ec401d8dfb013646dc2b187b30f563edc4078f850fa20fb427184bf1c05037e26980d881b7084c2014097812e32c206cc09704b9034e00c884b049206c402583e10f5e18ec32585591eea034687e8576819b128c05c40c9889a132a04bc6e7012e17d40078df4817f0064204804b085a12a4114805e812f414404b40b9888e14ac08540b38bd21312058c01901d502b68628ade8153006404a8145218902662548b76812f003c708409588561d7a049c62b0afe109c2a9408f9d32003c6704071877a10d2033c30903ae473a032c06500e201d40338e09001e32d2038c0651bd20ff46f3406580ca01cc0388cdd09da3a52045cc09180a300403784ed1771018600c834f03e5011615c8e9e808301a466d4033a24a10a412c82c3075900c62648e4a803700a45eb40198066231402280610062243c02085a50036283c0198019070a1c44489876905aa0b841358569050a02b404c877d036501062d28389070a190433a8135017100c603085a50036010402291bd1dbe00c2030c033118a010400d8a0f00c2243c3888913011e2374384808a811f034c020406180c222a400d8095008200cc02280d1237a237442e808f120a03644668457015a22540e081d4811f011402091bd10ba006c06888dd0cda1a2c03088a900660e241c38fff015a225413581d50cae06e40de860b1579018600d8a0f008200cc02282af0cf21da446289130e220574487401b808a0104395801b012619e405880610166023c17f8707012e0cc40548358816316041c485a50b5e06cc0eb857a81531e9441680b3011e0bfc02280410e0e1a5c32f80b080c3024c05980450066018204bc041008a1c8448940938082011439089130166024c04c81270d5e00cc05682850662023c17f8707053e22a40f78661063a1e643cb8787105a1e8c33982bd06b60c54066885c8127024c45480b30662023c17f801b008a1c1c1c288b7012e0d7c3d2882d0206457204bc18302fa21cc8b6888a812702cc198808f0036160402080450e561c1c45482ff0712206441787a50b4a06cc3c386750af606e48cc408f80820114395890e80370104022872b121e02cc02080450e421c1c1c4838505fe243448980a90662169404788a922ba20a4418882b10661e5442187790f0a1e9c049801b05620b8445b85a30d5e468200dc045008222a439080a90b4a1a3c48980b307d60e241c383e30cae19d448281c311360cdc45b8127044e18bc155801a812702cc02080450e42244c198870700661a9c35b86ed116e186440c82ab0159023e02280410e4202a42d280b312260cc434782ff0e0e00cc1c48387070a0abc33c86570d4e1b4404788291066210c3d386ed06b218647b3829e811f1a5c32f8fab11b9006e00d868f0166010402287210e0e00cc1f583dd07120f8c1c2862f054e02fc2d1826b02fa07942a685c1046e01248b6887b110e07040ff4061815a28fc04c404181660184020835504d6037a020c08f00c2037c020804509ba0fa413587e3205e082c008408f80c21c1c01980450126023c3f18cd501c1023e06f8061808200cc0228389070e283c36b86d1011e195c03084dd01262c9440284528127060c0c5886e811f010402286d9032600447e2834880c3283c047868b0d22018404b848c811f023c313808f0066061c02280410da21b5c1f48389070e195c13587e3050a40bc099408f811e010402286d7070e006426e8130811f011402086d10dae0e241c382af0cae1a4416e868b0a0a) (ReplayFast.packedGroup 6 0x33c3e78be72026021c61c40df825e073428c401380461c1c142826b0026305a011c02300210206123818a8047008c2d280850b85008e004804f0e0e0a1413580130b86020406f8105004601a4691402380460fe40a3c3bf072a05f2082c0691a49037e0348cce8103008c1fc80df07f2101c72983bf0e861f3c8098bab0295013e0088707050a09ac0098009009e27cc0408c551842046c63b4081809e0034383828504d6004c004852718961bac0828147183e00a40338c790a822a542fb918b0101051e08280090e0e0a141358013009e27cc099cc17023700a40704105987a013e0048069009e34046928d1d00461054070404f80d20034383828504d6004c2e18023009e333406fc067010b0ef410e4067877e046c0be404f8046104c0704013802600248a68a6904963f5c1a386cb050641e488282d90cfa04f40e580850591004e0e28012801b00340b2814718a1004e00984070bd2092c30940138012013c009879d1dfe3f5a009c0132261013e12580090c1e013c50d85752291013e0a98827141d010611886ca80273ef41258009002646d430791f723ea15d43f888c30a8201041098ed100ce00b40998373075a0cfc80891f3020a42fa020c1b10375004e125860f0aea1a7479a85410c12283a004c1d303ba013c1ea800901be004c0204031850a00c20f2c40103c907ce1db839e82ef0ef40bb407187e601c2074c13501d103861de80e082a73ea40a9417d87e605f20f1c13516c5018e2088062839719e456b41bd8e0e272a02ec9bf1585004e02e81dd009e08544fc80131ff501760ee804f07aa017209dc159034d04ce1bb830f005a06f202ec00901be04cc020401980ba1d6400c81cb005d02e605c86c51e0103d60d381a901ea04ea0eec04f1f7a077402780df001244a402041dd809e037c89841c5849624a20ddc8c321ee451a0a9c81f1f5a078a0a2c1c50a5220da06fc04f1f7a051406f414f8376004206fc0df009d029e0538b9a820b04140a781530f01037e21391f5002201340c3807500ee037c60141d3a252013a0dfc43f003906f60d18a5b035106ee1e181ba830f061c00841bb877a3b2a0c3c04d00de07da06fc40f16c501ae035802181be008403b81be82e70ef474d414787f207720a2cf8d009d044e8428a6d20e500160028bf081f3116427b4049809204aa066c077185903260398c2c809f0ae4027406b80d62f1424d405987f60162027d051009e0d32060cc21129e3202056c06d015902e61e186c51e0902b60398bc2814301b404b404fa0a2013a049c3bd017101661c187e90191013e008804f00b217aa027c0ad01260284029842717962eec5e083bf0ac20fcc4a787b30e8201640278bbd17a207f487440ad8142109c0498059009e014c04e8069077a24941f9841700de30545078029169a05f2027c04f02290166050842701260514029805903a6061c29f86d906de02b439e82db0cde1a8a056c1870a7e1b641b781f50e7a05cc33789d50ea1024e05680a101f201a406081bb03e6024c02981130922008c1df8147019906ee67781130046109c0a083bf019a051c0de81ba819b033465340938126331207cc0a1015a030403480f90bd507ce03a8cde81f3050407c8cee82830ef43cf40f98282109c1df80f9037a33140ddc3bf00460fe40be87b3141e3e943a086950b0216f207cd1e3193503062e180ad815a07740508053084e030404e8c1703762efa060c1dd0bc6027406083f10dea18a42c08c17077a00a41308bcb177a158407c40c183e603045dd41f3882607561de802904c203845e341bb877a249420b894f00de3edc6198a0f0fa237e20dac06f179103060378c14815b02840ea80c107e2025412380ac8183109c2f189ef0bea1254134824721ba2b7c3af82a3018206f400b81b51fc240640e381550375075621384eb037a074e1238adf1fc21d7a0dec36f0265050606b8753024104ce134824705490286004804103a60752049c23b0099010602090891d4101060208bc300de30ba020c0750081018e20984171a1d012616d8759044600ba004c2b9014207cc1cb80091f7a01248988092809300240508fbd03e60e5c04b806d22620802004c0a1072e00240a0806303e60e5c142826b026500260318407014207cc1cb8619012e01dc0368205041208040de8587009232a40838008840b0e5c2fa849500c607cc099406380c600420a0d051012701ac100406381420e5c04b807700da01cc10280a1072e025c039806d082207cc129811900c62eec0ee81d91782253c7db87d11bf20504134824721ba024c15285530e4646d47d24205a0a22ef20fac2710dee0d9454340c184e20d8c15240a18022028489480c0823740943a140c1818207d42f540c1818202847de848a818303040fa80a11f7a046c5f880a11f7a2ef40f981d90842051461a411b83e602847de80c103ea2ef404e83f3080e07642f1811b073e30d20fac0a103e60e5c89840c181423ef4060820500de07d2102c0a101820132050c2b90141080e1e39070814307cc1cb81d50141044e0898caa828f15841ff81468143414400885eb177e07cc008809d0bd60ec41f98411072e01bc60a8c37005205f43d58fb71f0a1f4426784e30b02080c0fc80ed085637e40508a0e84070e5c0a280ec83e7074c0f9420189362f140ffc077012d)) (q (ReplayFast.packedGroup 6 0x283a000c0d1000e002400885f5092a006c0008c5b18aa314c02f84511196236c04e80fb189e02be1db831f0239017e62a80d7013a03ec83890fd189e0ebc07c845b063e23a408e400181a2001c004801113e6006c0008c7701c2009c0148be51842035c87e400186fa03440038009002217d424a801b0002114402f80fb077a232c625816711b62f8c5ef831f0049017e0048151000327cc2fa849501ae017c07d9071005e43f41de80f90ba6148403887cd1f0a02bc0008029227e306a057c52100e21f3c80980e10bf6318422180ae80bf0ef40fc811b0269006e02680d1000e0024008801b18ba315462b85210786027402f84070a7e1b6405b8a57235e043c1e389891ec6054c0c786cf0c6a1ce202fcc57078631542908c5b13e60034629805f1196010c24e8c4f084610a489b80e6803700440688007001202f400d83f1077a0fcc0828c93191a460c02187cf18d2404c0a9894f185104161de83f30a7e02dc0b3918300b62f9c3e783c72026054c4a78bd6803727cc00d8c8718ee017c0db80e0803727cc00d907100be0f1c63f815301c200a4614401b877a232c228816714922f8c1e380e102a6006a05ec0d10022001c00489f3017a04140da83bd07e6148421a87cf2026273c52a81578db214fc0978b3f05ae2482082c0d1002206d400380d1020a00420a8c16714a904161de83f323061f3c8098105129e07e409ac3f323061f3c80987e5088e07841c686c10aae01bc307824b177504761bf802481f70f141d5815a81c7146c8ee40d1856e013205bc53f01ae41c4017812f078e1fd449081a30852047476883ac80bf035c838802f026a0f1c1d58429224a3d8c1c081ef02ae28ec81e8623032202dc02f8ab91ec20eb205ec4d518e9022e6a78037076a36aa024c06d19b100de1e1817280630ef43f34007809a001c018803701f63c4c7e28624806f001c01b8089006e0044018800707e201dc03a809d0326022c03a8153189e0edc56981e318b617741bf88c307ee104c02480bd17e9012609284af02a2328c52940378022001c07180371f8a161c0bd8077012e10a45d38048806f0044018800707e200dc03b80750116034462e40e3802200c400380e31f8a05be03b806f1965038e018809c806f08f411f8c188063038c008800f000e00dc01840e392be00440718007001e01dc7e28cb081c7004400780e3004103ce812807081c7257c008800707e2038c50783f30826003c29f80750a420ef403881670f9e2edc0d8901301ae03cc5e18171050d03ce49b90fd12562f2c808855d14fa11cc1c640e3941e27d4068c2570a7e1484503405b8a42016a01bcfc501e500c603b847c800f26ac0b78ec702de004401b83f10a361274003803100ee01bc04b8cb3173a150c1d788f511ee01ec046d0671c2500c601b8007049206c4562884b00960ac4096812307c21ebc83d86430c9a18ec3258323011a09e40e380d0800f0fc4008816f000e00c403b806f012e2e9c65940318a3615e403b805d01c5001e008806f02de0fc401b800700622e9c674403199d2428415c8ec306fe0edc11587cd1d9e02446db4007893a146c209800719d20ae47b18b9d027e0ebc11587d50f9a206c3e38ecf09f21164019400783420ae47618031093a0edc11587cf0f9a407c7c28ecf000e205c8d48a0c834315e467d8327076e0f1c52e416f8022003c0b781a100ee0cca0d0c16f0342003c00883f1006e01bc425812d02ce32820d0c16f001e00441f8841300de33340cbc521077a062e81b807082df004400183f082cb0efc10440e38a862a2201bc011006e0fc40b2807518a6313c04e849d0a36104c1db822b0f9a3e143e3913f01c6001c62d416580220fc4007807502c900de1f8801100ea00dc0078165800607e201bc07500ee022c2098037013a314c21491370a3612745fa803d02a6306411e8165075e0f1411585790e3a1f3448189270f8e038c62d4165885244dc5fa8f63027e127475790710fda24e45ee415393fe3d8a0a3c3b707863192082c06f179502d61248a1480bf404402f80b481f311a416d843a815f116c4998a85091229aa03cc07923fd017e7e580ae80b70ef452b4019885e42f402583810b0e00640b7402380de32fa009c3f10022004c383800902a6008c0b283f3020a051c29386eb00262a5402f8fc5077a425407c8a2700b60a3c0cb8a4281f30fcc3a187d51036096418f881280bf149c20f842900be096407c8435075e3d8c1d3811d022903e62148527083e1bac3ea87cd0a5e206c3e3858110260eb41eb80f882cb008c0828fc500ea30f20a9c703231647aa011c1470a4e1bac38380090a82008c54a83531ffa1bf430441478022041400980090bea12540a980750342062c828802907e6019c03a82850e0e2bb4645814702c9062e0049051031506868288c5a82a7054c03a81a120a2309a0d0cfbd15da059c0748bea82a7397c7de81528317104c03a817d8052038463e416582ce2faa0a9c07518b5051e87b812f01ae08842da805b16660682082c0870025037e8288c3a810f002c026404f80163a7a009d0510026061a011ca950bee28e2009d0510022008c004804f002630f4043810515c2321406f81d6820b0ef401483f3080e09dc3a140df843e037a043cc3d00520fcc0438c85028e3202043c02907e6019c64583bd0e86) (ReplayFast.packedGroup 6 0x6b4077828504d6084c22283a081df01f404c805300023f142bc8c3d10420ef40d6842523ea0a1413580ef06d229747d28599074a0bbc0ac90f481df06b421291f5050a09ac29d884d041a40640e3813a80fb000404c8b5d0002026403e8835084a47d40e1809e80fb3f1403e8c57077a03ba03ec09900020a1413584b900f903be0da8e5281330004072809880af015c5ed40e593720316121873a814b084c303824302a2192c2a787ae813f084c30382430a3a41e204cc001050a05d425c800680fb02648a08fc5058a0fdc03e8c3d077e253c7db87d101c901f62af91411f8a000421291f5038612a41fb836f0df2029461e837d00520efc4a787b30f561ec4407881b1f9a2b345648bbf18962f6c5f9803b092617fc225807d22c608e435584a7054a1c1c000825904c605ac0e385830c8a1b340838667013d029629d883a81333f1460b4007812e00041358007013203bc05280c50a723bb2062d14118a62f1c63083b7016e46dc0c88517018a1eaa052c099085600042d2855f18863b1c01483bf05c63edc3e880a50ee642d436083d305660392077c185183d029611c804b008e0f842a3409980023f1429d81a5014a068c04c81c1075e000410f8fc5187a158c0148f9d1f6e1f4408090b507a6039607e8a0e814b0004254842b0a7641540e18fc50c3245047298bd718322eec59d841701f20552003c0970002068400380a51386039477680ef1d8e0ef42498ef081df000410f8239102235847788a0f019e3b1a072c09b000102960008c5318fa31e46308c1f016e0ec4249821f032208e44084007800212a429d800701ae070c097864320aa191462640079f8a000400380a5043e03945ee8beb17be02dc1de816881cb3f148a080e502ae313c13380ee82af03947e283b702ae30f2052cfc518ae02940dacc8b0482124a0b4c4930a6a08e44088bec82af3f142498c4a81cb000410f8fc50472204402bcc4b02ae30f2003d1411f8a0b140008c271ca62f5c60c8bbb18360df401383bd007600ac06789cf18521eac53a80071efe458c12c8bef00ae01f407281688343025c2d28203034106a60da8c1e823f035c000853b038604bc1cd83c70d22191408f41a18b4a15e404b914100020fdc0d481a10abe06dc2b683c308a21dac52341b79ada360c65082111ae506d66298c7d178e084463041a19cba39d40e48e630342351a0d4c097034b3f142d281a384de00020d0c02705c63ee41194193800202820c8c52b03bd063e1fb81f281df34440348c6680ab00040c74041805601a4129800b072e10542c28233026a1ee41e583cd0eca106c12c80552256010400b831b03222f6c0778bf2832312bc3f781e882f3091c89d88110aae07ec0bc418fa0a201aa0b9c52b0a6e302a095c5370a5632da063c4151ec610a409580c70066164440d83af239103de07b822a82e329a47eb8115068e44b20b1c5dd02c6205a092c6d9024905a61f982970f561ec47db8f851f9a1f44240807082b7105c209808e82af033c50741558a76309c04c8c2882a732840678d2081c7038c63141518b723ba483c41438a423d0208bc4b90a66045a07dc41701f504d611983b90fb104962f48c9681ef402407b410f87ea477207bc4130a363bf2020c2470285005612a80151fae06c407b8041021d04760d8884b0492043e00e80a7026d04160b4894e81ff105c08d40fb882a339a07cc9cf204a03f2073cc8702ce2fb205ec02916d20f4c070409d81ae40c201ccbbb02362f1a000c04d00720004009809d22823f140c3409d807200040099141013a3ef40c3409d80724144008806f00ea000401c80132282002404e82c503aa2eea05ac411039d017e20b8413179100e602689ab0022000402f8fc50e0e00e437180e7037a01bc05e9141016a25b44618d030d4a1a5455640bd8e0e02f205ac06f19f60edc05a40e780be3f14000870700721b8c00884ed00de039c07c896d11861a9455680fb0d2a347a07dc0010e0e01bc7e280e70a622a4c124884b142a405c1498a4081f326cc05aca65078e08644f88291016900e6008800100be01bc01c40d180de33a201cc0391f8a1c1c6749141017b3cd42a08707037a1b8c54940399f8a00e4276806f017a03e41de80fb078a41c422880d081f72c3467786370d8e20343b98fb703ca394a07cc9b301f20f4c2088b69199103e607c8cc90236343207cc0f9199a14d405b40f98a6210d43e784470d7d039e3638cee817b08f4662405f80be013205bc3f708220ec46e291b680bf017c15b8c3c80bf13b4498401b961a15e45524001941e03fc02f8fc50002006c29e80112282114405b8cff017a327205bc451016e33ba068c37b149103167c284e3123a133a05bc37b016d02f622480b78a5629c202fc0012282061a02dc3a719a606fa00dc53d1f82035c5ba812d0a5a41c41ed83df07c2415c0d481a30df20db40ac82ef005e43540f781f1078e0eb42848bad0bca3dcc399863b0c2d001e29e81550fde049400380c5034a1c8c2894007895205543f791af018a2562000c00720a2013400d80d1000e00242fa8011092a0004203805b18ba315429f86d90a42027407d8c4f08b606e453e405b87e20fcc1be85f5092a017c62583bd02ce460c55d8bed0f9a176429f812500b62f4c1e2807f063e2f7a02fc3f3077a460c3e7901302ae))) (q (q (ReplayFast.packedGroup 6 0x1b4007801b012e25b400d8c3d09da001c1f8805f077a007a00dc00707e203940038c3d09da017c00d81971775006e0078007187a13b402f821f077a14840b3801b031602745eb401b877a0fdc0c581f31835003e003800f00360074276800104b9009e2c38d92803b009c00e84ed00f9009e013802f81a60312013c3bf003a0fc420991690782062c04d401d87e200740138fc5161a3bb424e851b005e270c6b2402fa186016200ec01d004f06cc0d880a4803b270c1f88fc502ce000c1df84131a8e14840c5401b801e13b40c3809f001e2084276800700be0fdc1de801b028637147ce838d088e307a00dc01b001e13b40c3800f104213b4003805f077a0fdc00e801f0202046200fc3f70a42213c5ff401d877a0fdc29084350f9e1f5480987411f3a0e44729802717ae43dc06b812f03f619142df86951851006e00383f080330a1400081fe801f001c007801b003a0a1400083f700ee01bc04b805b1c1a32cc7b18521230604fc3ea881b0032382c07b84590066023200cc09707ee10242c38019018e384a00ec28500020fdc03b806f00b638346eb805d1966460c11e87cf203e0ae48888e128037003c142800100ee3012007c007001e30f400d83f7003a00040a28e991bce00dc0ad8e97086a01b43ea87cd19b2206c3e38f63027e08bc22c803300890076044801b1d96002c00e8413082e340200ec01d07860fdc21a87cf0fca0fc4763824520ea24bc08391591ab9007629585211e2d006e7e283f70b0e3ecc8b48e990116379a007c00707ee003c00d800b22d2018c00e8cff1a02340c67d852b0086127422d83c31a0e3b948c186e90f9a3e141cc909d04d217bc2c084c0803b3b0c1fb81f307e1006e1e3826b07ee00bc74c8b591d26010c0f98e9f04fe3362007c3f7185a313c62a800b03e62f02003c00f00ee001c026400f800e007400f801b001e000404b8425173e116401e806b012e01bc4b683bd012900f6000809700a637ac08b80fb077a111c6d780930fa243f43e4879280370004023801b00ee00c65d380968037006c023852b09d6060c5d38dab1d2600c401e84a306fe01ec0224047800205bc00080491bcd007e003801f001e012c00e804700d6061c1de8091000208241fb806f0256111c0f287b11f6e3e7c3e8843507a220044254091800237ac1de8117195e37bc0f2841701e5007e0258007003a024403b801e812300041a48c2d16b2024466c842d07021fdc25e878102390246000806d1bcd012e003804b001e000400e8165001e024400780470002024c0378095817a32b2049c0011ba603fc657409180d601dc0368cde80d70004199404b800e012a017c001005e025a02dc3c31c1d012e00f804780ee0132017c0771d35007e0008df48037000470580771d2d001e00e801b00d6006c0178b5d003e007400380970096067c04d8b5d001601b405b8cea800f006c0178b5d003e0a140ba8007013600a43db80e0800f05d40178b5d000d00be00f801b003a00bc02d8091013600a4023810701c20f440494091961a08e404d8b410a563e743d98fb7101e1f44086407d99e601b46ff405b9bf6012e005806d19dd00be2bc801f161a006c00e802f00961144295844714de14f428f404ba0e2012c1e3402f803605d400f800b003a001c21291f50096358467789cf082e3edc3e8909d048a41d403883df0246145c017820d084a47d4142826b00c200b40e3815f00b5018621291f5050a09ac8b381a70a1a0d8c2309018805f0f7c3a9802f01aa066c0cc818d054206ac286843f00c1012e21291f5050a09ac0254007850a001a00fc01b003a007c035c06b13b60f7c1ed8a05049e01f42f080c480fb084c142826b001605b409b80db014e0aa41518341106a040c09e80ab035e044a035c9350189007e00d801f00d6002c03e8b5d07ee3b0c29580b516ba3b0c1bf821f0f9a27ec6db80910a4a3b3a035c01f16ba002c142801d19fe01b4003401f80360074035801f0113002c03ec0ef1be9007e142826b003e10948fa804b029e3574295807d0ca21f3c3f2811113f636da03ec00b082e33a200fc00b078e41c4295801f076e02e200fc07d08a20f1c2bc83f7086a1f347c28d5d0892291c522801f0a7a1b8c526808909c60c9a044c7451e15007e5238a450a7a1b8c8078a4d149606f400f407d8822105c67d406b803a3b1a025c0d7025a459c093401b8132007461e804b00d6014c6218f8d033a1b8c48f801a80d701ac025842b187a0074206828504d63e342f78269033a04e449186e3123e01f410f8fa5015202543a582a70b264174281850706d2005c0e8407d877a0f1c410857914bd01ae0258175050a3e34003404b987a007402580fd00d6310a025cc3d00960394035c00b058a04ca025c175050a0394003401d803a01ac2048130803b01f407c806b003a012c0078089004701dc01140899be601b40f3404b9c2601dc74f401d811202fc00784090952161c7d9804b047202ec212810b211e08b400e843f173e0eb42ce8f6105b2057205dc09700ee01b466d8cc30176124a05fc13b1bce01bc05f8cb2827701dc03680bf19b101ae03e80f90276003c035413b980a008403b814c82030efc03685371776154403840fd92da027e41a81db013d03e603e9169013103be0368ce88133002c4d6407d8002026421291f500fa) (ReplayFast.packedGroup 6 0x37bc012905101b100960068001195e2c84001802d1ba603a40068001195e00640018d2f02ce0092016c00d000200641f98caf0006253c7db87d1230600960588dec802f105400680030016094c0128017005a2ee40bb8cb6805b000c129800b077a1054017821304a243dc408802d082a00340bb8152805f000c129800d001610540178033801a00e2017c17719dd00b60068bb7178e410c0034017877a005c001800d0016094c5dc83f3005632e48c187cf2026052c2ab8c388057000c0f68096802f039401590f70006101c10d80d7024204bc2fc8017048e02ca015c00d0016326c0018407019e049450740278006094c006800b177d0096005801f801a33a200dc003001200046f9401580120052009c0031f7a2e1c1de8251042612e440890f70322222408787cf0fa2404c3e48f7d17ce2fb40658834801b003402880031f7a061c00688350006094410980eb055100360368069008a004c00d800d00a20082009c01b001a000c1298c0507e62ffc6068097082e14841de80710f9e404c4a78b5d181d0036009801f00060004129802f001a0f143e2845111120ef4524400d882e000c0008253002600bc0a1800d077a10d43e79013004e091c012402780520102012c0030002094c009800d005e0ef420b8143086a1f3c80980c10fca0df401d8c1f09d2111c192838d0d82155c3074013803e000c0008253080e00941e287c5002600bc09280e6804b000c00082530012009462d8c27190a322c1f9802900ce324c001800104a60dbc29f880502ce2f6a012c0030002094c0178407024a00940138013077a0fcc0828c8c804f0ef41f98c81190e0e544a740258006101c000812504a600bc1de83f3184230a48c1852102ce1f345eb87c701ae18043a9812117dd007e001800104a6105c004801f004a009c62d402580060004129801f001a00940168143043e105c01983bd005210d43e79013071e43dc444402580060004129801f001a00240128c5b184e31f46428c8b01861544115402580060004129801f001a012c5a58049004a3194630894f204a038a012c02906fa000c0008253001a105c01d802b1fda320463c80250a36127411580070f9e1f345f390131f0a1f1c1c7839d0886186c26684fb02922fe2024c00d082e394c60d8c1f00923082025c00d082e313c6298c5518ae012628d8134806700ec6278c53015e315200fc001000600240288431003e004c001840704a617d424a8081024a2bba016cc1b03e6308200fc01f07e6000c0008253001200b464281f318cd00b600f802d078e000c203800104a60494838802907e6039c0eb806703e63192016c01f000600041298b4b07e6101c20b80091ca6306c6108c271d5604d43df85270e8205e4614401f8006002402884310002094c2fa849515a6313c62a808100060004129800918b6101c62b81d91d561efc3de87410ec604540bc84af18ba2fd429386008037105c00d802d0066007c0218047807a011682880028087000c8288c04806710941e283a90b2a47d400185f5092a000410f81eb06c60994153402d8036105c0288003005a007c019803d04a6010c0378092808701bc6f5403d97fe046c6054033803600b40288032803f007c00d403380063014129803c805b105c001800104a6007c01783bd001a10948fa85f5092a00cc014802d01ae43dc8b3808320320d8c0d38517086a1f3c8098041929e0e3c2238c78805b00a4001800104a6003420b845111120e3c7db87d1086a145c0c8836f149200b41238810805b00b407a80608067000c00082530266307a017c0030002094c61e401f83da000a00dc097003e006a013c003001205f4613401f8002087c87b80010006091c0008003043e094c004881100ad00760018001043e17d424a91c68037000c004800104a6006c1f9841700a2007409981a918f1007608f8003080e00041298009024a015a00dc0030002094c0a3800918b62b4c6278c571d561efc3dd87410fa2065462981c3080e05e424f8040800f0fcc50540039356000c003801b00ca000c00384ed092d006e06e8000800f001c03a8002801f10a403c4007800601cc003800f0033379c0058cb2801f001c00f8000800f01a4001c00f000625b400c80268007001c00e8001001e00bc00d802700ee025c5d38cb3196e000c65c4027803a013200dc02f000e007400d800f004e01dc003800f003600740178027011e14a40198043008a13b405b875b03cd01160228cd88087006c00e84c9000e023c0ad800f07ee1774021837d09da158c40b880900fe1812021ccd9174e3ecc2c38e931a9e028c6d54033830213b4661402780020fdc04b8053174e32bc6598cad197232fc1be85dd1882202403f8026805f00cc00e800f008600bc029804700da00040248417007601bc1be800107ee374c6f58563099212740b1404780da003c0178053003a0004023804980de37ca023c01b003a00cc021841700760004023806f1ba5011e1be800107ee158c2648163094a009a021c06d00a2000401ec0d11bcd00ce003801d230900be0c9801d803600bc003800f003600741f88b5d003e00cc04b800b19d614a405b809a80673f14005800319dd007e0058ce8803b001c00d800f003a2d741f880a1031e000c7e28b5d1da900761f88b5d031e3b0a00dcc3d09da061c61e84ed177e)) (q (ReplayFast.packedGroup 4 0x2efa009c019002e1054006801300022ee400a802c8027006400b8415001a000c1298bb9178e004c01940198032015400140198006094c00c8007003a2d74056401d802e00340018253000e00d45dd8029003214dc1de840707e609dc05a4019802e003400e8001177200ac65c8167003100760018007001a094c55b801d1771001e0038025004e002c03980010006002403a8df2804f000c0068007001233da012c025000e009c017c07700160004001800920a2304a013c0250016001c001800901bd0096003800d000600245e782530002008c67340158006000400a40199f66325200bc0d1001a000c66c82531781001e00b8075002e01dc00c8017050a000420a800d0006025c1f38027005a009449e83bd02e6302c00380e917a900b60008046804f005c1428001012e009c016842902e2000a016c00d00063ef45dc40278032005c1428001004a0fcc00180b120a230341de8c0f020a2ffa012c017050a000400680451771006600b8075002e0a1403b80010085005e00b802500e60062012c0270059006601283f3002e006401b800d177a2b1c29b91dd0f9e404c4e78bd9000603a4016c017008a01cc01283f3003200dc00b8c3708be3052013cfbd0005009600c8017008a032200cc01700e6009a00bc00d0006005c00080370032) (q (ReplayFast.packedGroup 3 0x61c00385a501090016022801900ee004c0058001000e000c2fa8495001e005c009800b002a30cc2238005186a00042a18173185e03b405788d523562392002c019002a004c00b8077001630cc1de800b227a1fdc09f80048033005c00a80130016000420a800700062e1c01e40158006414400a80770026002c0008007000617d424a8019001f0f140074019802e004c0058019186a2b1c00080150a6e0fcc1be8415000e30bc076831f01e204245ec8bf1031212bc09486c902c205ec0bf4019802602c40014017808a0054009800b01990056009800b000200c40034013802a0114009817500410056006800304a6) (ReplayFast.packedGroup 2 0x22001c03a8007000a00bc00382850002001400180090045001e00780050016001c039801a800f001c2d28140801700140018009001a002c06f400d800a00340018009179e094c673400f800a00340018009009e341a002c00500ea021c002803f003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31425 : (runProg 6 (evenMask 217) (s31425,get4 s31425 0) p31425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3942 := (m.poolC true [42] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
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
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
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
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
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
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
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
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h30 h44 h56 h66 h67 h68 h85 h94 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s31425 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3786,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1012 u4 4),Z5472,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u37 Z1913 37),Z6934,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2775 u56 56),(R (R Z7441 u30 30) u94 94),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u1 Z424 1),Z4212,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1194,Z5821,Z1194,Z1194⟩,⟨(R u44 Z2234 44),Z7027,(R u44 Z2234 44),(R u44 Z2234 44)⟩,⟨Z2998,(R (R (R Z7633 u30 30) u94 94) u98 98),Z2998,Z2998⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4677 u56 56) u120 120),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1402 27),Z6136,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2418,(R Z7132 u98 98),Z2418,Z2418⟩,⟨Z3260,(R (R Z7733 u98 98) u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u8 Z788 8),Z5165,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6525 u30 30) u94 94),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2594,Z7280,Z2594,Z2594⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u68 Z1035 68),Z5574,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u37 Z1973 37),Z6954,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2829 u56 56),(R Z7465 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z485,Z4412,Z485,Z485⟩,⟨(R Z1248 u72 72),Z5856,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z2284 37),Z7047,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3101 u108 108),(R Z7652 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z698,Z4960,Z698,Z698⟩,⟨(R u85 Z1487 85),Z6304,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u44 Z2440 44),Z7162,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3293,(R Z7765 u98 98),Z3293,Z3293⟩⟩,⟨⟨(R Z824 u72 72),Z5190,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1796,(R Z6616 u104 104),Z1796,Z1796⟩,⟨Z2645,(R (R Z7309 u30 30) u94 94),Z2645,Z2645⟩,Z3614⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3879,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1114,(R (R Z5748 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2112,(R (R (R Z6984 u30 30) u94 94) u104 104),Z2112,Z2112⟩,⟨(R u121 Z2934 121),Z7506,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4528,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1347,Z6046,Z1347,Z1347⟩,⟨Z2341,Z7081,Z2341,Z2341⟩,⟨Z3158,Z7685,Z3158,Z3158⟩⟩,⟨⟨Z726,Z5064,Z726,Z726⟩,⟨(R u91 Z1584 91),Z6354,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7204 u30 30) u94 94),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3326,(R Z7811 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z898,(R (R Z5307 u56 56) u120 120),Z898,Z898⟩,⟨(R u44 Z1832 44),(R Z6891 u98 98),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2675,(R (R Z7350 u30 30) u94 94),Z2675,Z2675⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z4116,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R Z1170 u21 21),(R (R Z5779 u56 56) u120 120),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2214,Z7003,Z2214,Z2214⟩,⟨(R u57 Z2950 57),(R Z7531 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z618,Z4616,Z618,Z618⟩,⟨(R u91 Z1384 91),Z6084,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2377,Z7113,Z2377,Z2377⟩,⟨(R Z3207 u94 94),(R (R (R Z7707 u30 30) u94 94) u104 104),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z761,Z5105,Z761,Z761⟩,⟨(R Z1632 u30 30),(R Z6464 u104 104),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2557,(R (R Z7242 u30 30) u94 94),Z2557,Z2557⟩,Z3437⟩,⟨⟨(R Z934 u66 66),Z5405,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u101 Z1892 101),(R Z6909 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2708 37),Z7408,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3810,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1016,Z5494,Z1016,Z1016⟩,⟨(R u101 Z1940 101),(R Z6938 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2779 u56 56),(R (R Z7445 u98 98) u104 104),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4239 u56 56) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u8 Z1204 8),(R (R Z5839 u56 56) u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u44 Z2239 44),Z7031,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7638 u30 30) u94 94),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z672,Z4688,Z672,Z672⟩,⟨(R u91 Z1422 91),Z6158,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2427,(R Z7136 u98 98),Z2427,Z2427⟩,⟨Z3265,(R Z7739 u98 98),Z3265,Z3265⟩⟩,⟨⟨(R u8 Z795 8),(R (R Z5174 u56 56) u120 120),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6536 u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2616,Z7287,Z2616,Z2616⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1072 85),(R (R Z5639 u56 56) u120 120),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1997 101),Z6958,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2853 u120 120),Z7476,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z497,(R (R Z4456 u56 56) u120 120),Z497,Z497⟩,⟨(R (R Z1253 u72 72) u120 120),Z5861,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u101 Z2304 101),Z7056,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3106 57),Z7658,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z704,Z5018,Z704,Z704⟩,⟨Z1553,(R Z6312 u98 98),Z1553,Z1553⟩,⟨Z2444,(R (R Z7177 u30 30) u94 94),Z2444,Z2444⟩,⟨Z3300,(R Z7772 u104 104),Z3300,Z3300⟩⟩,⟨⟨(R Z829 u72 72),Z5205,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1814 u67 67),Z6656,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2650,(R (R Z7332 u30 30) u94 94),Z2650,Z2650⟩,Z3620⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3883,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u85 Z1127 85),(R (R Z5757 u56 56) u120 120),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u44 Z2130 44),(R (R Z6989 u30 30) u94 94),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u121 Z2938 121),Z7510,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z560 u67 67),Z4552,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R Z1356 u94 94),(R (R Z6057 u30 30) u94 94),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2350,Z7086,Z2350,Z2350⟩,⟨Z3175,(R (R (R Z7692 u30 30) u94 94) u98 98),Z3175,Z3175⟩⟩,⟨⟨Z739,(R (R Z5069 u56 56) u120 120),Z739,Z739⟩,⟨(R u91 Z1591 91),Z6368,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2490 57),Z7210,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3372,Z7834,Z3372,Z3372⟩⟩,⟨⟨Z909,Z5354,Z909,Z909⟩,⟨(R u37 Z1873 37),Z6896,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2682,(R Z7356 u98 98),Z2682,Z2682⟩,Z3668⟩⟩,⟨⟨⟨(R u8 Z357 8),Z4152,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u85 Z1178 85),Z5789,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2221 u108 108),Z7008,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2955 57),(R Z7541 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z640,(R (R Z4633 u56 56) u120 120),Z640,Z640⟩,⟨(R u91 Z1389 91),Z6092,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2381,(R (R (R Z7118 u30 30) u94 94) u98 98),Z2381,Z2381⟩,⟨Z3211,(R (R (R Z7711 u30 30) u94 94) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z768,(R (R Z5134 u56 56) u120 120),Z768,Z768⟩,⟨Z1649,Z6482,Z1649,Z1649⟩,⟨Z2567,(R (R Z7247 u30 30) u94 94),Z2567,Z2567⟩,Z3446⟩,⟨⟨(R u27 Z945 27),Z5409,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1898 101),Z6914,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7426 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3817,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1026,Z5500,Z1026,Z1026⟩,⟨(R u37 Z1959 37),Z6943,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2802 u120 120),(R Z7450 u98 98),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z462,Z4264,Z462,Z462⟩,⟨(R u8 Z1213 8),(R (R Z5847 u56 56) u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u44 Z2243 44),Z7035,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7642 u30 30) u94 94),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z678,(R (R Z4716 u56 56) u120 120),Z678,Z678⟩,⟨(R u91 Z1426 91),(R Z6196 u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2432,Z7143,Z2432,Z2432⟩,⟨Z3271,(R (R Z7744 u98 98) u104 104),Z3271,Z3271⟩⟩,⟨⟨Z807,(R (R Z5179 u56 56) u120 120),Z807,Z807⟩,⟨Z1735,(R Z6554 u98 98),Z1735,Z1735⟩,⟨Z2626,Z7295,Z2626,Z2626⟩,Z3574⟩⟩,⟨⟨⟨(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),Z3862,(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z5689 u56 56) u120 120),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z2009 u104 104),(R Z6974 u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R Z2857 u120 120),Z7481,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z507 u66 66),Z4472,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5871 u56 56) u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2313 101),(R (R Z7071 u30 30) u94 94),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3132 121),(R Z7665 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z712,Z5029,Z712,Z712⟩,⟨(R u27 Z1560 27),(R Z6320 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2449,(R (R Z7191 u30 30) u94 94),Z2449,Z2449⟩,⟨Z3309,Z7791,Z3309,Z3309⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5278,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1819,Z6696,Z1819,Z1819⟩,⟨Z2661,Z7337,Z2661,Z2661⟩,Z3637⟩⟩,⟨⟨⟨Z300,Z4052,Z300,Z300⟩,⟨Z1134,Z5762,Z1134,Z1134⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6993 u98 98) u104 104),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2942 121),(R (R Z7517 u30 30) u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z592,Z4584,Z592,Z592⟩,⟨(R u27 Z1371 27),(R Z6062 u98 98),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2355,Z7091,Z2355,Z2355⟩,⟨Z3187,(R (R (R Z7696 u30 30) u94 94) u98 98),Z3187,Z3187⟩⟩,⟨⟨Z752,Z5081,Z752,Z752⟩,⟨(R u91 Z1598 91),Z6400,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2523 121),Z7229,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3378,Z7840,Z3378,Z3378⟩⟩,⟨⟨Z918,Z5382,Z918,Z918⟩,⟨(R u37 Z1879 37),Z6900,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2689,Z7397,Z2689,Z2689⟩,Z3691⟩⟩,⟨⟨⟨(R u8 Z367 8),Z4168,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1183,(R (R Z5798 u56 56) u120 120),Z1183,Z1183⟩,⟨(R u44 Z2226 44),(R Z7013 u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2975 121),Z7552,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z645,Z4648,Z645,Z645⟩,⟨Z1394,Z6110,Z1394,Z1394⟩,⟨Z2389,(R (R Z7123 u30 30) u94 94),Z2389,Z2389⟩,⟨Z3239,(R (R Z7721 u30 30) u94 94),Z3239,Z3239⟩⟩,⟨⟨Z775,Z5151,Z775,Z775⟩,⟨(R Z1653 u94 94),(R (R (R Z6494 u30 30) u94 94) u98 98),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2578,(R Z7255 u98 98),Z2578,Z2578⟩,Z3465⟩,⟨⟨(R u91 Z971 91),(R (R Z5413 u56 56) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1905,Z6920,Z1905,Z1905⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7431,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1031 68),(R (R Z5555 u56 56) u120 120),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u37 Z1969 37),(R Z6949 u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2806,Z7459,Z2806,Z2806⟩⟩,⟨⟨Z478,Z4344,Z478,Z478⟩,⟨Z1228,Z5852,Z1228,Z1228⟩,⟨(R u44 Z2249 44),Z7041,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3089,(R Z7647 u98 98),Z3089,Z3089⟩⟩,⟨⟨Z686,Z4732,Z686,Z686⟩,⟨(R u91 Z1430 91),(R Z6256 u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2436 44),(R Z7150 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3280,(R Z7756 u98 98),Z3280,Z3280⟩⟩,⟨⟨Z815,Z5184,Z815,Z815⟩,⟨Z1786,(R Z6564 u98 98),Z1786,Z1786⟩,⟨Z2639,Z7303,Z2639,Z2639⟩,Z3593⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3873,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1095,(R (R Z5734 u56 56) u120 120),Z1095,Z1095⟩,⟨Z2086,Z6979,Z2086,Z2086⟩,⟨(R u121 Z2930 121),Z7488,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4504,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1327,Z6034,Z1327,Z1327⟩,⟨Z2329,Z7077,Z2329,Z2329⟩,⟨(R u121 Z3143 121),Z7679,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z721 u94 94),Z5039,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u27 Z1570 27),Z6338,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2464,Z7198,Z2464,Z2464⟩,⟨(R Z3314 u120 120),(R Z7806 u104 104),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z883,(R (R Z5294 u56 56) u120 120),Z883,Z883⟩,⟨Z1824,Z6886,Z1824,Z1824⟩,⟨(R Z2668 u56 56),(R (R (R Z7345 u30 30) u94 94) u104 104),(R Z2668 u56 56),(R Z2668 u56 56)⟩,Z3644⟩⟩,⟨⟨⟨Z346,Z4092,Z346,Z346⟩,⟨Z1148,Z5771,Z1148,Z1148⟩,⟨Z2170,(R Z6998 u98 98),Z2170,Z2170⟩,⟨Z2946,(R (R Z7521 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z603,Z4600,Z603,Z603⟩,⟨(R u91 Z1380 91),(R Z6070 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2368,(R Z7108 u98 98),Z2368,Z2368⟩,⟨Z3198,(R (R Z7701 u30 30) u94 94),Z3198,Z3198⟩⟩,⟨⟨Z757,Z5094,Z757,Z757⟩,⟨(R Z1628 u30 30),(R Z6456 u98 98),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2544,Z7235,Z2544,Z2544⟩,Z3412⟩,⟨⟨Z927,Z5394,Z927,Z927⟩,⟨(R u37 Z1888 37),Z6905,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R Z2699 u120 120),Z7402,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3718⟩⟩,⟨⟨⟨Z406,Z4188,Z406,Z406⟩,⟨(R u85 Z1188 85),Z5805,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2230 44),Z7023,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2979 121),Z7559,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z656,(R (R Z4660 u56 56) u120 120),Z656,Z656⟩,⟨(R u27 Z1398 27),(R (R Z6126 u30 30) u94 94),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2404,(R (R Z7127 u30 30) u94 94),Z2404,Z2404⟩,⟨Z3247,(R (R Z7726 u30 30) u94 94),Z3247,Z3247⟩⟩,⟨⟨(R u8 Z782 8),(R (R Z5161 u56 56) u120 120),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1657,(R (R (R Z6503 u30 30) u94 94) u104 104),Z1657,Z1657⟩,⟨(R Z2590 u98 98),(R Z7269 u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3512⟩,⟨⟨(R Z985 u67 67),Z5467,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R u37 Z1909 37),Z6928,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2760,(R (R (R Z7436 u30 30) u94 94) u104 104),Z2760,Z2760⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3787,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1013 u4 4),Z5474,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u37 Z1914 37),(R (R Z6935 u30 30) u94 94),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R Z2776 u56 56),(R (R Z7442 u30 30) u94 94),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4220,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1199,(R (R Z5824 u56 56) u120 120),Z1199,Z1199⟩,⟨(R u44 Z2235 44),Z7028,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7634 u30 30) u94 94),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4679 u56 56) u120 120),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1403 27),(R Z6138 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2420,(R Z7133 u98 98),Z2420,Z2420⟩,⟨Z3262,(R Z7735 u98 98),Z3262,Z3262⟩⟩,⟨⟨(R u8 Z791 8),(R (R Z5168 u56 56) u120 120),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6526 u30 30) u94 94),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2595,Z7281,Z2595,Z2595⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3837,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1037,(R (R Z5577 u56 56) u120 120),Z1037,Z1037⟩,⟨(R u37 Z1974 37),Z6955,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2830 u56 56),(R Z7466 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z486,Z4420,Z486,Z486⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z5857 u56 56) u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u37 Z2285 37),Z7049,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3102 u108 108),Z7655,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z699,(R (R Z4962 u56 56) u120 120),Z699,Z699⟩,⟨(R u85 Z1488 85),(R (R Z6306 u30 30) u94 94),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u44 Z2441 44),Z7163,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3294,(R Z7766 u98 98),Z3294,Z3294⟩⟩,⟨⟨(R Z825 u72 72),Z5191,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1797,(R Z6618 u104 104),Z1797,Z1797⟩,⟨Z2646,(R Z7312 u104 104),Z2646,Z2646⟩,Z3615⟩⟩,⟨⟨⟨Z272,Z3880,Z272,Z272⟩,⟨(R u85 Z1122 85),(R (R Z5749 u56 56) u120 120),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2117,(R (R Z6986 u30 30) u94 94),Z2117,Z2117⟩,⟨(R u121 Z2935 121),Z7507,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4539 u56 56) u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1353,Z6048,Z1353,Z1353⟩,⟨Z2342,Z7083,Z2342,Z2342⟩,⟨Z3160,(R (R (R Z7688 u30 30) u94 94) u98 98),Z3160,Z3160⟩⟩,⟨⟨Z728,Z5065,Z728,Z728⟩,⟨(R u91 Z1585 91),Z6356,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7205 u98 98),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3337,(R Z7812 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z901,(R (R Z5309 u56 56) u120 120),Z901,Z901⟩,⟨(R u44 Z1835 44),Z6892,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2676,(R (R Z7351 u30 30) u94 94),Z2676,Z2676⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4120,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u85 Z1175 85),(R (R Z5783 u56 56) u120 120),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2217 u108 108),Z7004,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2951 57),Z7533,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z621,Z4620,Z621,Z621⟩,⟨(R u91 Z1385 91),Z6086,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2378,Z7114,Z2378,Z2378⟩,⟨(R Z3208 u94 94),(R (R (R Z7708 u30 30) u94 94) u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z763,(R (R Z5111 u56 56) u120 120),Z763,Z763⟩,⟨Z1640,Z6476,Z1640,Z1640⟩,⟨Z2560,(R (R Z7243 u30 30) u94 94),Z2560,Z2560⟩,Z3441⟩,⟨⟨(R Z935 u66 66),Z5406,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u101 Z1894 101),Z6911,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2729 101),Z7409,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3811,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1018 68),(R (R Z5495 u56 56) u120 120),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1941 101),Z6940,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2797,(R Z7447 u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4240 u56 56) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1206,Z5841,Z1206,Z1206⟩,⟨(R u44 Z2240 44),Z7032,(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7639 u30 30) u94 94),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z673,Z4692,Z673,Z673⟩,⟨(R u91 Z1423 91),Z6162,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2429,(R Z7137 u104 104),Z2429,Z2429⟩,⟨Z3267,(R Z7740 u98 98),Z3267,Z3267⟩⟩,⟨⟨(R u8 Z797 8),Z5175,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1726,(R (R Z6538 u98 98) u104 104),Z1726,Z1726⟩,⟨Z2618,Z7290,Z2618,Z2618⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3859,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1073 85),Z5673,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1998 101),(R (R Z6971 u30 30) u94 94),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2854 u120 120),Z7477,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z498,Z4460,Z498,Z498⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5863 u56 56) u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2307 101),(R (R Z7057 u30 30) u94 94),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3111 57),(R Z7662 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z706,Z5021,Z706,Z706⟩,⟨(R u27 Z1554 27),Z6314,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u44 Z2446 44),(R Z7178 u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3302,(R Z7773 u104 104),Z3302,Z3302⟩⟩,⟨⟨Z830,(R (R Z5218 u56 56) u120 120),Z830,Z830⟩,⟨(R Z1815 u67 67),Z6662,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2651,(R Z7333 u98 98),Z2651,Z2651⟩,Z3632⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z3886,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u85 Z1128 85),Z5758,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u44 Z2132 44),(R (R Z6990 u30 30) u94 94),(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨(R u121 Z2939 121),(R (R (R Z7512 u30 30) u94 94) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z565,Z4565,Z565,Z565⟩,⟨Z1357,(R (R Z6058 u30 30) u94 94),Z1357,Z1357⟩,⟨Z2351,(R Z7087 u104 104),Z2351,Z2351⟩,⟨(R Z3180 u30 30),(R (R (R Z7693 u30 30) u94 94) u98 98),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z747,Z5070,Z747,Z747⟩,⟨(R u91 Z1592 91),(R Z6372 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2511,Z7213,Z2511,Z2511⟩,⟨Z3373,Z7835,Z3373,Z3373⟩⟩,⟨⟨Z910,Z5357,Z910,Z910⟩,⟨(R u37 Z1875 37),Z6897,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2683,(R Z7360 u98 98),Z2683,Z2683⟩,Z3670⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4156,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1180,(R (R Z5792 u56 56) u120 120),Z1180,Z1180⟩,⟨Z2222,(R Z7010 u104 104),Z2222,Z2222⟩,⟨(R u57 Z2956 57),(R Z7542 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z642,(R (R Z4636 u56 56) u120 120),Z642,Z642⟩,⟨(R u91 Z1390 91),Z6094,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2382,(R (R Z7119 u30 30) u94 94),Z2382,Z2382⟩,⟨Z3219,(R (R Z7718 u30 30) u94 94),Z3219,Z3219⟩⟩,⟨⟨Z770,(R (R Z5144 u56 56) u120 120),Z770,Z770⟩,⟨Z1650,Z6484,Z1650,Z1650⟩,⟨Z2568,(R (R Z7249 u98 98) u104 104),Z2568,Z2568⟩,Z3449⟩,⟨⟨(R u27 Z954 27),Z5410,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1899 101),Z6915,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2738 101),Z7428,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3818,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1027 68),(R (R Z5503 u56 56) u120 120),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 Z1960 37),Z6944,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2803 u120 120),(R Z7451 u98 98),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z471,Z4280,Z471,Z471⟩,⟨(R u8 Z1215 8),(R (R Z5848 u56 56) u120 120),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u44 Z2244 44),Z7036,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3052,(R Z7643 u98 98),Z3052,Z3052⟩⟩,⟨⟨Z680,(R (R Z4720 u56 56) u120 120),Z680,Z680⟩,⟨(R u91 Z1427 91),Z6210,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2433,(R Z7146 u104 104),Z2433,Z2433⟩,⟨Z3274,(R (R Z7745 u98 98) u104 104),Z3274,Z3274⟩⟩,⟨⟨Z809,Z5180,Z809,Z809⟩,⟨Z1736,(R Z6556 u98 98),Z1736,Z1736⟩,⟨Z2627,(R (R Z7296 u30 30) u94 94),Z2627,Z2627⟩,Z3575⟩⟩,⟨⟨⟨(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),Z3864,(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5695,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u8 Z2029 8),Z6976,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2858,Z7483,Z2858,Z2858⟩⟩,⟨⟨(R Z509 u66 66),Z4480,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6029,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2317 101),(R Z7072 u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3136 121),Z7673,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z715,(R (R Z5032 u56 56) u120 120),Z715,Z715⟩,⟨(R u27 Z1564 27),Z6330,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2450,(R Z7192 u98 98),Z2450,Z2450⟩,⟨(R Z3311 u120 120),Z7792,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z5281 u56 56) u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u44 Z1820 44),Z6710,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2662,Z7338,Z2662,Z2662⟩,Z3639⟩⟩,⟨⟨⟨(R u8 Z306 8),Z4060,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1137,(R (R Z5764 u56 56) u120 120),Z1137,Z1137⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6995 u98 98),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2943 121),(R (R Z7518 u30 30) u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z593 68),Z4592,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u27 Z1377 27),(R Z6064 u98 98),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2362,Z7092,Z2362,Z2362⟩,⟨Z3192,(R (R (R Z7697 u30 30) u94 94) u104 104),Z3192,Z3192⟩⟩,⟨⟨Z753,Z5082,Z753,Z753⟩,⟨Z1606,(R (R Z6450 u30 30) u94 94),Z1606,Z1606⟩,⟨(R u121 Z2529 121),(R Z7230 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3380,Z7846,Z3380,Z3380⟩⟩,⟨⟨Z920,Z5383,Z920,Z920⟩,⟨(R u37 Z1880 37),Z6901,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2693,Z7399,Z2693,Z2693⟩,Z3692⟩⟩,⟨⟨⟨(R u8 Z368 8),(R (R Z4176 u56 56) u120 120),(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1184,Z5799,Z1184,Z1184⟩,⟨(R u44 Z2227 44),(R Z7014 u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2976 121),Z7554,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z647,Z4652,Z647,Z647⟩,⟨(R u27 Z1395 27),Z6112,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2392,(R (R Z7124 u30 30) u94 94),Z2392,Z2392⟩,⟨Z3240,(R (R Z7722 u30 30) u94 94),Z3240,Z3240⟩⟩,⟨⟨Z776,(R (R Z5153 u56 56) u120 120),Z776,Z776⟩,⟨(R Z1654 u94 94),(R (R (R Z6496 u30 30) u94 94) u98 98),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2580,Z7259,Z2580,Z2580⟩,Z3495⟩,⟨⟨(R u91 Z973 91),Z5421,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1906 37),(R (R Z6921 u30 30) u94 94),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7432,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1032 68),Z5558,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u37 Z1970 37),Z6950,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2817,(R Z7462 u104 104),Z2817,Z2817⟩⟩,⟨⟨Z481,(R (R Z4356 u56 56) u120 120),Z481,Z481⟩,⟨Z1229,(R (R Z5853 u56 56) u120 120),Z1229,Z1229⟩,⟨Z2276,(R (R Z7042 u30 30) u94 94),Z2276,Z2276⟩,⟨Z3096,(R Z7648 u98 98),Z3096,Z3096⟩⟩,⟨⟨Z689,Z4912,Z689,Z689⟩,⟨Z1447,Z6284,Z1447,Z1447⟩,⟨Z2437,(R Z7151 u104 104),Z2437,Z2437⟩,⟨Z3283,(R Z7761 u98 98),Z3283,Z3283⟩⟩,⟨⟨Z816,(R (R Z5187 u56 56) u120 120),Z816,Z816⟩,⟨Z1787,(R Z6570 u104 104),Z1787,Z1787⟩,⟨Z2641,Z7304,Z2641,Z2641⟩,Z3595⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3874,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1107,(R (R Z5739 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u121 Z2093 121),Z6980,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2931 121),(R (R Z7501 u30 30) u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4512,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1329 u30 30),Z6036,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2332,Z7078,Z2332,Z2332⟩,⟨(R u121 Z3144 121),Z7680,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5043 u56 56) u120 120),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u27 Z1571 27),Z6340,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2465,Z7199,Z2465,Z2465⟩,⟨(R Z3315 u120 120),(R Z7807 u104 104),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z888,Z5296,Z888,Z888⟩,⟨(R u44 Z1826 44),Z6887,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2670 u56 56),(R (R Z7347 u30 30) u94 94),(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3645⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),Z4096,(R (R (R Z347 u67 67) u69 69) u72 72),(R (R (R Z347 u67 67) u69 69) u72 72)⟩,⟨Z1157,Z5774,Z1157,Z1157⟩,⟨(R u44 Z2175 44),(R Z6999 u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2947 57),(R (R Z7523 u98 98) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z605 68),(R (R Z4605 u56 56) u120 120),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1381 91),(R Z6072 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2371,Z7109,Z2371,Z2371⟩,⟨Z3201,(R (R Z7703 u30 30) u94 94),Z3201,Z3201⟩⟩,⟨⟨Z758,Z5095,Z758,Z758⟩,⟨(R Z1629 u30 30),Z6458,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2552,Z7236,Z2552,Z2552⟩,Z3415⟩,⟨⟨(R Z930 u66 66),Z5400,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u101 Z1889 101),(R (R Z6906 u30 30) u94 94),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2700,Z7405,Z2700,Z2700⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4192,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u85 Z1189 85),(R (R Z5812 u56 56) u120 120),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 Z2231 44),Z7024,(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨(R u121 Z2980 121),Z7562,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z660,Z4664,Z660,Z660⟩,⟨(R u27 Z1399 27),(R (R Z6128 u30 30) u94 94),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2406,(R Z7128 u98 98),Z2406,Z2406⟩,⟨Z3257,(R (R Z7729 u30 30) u94 94),Z3257,Z3257⟩⟩,⟨⟨Z783,Z5162,Z783,Z783⟩,⟨(R Z1658 u94 94),(R (R (R Z6504 u30 30) u94 94) u104 104),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2591 u98 98),(R Z7270 u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3538⟩,⟨⟨Z989,Z5468,Z989,Z989⟩,⟨(R u37 Z1910 37),Z6930,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2762,(R (R Z7438 u30 30) u94 94),Z2762,Z2762⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3795,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1014 u4 4),Z5479,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1915 37),(R Z6936 u98 98),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2777 u56 56),(R (R Z7443 u30 30) u94 94),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4228,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1201,(R (R Z5832 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u44 Z2236 44),Z7029,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7635 u30 30) u94 94) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4680 u56 56) u120 120),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1404 27),Z6146,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2421,(R Z7134 u98 98),Z2421,Z2421⟩,⟨Z3263,(R Z7737 u98 98),Z3263,Z3263⟩⟩,⟨⟨(R u8 Z792 8),Z5171,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6530 u30 30) u94 94),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2600,Z7282,Z2600,Z2600⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3841,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1069 85),(R (R Z5581 u56 56) u120 120),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1995 101),Z6956,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2831 u56 56),Z7474,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z488,Z4424,Z488,Z488⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5858 u56 56) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u37 Z2291 37),Z7050,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3103 u108 108),Z7656,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z701,Z5013,Z701,Z701⟩,⟨(R u85 Z1493 85),(R (R Z6308 u30 30) u94 94),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u44 Z2442 44),Z7165,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3296,(R Z7770 u104 104),Z3296,Z3296⟩⟩,⟨⟨(R Z827 u72 72),Z5199,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1799,(R Z6620 u104 104),Z1799,Z1799⟩,⟨Z2647,Z7314,Z2647,Z2647⟩,Z3616⟩⟩,⟨⟨⟨Z293,Z3881,Z293,Z293⟩,⟨(R u85 Z1124 85),Z5754,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u44 Z2118 44),(R (R Z6987 u30 30) u94 94),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2936 121),Z7508,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4540 u56 56) u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1354 u94 94),Z6054,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2345,(R (R Z7084 u30 30) u94 94),Z2345,Z2345⟩,⟨Z3166,(R (R (R (R Z7689 u30 30) u94 94) u98 98) u104 104),Z3166,Z3166⟩⟩,⟨⟨Z733,Z5066,Z733,Z733⟩,⟨(R u91 Z1586 91),(R (R Z6358 u30 30) u94 94),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7207 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3339,(R Z7813 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z906,Z5310,Z906,Z906⟩,⟨(R u68 Z1854 68),(R Z6893 u104 104),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2677,(R (R Z7352 u30 30) u94 94),Z2677,Z2677⟩,Z3665⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4124,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u85 Z1176 85),(R (R Z5784 u56 56) u120 120),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2219 u108 108),Z7005,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2952 57),Z7535,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z622,Z4621,Z622,Z622⟩,⟨(R u91 Z1387 91),Z6088,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2379,Z7115,Z2379,Z2379⟩,⟨(R Z3209 u94 94),(R (R (R Z7709 u30 30) u94 94) u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z764,Z5112,Z764,Z764⟩,⟨Z1641,Z6478,Z1641,Z1641⟩,⟨Z2563,(R (R Z7244 u30 30) u94 94),Z2563,Z2563⟩,Z3443⟩,⟨⟨Z936,Z5407,Z936,Z936⟩,⟨(R u101 Z1895 101),Z6912,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2732 101),(R (R Z7423 u30 30) u94 94),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3813,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1021 68),Z5496,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R (R Z1957 u98 98) u104 104),Z6941,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R Z2800 u120 120),(R Z7448 u98 98),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z455,Z4244,Z455,Z455⟩,⟨(R u8 Z1207 8),(R (R Z5843 u56 56) u120 120),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u44 Z2241 44),Z7033,(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7640 u30 30) u94 94),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z675,(R (R Z4696 u56 56) u120 120),Z675,Z675⟩,⟨(R u91 Z1424 91),Z6186,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2430,Z7139,Z2430,Z2430⟩,⟨Z3268,(R (R Z7742 u98 98) u104 104),Z3268,Z3268⟩⟩,⟨⟨Z804,Z5176,Z804,Z804⟩,⟨Z1733,(R (R Z6540 u98 98) u104 104),Z1733,Z1733⟩,⟨Z2620,Z7292,Z2620,Z2620⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3860,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u85 Z1075 85),(R (R Z5676 u56 56) u120 120),(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u101 Z1999 101),(R Z6972 u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2855 u120 120),Z7479,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z501,Z4464,Z501,Z501⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5869 u56 56) u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2310 101),Z7068,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3112 57),(R Z7663 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z708,Z5022,Z708,Z708⟩,⟨(R u27 Z1558 27),Z6316,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u44 Z2447 44),Z7188,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3303,(R Z7774 u104 104),Z3303,Z3303⟩⟩,⟨⟨(R u1 Z833 1),Z5272,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R Z1817 u67 67),Z6664,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2655,Z7334,Z2655,Z2655⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3891,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u85 Z1131 85),Z5759,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2135,(R (R Z6991 u30 30) u94 94),Z2135,Z2135⟩,⟨(R u121 Z2940 121),(R (R (R Z7514 u30 30) u94 94) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z4576 u56 56) u120 120),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u27 Z1363 27),(R (R Z6059 u30 30) u94 94),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2353,Z7089,Z2353,Z2353⟩,⟨(R Z3181 u30 30),(R (R (R Z7694 u30 30) u94 94) u98 98),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z748,Z5072,Z748,Z748⟩,⟨(R u91 Z1596 91),Z6388,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2516 121),(R (R Z7227 u30 30) u94 94),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3375,Z7836,Z3375,Z3375⟩⟩,⟨⟨Z911,Z5360,Z911,Z911⟩,⟨(R u37 Z1876 37),Z6898,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2687,(R Z7362 u104 104),Z2687,Z2687⟩,Z3689⟩⟩,⟨⟨⟨(R u8 Z362 8),Z4160,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1181,Z5793,Z1181,Z1181⟩,⟨(R u44 Z2224 44),(R Z7011 u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2973 121),(R Z7543 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z643,Z4640,Z643,Z643⟩,⟨(R u91 Z1392 91),Z6096,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2383,(R (R (R Z7120 u30 30) u94 94) u104 104),Z2383,Z2383⟩,⟨Z3233,(R (R Z7719 u30 30) u94 94),Z3233,Z3233⟩⟩,⟨⟨Z771,Z5148,Z771,Z771⟩,⟨Z1651,Z6486,Z1651,Z1651⟩,⟨Z2571,(R Z7251 u98 98),Z2571,Z2571⟩,Z3456⟩,⟨⟨(R u91 Z964 91),Z5411,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1901 101),Z6916,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2740 101),Z7429,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3820,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1028,(R (R Z5504 u56 56) u120 120),Z1028,Z1028⟩,⟨(R u37 Z1961 37),Z6947,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2804,Z7457,Z2804,Z2804⟩⟩,⟨⟨Z472,(R (R Z4300 u56 56) u120 120),Z472,Z472⟩,⟨(R u8 Z1218 8),(R (R Z5849 u56 56) u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u44 Z2245 44),Z7038,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u44 Z3069 44),(R (R Z7644 u98 98) u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z682,Z4724,Z682,Z682⟩,⟨(R u91 Z1428 91),Z6212,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2434,(R Z7148 u104 104),Z2434,Z2434⟩,⟨Z3276,(R (R Z7746 u98 98) u104 104),Z3276,Z3276⟩⟩,⟨⟨Z810,Z5182,Z810,Z810⟩,⟨Z1737,(R Z6560 u98 98),Z1737,Z1737⟩,⟨Z2630,(R Z7297 u98 98),Z2630,Z2630⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z3866,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z5702 u56 56) u120 120),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R Z2032 u56 56),Z6977,(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R u57 Z2916 57),Z7484,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z510 u66 66),Z4484,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6030,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2320 101),(R Z7074 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3137 121),Z7675,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z718 u94 94),Z5033,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u27 Z1565 27),Z6334,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u44 Z2452 44),Z7193,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R Z3312 u120 120),(R Z7803 u104 104),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5282,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1821,Z6712,Z1821,Z1821⟩,⟨Z2663,Z7340,Z2663,Z2663⟩,Z3641⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4080,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1140,Z5765,Z1140,Z1140⟩,⟨(R Z2168 u98 98),(R Z6996 u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2944 121),(R (R Z7519 u30 30) u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z596 68),Z4593,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1378 91),Z6066,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2365,Z7093,Z2365,Z2365⟩,⟨Z3195,(R (R Z7699 u30 30) u94 94),Z3195,Z3195⟩⟩,⟨⟨Z754,(R (R Z5084 u56 56) u120 120),Z754,Z754⟩,⟨Z1626,(R (R Z6452 u30 30) u94 94),Z1626,Z1626⟩,⟨Z2537,Z7232,Z2537,Z2537⟩,⟨Z3382,Z7848,Z3382,Z3382⟩⟩,⟨⟨Z922,Z5387,Z922,Z922⟩,⟨(R u37 Z1881 37),Z6902,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2695 u120 120),(R (R Z7400 u30 30) u94 94),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3694⟩⟩,⟨⟨⟨(R u8 Z369 8),Z4180,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u85 Z1186 85),Z5801,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 Z2228 44),(R Z7015 u104 104),(R u44 Z2228 44),(R u44 Z2228 44)⟩,⟨(R u121 Z2977 121),Z7555,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z648,(R (R Z4657 u56 56) u120 120),Z648,Z648⟩,⟨(R u27 Z1396 27),Z6114,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2401,(R (R Z7125 u30 30) u94 94),Z2401,Z2401⟩,⟨Z3245,(R (R Z7724 u30 30) u94 94),Z3245,Z3245⟩⟩,⟨⟨Z777,Z5158,Z777,Z777⟩,⟨(R Z1655 u94 94),(R (R (R Z6501 u30 30) u94 94) u104 104),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2585,(R Z7266 u104 104),Z2585,Z2585⟩,Z3496⟩,⟨⟨(R u91 Z977 91),(R (R Z5439 u56 56) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1907 37),(R Z6922 u98 98),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2753,(R (R (R Z7434 u30 30) u94 94) u98 98),Z2753,Z2753⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3830,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1033,(R (R Z5568 u56 56) u120 120),Z1033,Z1033⟩,⟨(R u37 Z1971 37),(R Z6951 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2824,(R Z7463 u104 104),Z2824,Z2824⟩⟩,⟨⟨Z483,Z4392,Z483,Z483⟩,⟨Z1232,Z5854,Z1232,Z1232⟩,⟨(R u37 Z2278 37),(R Z7043 u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3099 u108 108),(R Z7649 u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z694 u30 30),Z4914,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1469 u21 21) u30 30),Z6296,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2438,Z7158,Z2438,Z2438⟩,⟨(R Z3285 u56 56),(R Z7762 u98 98),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z819,(R (R Z5188 u56 56) u120 120),Z819,Z819⟩,⟨Z1788,(R Z6572 u104 104),Z1788,Z1788⟩,⟨Z2642,Z7305,Z2642,Z2642⟩,Z3596⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3875,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1108,(R (R Z5743 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u121 Z2102 121),(R (R (R Z6982 u30 30) u94 94) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2932 121),(R Z7502 u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4520,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1330 u30 30),Z6042,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2335,Z7079,Z2335,Z2335⟩,⟨(R u121 Z3150 121),Z7682,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5047 u56 56) u120 120),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u27 Z1572 27),Z6342,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2471,Z7200,Z2471,Z2471⟩,⟨(R Z3316 u120 120),(R Z7808 u104 104),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z894,(R (R Z5299 u56 56) u120 120),Z894,Z894⟩,⟨(R u44 Z1829 44),Z6889,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2672 u56 56),(R (R Z7348 u30 30) u94 94),(R Z2672 u56 56),(R Z2672 u56 56)⟩,Z3647⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),(R (R Z4108 u56 56) u120 120),(R (R (R Z348 u67 67) u69 69) u72 72),(R (R (R Z348 u67 67) u69 69) u72 72)⟩,⟨Z1158,(R (R Z5775 u56 56) u120 120),Z1158,Z1158⟩,⟨Z2196,(R Z7000 u98 98),Z2196,Z2196⟩,⟨(R u57 Z2948 57),(R Z7525 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z608 68),(R (R Z4608 u56 56) u120 120),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1382 91),Z6078,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2374,(R Z7110 u104 104),Z2374,Z2374⟩,⟨Z3205,(R (R Z7704 u30 30) u94 94),Z3205,Z3205⟩⟩,⟨⟨Z759,(R (R Z5098 u56 56) u120 120),Z759,Z759⟩,⟨(R Z1630 u30 30),Z6460,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2553,(R (R (R Z7238 u30 30) u94 94) u98 98),Z2553,Z2553⟩,Z3417⟩,⟨⟨(R Z932 u66 66),Z5401,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u101 Z1890 101),(R Z6907 u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2703 37),Z7406,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4200,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1190 85),(R (R Z5819 u56 56) u120 120),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u44 Z2232 44),Z7025,(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨(R u121 Z2981 121),Z7563,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4668,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1400 27),(R Z6130 u98 98),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2414,(R (R Z7129 u98 98) u104 104),Z2414,Z2414⟩,⟨Z3258,(R (R Z7731 u30 30) u94 94),Z3258,Z3258⟩⟩,⟨⟨(R u8 Z785 8),Z5163,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6512 u30 30) u94 94),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2592 u98 98),Z7278,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3539⟩,⟨⟨Z1002,(R (R Z5469 u56 56) u120 120),Z1002,Z1002⟩,⟨(R u37 Z1911 37),Z6931,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2771,(R (R Z7439 u30 30) u94 94),Z2771,Z2771⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3799,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1015 u4 4),(R (R Z5490 u56 56) u120 120),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1939 101),Z6937,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2778,(R Z7444 u98 98),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z441 65),Z4232,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1202,(R (R Z5834 u56 56) u120 120),Z1202,Z1202⟩,⟨(R u44 Z2237 44),Z7030,(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7637 u30 30) u94 94),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z671,Z4684,Z671,Z671⟩,⟨(R u91 Z1421 91),Z6148,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2424,(R Z7135 u98 98),Z2424,Z2424⟩,⟨Z3264,(R Z7738 u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u8 Z794 8),Z5172,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6532 u30 30) u94 94),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2606,Z7286,Z2606,Z2606⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1070 85),(R (R Z5583 u56 56) u120 120),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1996 101),Z6957,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2850,Z7475,Z2850,Z2850⟩⟩,⟨⟨Z491,Z4444,Z491,Z491⟩,⟨(R (R Z1252 u72 72) u120 120),Z5860,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u37 Z2294 37),Z7054,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3105,Z7657,Z3105,Z3105⟩⟩,⟨⟨Z702,Z5014,Z702,Z702⟩,⟨(R Z1496 u94 94),(R Z6310 u98 98),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2443,Z7167,Z2443,Z2443⟩,⟨Z3297,(R Z7771 u104 104),Z3297,Z3297⟩⟩,⟨⟨(R Z828 u72 72),Z5201,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1813 u67 67),(R Z6624 u104 104),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2649,Z7315,Z2649,Z2649⟩,Z3619⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z3882,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u85 Z1125 85),Z5755,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u44 Z2128 44),(R (R Z6988 u30 30) u94 94),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2937 121),Z7509,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4544,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1355 u94 94),Z6056,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2348,(R Z7085 u98 98),Z2348,Z2348⟩,⟨Z3172,(R (R (R Z7691 u30 30) u94 94) u98 98),Z3172,Z3172⟩⟩,⟨⟨Z737,Z5067,Z737,Z737⟩,⟨(R u91 Z1590 91),(R Z6364 u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7209,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3341,(R Z7815 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z907,Z5334,Z907,Z907⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6895,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2681,(R (R Z7354 u98 98) u104 104),Z2681,Z2681⟩,Z3666⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4129,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u85 Z1177 85),(R (R Z5785 u56 56) u120 120),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2220 u108 108),Z7007,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2953 57),Z7536,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z639,Z4624,Z639,Z639⟩,⟨(R u91 Z1388 91),Z6090,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2380,Z7116,Z2380,Z2380⟩,⟨(R Z3210 u94 94),(R (R (R Z7710 u30 30) u94 94) u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z765,Z5132,Z765,Z765⟩,⟨Z1642,Z6480,Z1642,Z1642⟩,⟨Z2564,(R (R Z7245 u30 30) u94 94),Z2564,Z2564⟩,Z3445⟩,⟨⟨(R u27 Z941 27),(R (R Z5408 u56 56) u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1896 101),Z6913,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2734 101),(R Z7424 u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3816,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1025 68),Z5497,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1958,Z6942,Z1958,Z1958⟩,⟨(R Z2801 u120 120),(R Z7449 u98 98),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z459,Z4252,Z459,Z459⟩,⟨(R u8 Z1209 8),Z5845,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u44 Z2242 44),Z7034,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7641 u30 30) u94 94),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z676,(R (R Z4712 u56 56) u120 120),Z676,Z676⟩,⟨(R u91 Z1425 91),Z6188,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2431,Z7140,Z2431,Z2431⟩,⟨Z3270,(R (R Z7743 u98 98) u104 104),Z3270,Z3270⟩⟩,⟨⟨Z806,Z5177,Z806,Z806⟩,⟨Z1734,(R Z6552 u98 98),Z1734,Z1734⟩,⟨Z2621,Z7293,Z2621,Z2621⟩,Z3572⟩⟩,⟨⟨⟨(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),Z3861,(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5677,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z2000 101),Z6973,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2856 u120 120),Z7480,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R Z506 u66 66),Z4468,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5870 u56 56) u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2311 101),Z7070,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3118 57),(R Z7664 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z710,Z5026,Z710,Z710⟩,⟨(R u27 Z1559 27),(R Z6318 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u44 Z2448 44),Z7190,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3306,Z7789,Z3306,Z3306⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z5273 u56 56) u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1818,Z6680,Z1818,Z1818⟩,⟨Z2656,(R Z7335 u104 104),Z2656,Z2656⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3942,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1133,Z5761,Z1133,Z1133⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6992 u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2941 121),(R (R Z7516 u30 30) u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z586 u4 4),Z4580,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u27 Z1364 27),(R (R Z6060 u30 30) u94 94),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2354,Z7090,Z2354,Z2354⟩,⟨Z3186,(R (R (R Z7695 u30 30) u94 94) u98 98),Z3186,Z3186⟩⟩,⟨⟨Z751,Z5079,Z751,Z751⟩,⟨(R u91 Z1597 91),Z6396,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2519 121),(R Z7228 u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3376,Z7837,Z3376,Z3376⟩⟩,⟨⟨Z914,(R (R Z5378 u56 56) u120 120),Z914,Z914⟩,⟨(R u37 Z1878 37),Z6899,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2688,(R Z7373 u104 104),Z2688,Z2688⟩,Z3690⟩⟩,⟨⟨⟨(R u8 Z363 8),Z4164,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1182,Z5796,Z1182,Z1182⟩,⟨(R u44 Z2225 44),(R Z7012 u104 104),(R u44 Z2225 44),(R u44 Z2225 44)⟩,⟨(R u121 Z2974 121),(R Z7544 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z644,Z4644,Z644,Z644⟩,⟨(R u91 Z1393 91),Z6100,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2388,(R (R Z7122 u30 30) u94 94),Z2388,Z2388⟩,⟨Z3234,(R (R Z7720 u30 30) u94 94),Z3234,Z3234⟩⟩,⟨⟨Z773,Z5150,Z773,Z773⟩,⟨Z1652,Z6488,Z1652,Z1652⟩,⟨Z2574,(R Z7252 u98 98),Z2574,Z2574⟩,Z3463⟩,⟨⟨(R u91 Z967 91),(R (R Z5412 u56 56) u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6918,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7430,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3821,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1029 68),Z5554,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1962 37),(R (R Z6948 u30 30) u94 94),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2805 u120 120),Z7458,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z475,Z4312,Z475,Z475⟩,⟨(R Z1223 u56 56),Z5850,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u44 Z2246 44),Z7039,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3074,(R Z7646 u98 98),Z3074,Z3074⟩⟩,⟨⟨Z684,Z4728,Z684,Z684⟩,⟨(R u91 Z1429 91),Z6224,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2435,(R Z7149 u104 104),Z2435,Z2435⟩,⟨Z3277,(R Z7754 u98 98),Z3277,Z3277⟩⟩,⟨⟨Z813,(R (R Z5183 u56 56) u120 120),Z813,Z813⟩,⟨Z1765,(R Z6562 u98 98),Z1765,Z1765⟩,⟨Z2632,Z7298,Z2632,Z2632⟩,Z3591⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3868,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5714,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u57 Z2067 57),Z6978,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2929 57),Z7486,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z511 u66 66),(R (R Z4500 u56 56) u120 120),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1307,Z6032,Z1307,Z1307⟩,⟨(R u101 Z2322 101),Z7076,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3138 121),Z7676,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5038 u56 56) u120 120),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u27 Z1566 27),Z6336,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u44 Z2453 44),Z7196,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3313,(R Z7804 u104 104),Z3313,Z3313⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5292,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u44 Z1823 44),Z6884,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2667,(R (R (R Z7343 u30 30) u94 94) u98 98),Z2667,Z2667⟩,Z3642⟩⟩,⟨⟨⟨Z326,Z4088,Z326,Z326⟩,⟨(R Z1147 u94 94),(R (R Z5770 u56 56) u120 120),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6997 u98 98),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2945 121),(R (R Z7520 u30 30) u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z602 68),Z4596,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u91 Z1379 91),Z6068,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2367,(R (R Z7107 u30 30) u94 94),Z2367,Z2367⟩,⟨Z3196,(R (R Z7700 u30 30) u94 94),Z3196,Z3196⟩⟩,⟨⟨Z755,Z5085,Z755,Z755⟩,⟨(R Z1627 u30 30),(R Z6454 u98 98),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2541,Z7234,Z2541,Z2541⟩,Z3384⟩,⟨⟨Z924,Z5390,Z924,Z924⟩,⟨(R u37 Z1885 37),Z6903,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2698 u120 120),(R Z7401 u98 98),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3697⟩⟩,⟨⟨⟨(R u8 Z373 8),Z4184,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u85 Z1187 85),(R (R Z5803 u56 56) u120 120),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u44 Z2229 44),Z7022,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2978 121),Z7558,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z650,(R (R Z4659 u56 56) u120 120),Z650,Z650⟩,⟨(R u27 Z1397 27),Z6122,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2403,(R (R Z7126 u30 30) u94 94),Z2403,Z2403⟩,⟨Z3246,(R (R Z7725 u30 30) u94 94),Z3246,Z3246⟩⟩,⟨⟨(R u8 Z779 8),Z5159,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R Z1656 u94 94),(R (R (R Z6502 u30 30) u94 94) u104 104),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2588 u98 98),(R Z7268 u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3510⟩,⟨⟨(R u91 Z980 91),Z5458,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1908 37),(R Z6924 u104 104),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2758,(R (R Z7435 u30 30) u94 94),Z2758,Z2758⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3833,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u68 Z1034 68),(R (R Z5573 u56 56) u120 120),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u37 Z1972 37),Z6953,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2827 u56 56),(R Z7464 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z484,(R (R Z4408 u56 56) u120 120),Z484,Z484⟩,⟨Z1238,Z5855,Z1238,Z1238⟩,⟨(R u37 Z2281 37),(R Z7045 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3100,(R Z7650 u98 98),Z3100,Z3100⟩⟩,⟨⟨(R Z695 u30 30),Z4928,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1470 u30 30),Z6302,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2439,Z7159,Z2439,Z2439⟩,⟨Z3291,(R Z7763 u98 98),Z3291,Z3291⟩⟩,⟨⟨Z822,(R (R Z5189 u56 56) u120 120),Z822,Z822⟩,⟨Z1791,(R Z6614 u104 104),Z1791,Z1791⟩,⟨Z2644,Z7308,Z2644,Z2644⟩,Z3613⟩⟩,⟨⟨⟨Z247,Z3876,Z247,Z247⟩,⟨Z1111,(R (R Z5747 u56 56) u120 120),Z1111,Z1111⟩,⟨(R u121 Z2106 121),(R (R Z6983 u30 30) u94 94),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2933 121),Z7503,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4524,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1331,Z6044,Z1331,Z1331⟩,⟨Z2339,Z7080,Z2339,Z2339⟩,⟨Z3155,Z7683,Z3155,Z3155⟩⟩,⟨⟨Z724,Z5063,Z724,Z724⟩,⟨(R u91 Z1580 91),Z6344,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2477,Z7203,Z2477,Z2477⟩,⟨Z3317,(R Z7810 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z896,(R (R Z5303 u56 56) u120 120),Z896,Z896⟩,⟨Z1830,(R (R Z6890 u30 30) u94 94),Z1830,Z1830⟩,⟨(R Z2673 u56 56),(R (R Z7349 u30 30) u94 94),(R Z2673 u56 56),(R Z2673 u56 56)⟩,Z3649⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),Z4112,(R (R (R Z349 u67 67) u69 69) u72 72),(R (R (R Z349 u67 67) u69 69) u72 72)⟩,⟨(R Z1169 u21 21),Z5777,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2207,(R Z7001 u104 104),Z2207,Z2207⟩,⟨(R u57 Z2949 57),(R Z7529 u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z614 u108 108),Z4612,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1383 91),Z6082,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2376,Z7112,Z2376,Z2376⟩,⟨(R Z3206 u94 94),(R (R (R Z7706 u30 30) u94 94) u104 104),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z760,Z5099,Z760,Z760⟩,⟨Z1631,(R Z6462 u104 104),Z1631,Z1631⟩,⟨Z2554,(R (R (R Z7240 u30 30) u94 94) u104 104),Z2554,Z2554⟩,Z3420⟩,⟨⟨(R Z933 u66 66),(R (R Z5404 u56 56) u120 120),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u101 Z1891 101),Z6908,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2706 37),Z7407,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4204,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1193,Z5820,Z1193,Z1193⟩,⟨(R u44 Z2233 44),Z7026,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2982 121),Z7564,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4672,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1401 27),Z6134,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2415,(R Z7131 u98 98),Z2415,Z2415⟩,⟨Z3259,(R (R Z7732 u30 30) u94 94),Z3259,Z3259⟩⟩,⟨⟨(R u8 Z786 8),Z5164,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6522 u30 30) u94 94),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2593 u98 98),Z7279,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3545⟩,⟨⟨Z1011,Z5470,Z1011,Z1011⟩,⟨(R u37 Z1912 37),Z6932,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R Z2774 u56 56),(R (R Z7440 u30 30) u94 94),(R Z2774 u56 56),(R Z2774 u56 56)⟩,Z3784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31425 ok31425)
