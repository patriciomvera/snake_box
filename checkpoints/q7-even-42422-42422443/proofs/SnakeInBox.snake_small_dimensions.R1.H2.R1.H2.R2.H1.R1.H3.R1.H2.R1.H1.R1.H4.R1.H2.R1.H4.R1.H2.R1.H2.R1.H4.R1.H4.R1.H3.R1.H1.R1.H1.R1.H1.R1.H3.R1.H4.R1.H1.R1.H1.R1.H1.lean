import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s36102 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224751841) (lf 1146892) (lf 57349)) (node (lf 11745435815) (lf 1026907585788018718) (lf 8781695110963702595632) (lf 11745435815)) (node (lf 1459221260487139394) (lf 139654084034686) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 131407277777063) (lf 1008916278968844328) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7379454313395251101828) (lf 3375413) (lf 8781695091172493295628) (lf 7379454313395251101828)) (node (lf 104465417232550) (lf 1135014320561684532) (lf 104465417232550) (lf 104465417232550)) (node (lf 647239) (lf 9150593950447406153752) (lf 647239) (lf 647239)) (node (lf 132507057873125) (lf 1080989266438029356) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 2214797321) (lf 3309929) (lf 140750776959046) (lf 2214797321)) (node (lf 12953526453) (lf 131955758227542) (lf 12953526453) (lf 12953526453)) (node (lf 6376087579) (lf 7084387479601361141788) (lf 6376087579) (lf 6376087579)) (node (lf 8389599349) (lf 8486457139288823463994) (lf 8389599349) (lf 8389599349))) (node (node (lf 10551816850933027127318) (lf 125357412974692) (lf 8707709967489032486944) (lf 10551816850933027127318)) (node (lf 9298023808194401632412) (lf 1116979578671136798) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 794719) (lf 7895990176750040891422) (lf 794719) (lf 794719)) (node (lf 141304224768189) (lf 9298185950421209350228) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1138823) (lf 3252619) (lf 8191048000041778364428) (lf 1138823)) (node (lf 10920940896786378440712) (lf 131952670761000) (lf 8707854103567829532742) (lf 10920940896786378440712)) (node (lf 118210990497927) (lf 6198817661073102192664) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789404901) (lf 9371954888128416448552) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7527046280383705464964) (lf 3522875) (lf 1310752) (lf 7527046280383705464964)) (node (lf 97318524526737) (lf 1135014320964337722) (lf 97318524526737) (lf 97318524526737)) (node (lf 5839167571) (lf 8412426952121298173980) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007367613317292) (lf 8265006131814288850990) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10404369013426501156891) (lf 3252619) (lf 87971265249306) (lf 10404369013426501156891)) (node (lf 137451705696443) (lf 1144037459983581280) (lf 137451705696443) (lf 137451705696443)) (node (lf 53332555767837) (lf 131954818383900) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549813) (lf 9298194943326812946490) (lf 16980549813) (lf 16980549813))) (node (node (lf 1318945) (lf 878304192119652376) (lf 108863462883376) (lf 1318945)) (node (lf 12953575583) (lf 954857688666898476) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490653) (lf 9150449838557864919070) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872513900345000124) (lf 9298194964217533874272) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1122437) (lf 3490073) (lf 108861046964236) (lf 1122437)) (node (lf 3959808035) (lf 1008913530458210348) (lf 3959808035) (lf 3959808035)) (node (lf 127556839325832) (lf 8264916047727113371672) (lf 127556839325832) (lf 127556839325832)) (node (lf 136905372803273) (lf 8264952087519248678956) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1728659) (lf 3195211) (lf 1818718) (lf 1728659)) (node (lf 132504104607889) (lf 1135014321366990912) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832804037) (lf 9297915703657241051164) (lf 14832804037) (lf 14832804037)) (node (lf 8855513644349823500462) (lf 8264979113515059462196) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 51131384602653) (lf 3408255) (lf 140747824168986) (lf 51131384602653)) (node (lf 35738221977629) (lf 138554572365948) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298167940976811278492) (lf 8412724189696705167388) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8523849851) (lf 1080989267780206656) (lf 8523849851) (lf 8523849851))) (node (node (lf 88521357598865) (lf 756690508633669660) (lf 130855037943876) (lf 88521357598865)) (node (lf 96718788228421268019740704) (lf 1116994971833925690) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15504007331) (lf 9150620975343705309214) (lf 15504007331) (lf 15504007331)) (node (lf 140204578824415) (lf 1144050660901109880) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1188963496369373188) (lf 3277089) (lf 8781496932788888633356) (lf 1188963496369373188)) (node (lf 103915728511117) (lf 1026916381881040942) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925327) (lf 9150422813661565763608) (lf 1925327) (lf 1925327)) (node (lf 909419) (lf 131954818514988) (lf 909419) (lf 909419))) (node (node (lf 1237015) (lf 3277149) (lf 122058407919676) (lf 1237015)) (node (lf 1515671) (lf 139651400097918) (lf 1515671) (lf 1515671)) (node (lf 5839167513) (lf 900815593455075356) (lf 5839167513) (lf 5839167513)) (node (lf 1153054011731837104) (lf 9298167918430513791028) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12684894365) (lf 107214061830190) (lf 8707863086577828479002) (lf 12684894365)) (node (lf 103916399665309) (lf 837755302262030364) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699612375) (lf 1144046257217454108) (lf 140202699612375) (lf 140202699612375)) (node (lf 2072701) (lf 1035953272043389028) (lf 2072701) (lf 2072701))) (node (node (lf 7084274890716363292816) (lf 131954482839580) (lf 140753327095916) (lf 7084274890716363292816)) (node (lf 7121298999747529801888) (lf 1008923973939626070) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 134706081079493) (lf 9150368779262130241576) (lf 134706081079493) (lf 134706081079493)) (node (lf 70926889394241) (lf 84671522357256) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 155655) (lf 141304224555201) (lf 108861046964236) (lf 155655)) (node (lf 15503515811) (lf 1116999920575774750) (lf 8781541995173441486908) (lf 15503515811)) (node (lf 125908377215173) (lf 6198808653873847435288) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143297191) (lf 1117002670025932840) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155211) (lf 3506485) (lf 87971265249306) (lf 1155211)) (node (lf 1071961176731410598) (lf 109964250529850) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449731143) (lf 9150611964845915668504) (lf 7449731143) (lf 7449731143)) (node (lf 139104127639725) (lf 1144046258291195948) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268893321) (lf 3260781) (lf 130856648556636) (lf 10268893321)) (node (lf 12953526441) (lf 1144031962425442390) (lf 12953526441) (lf 12953526441)) (node (lf 16846135515) (lf 8412553052910864777244) (lf 16846135515) (lf 16846135515)) (node (lf 8389566565) (lf 9150548933142830039098) (lf 8389566565) (lf 8389566565))) (node (node (lf 105014166282395) (lf 136349106659448) (lf 8191345248612301635616) (lf 105014166282395)) (node (lf 4362592315) (lf 837761899331797032) (lf 4362592315) (lf 4362592315)) (node (lf 6510338081) (lf 7084360459103108497438) (lf 6510338081) (lf 6510338081)) (node (lf 141304224719085) (lf 1144046260975550548) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1204363) (lf 3383707) (lf 9445426597056309575692) (lf 1204363)) (node (lf 128104447402121) (lf 1116999921246863400) (lf 9445732873716808532038) (lf 128104447402121)) (node (lf 7896134315035445444742) (lf 7895918115857467949080) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803303) (lf 9150620980841263448104) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 97316510998665) (lf 3375425) (lf 108862389141536) (lf 97316510998665)) (node (lf 106114751783057) (lf 963877535526600768) (lf 106114751783057) (lf 106114751783057)) (node (lf 14698602707) (lf 9371657643955939688476) (lf 14698602707) (lf 14698602707)) (node (lf 13503516619794991923246) (lf 1080981569990737966) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 8043618172539944263818) (lf 3449251) (lf 8191075029336124031002) (lf 8043618172539944263818)) (node (lf 1548349) (lf 131956696973379) (lf 1548349) (lf 1548349)) (node (lf 12839366271999406669852) (lf 8265096193911231774748) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9298276040562678857908) (lf 9298276008120105762874) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 35736342749209) (lf 963877532842246168) (lf 130853695766576) (lf 35736342749209)) (node (lf 17114325179) (lf 1116987275252531244) (lf 17114325179) (lf 17114325179)) (node (lf 140752589668572) (lf 1144024267119116318) (lf 140752589668572) (lf 140752589668572)) (node (lf 2089087) (lf 9298276029010826690656) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1613957) (lf 3293467) (lf 129751768203276) (lf 1613957)) (node (lf 1342130966965354530) (lf 131954482970668) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 876623) (lf 6862999526919656341528) (lf 876623) (lf 876623)) (node (lf 9150666052579048063176) (lf 900822191598682156) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12147990681) (lf 3178833) (lf 2097280) (lf 12147990681)) (node (lf 8855301943827497287824) (lf 117661167542358) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1761367) (lf 7084324429206577840156) (lf 1761367) (lf 1761367)) (node (lf 132507192107241) (lf 9297996781644673400884) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85837127663781805736280076) (lf 3309953) (lf 8191147086930162090010) (lf 85837127663781805736280076)) (node (lf 68723839311901) (lf 1135043454868357240) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825498701911) (lf 9298167905236374257692) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523833435) (lf 9372062987713613070400) (lf 8523833435) (lf 8523833435))) (node (node (lf 123705863954577) (lf 810733704162213916) (lf 129755660517446) (lf 123705863954577)) (node (lf 106115691323553) (lf 123158725263456) (lf 106115691323553) (lf 106115691323553)) (node (lf 64328745951333) (lf 9298275992726942973982) (lf 64328745951333) (lf 64328745951333)) (node (lf 1153061709118423230) (lf 8190984947447971807240) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 84122371432583) (lf 3408169) (lf 8707754992490189996044) (lf 84122371432583)) (node (lf 103365905588364) (lf 1116999921649516590) (lf 103365905588364) (lf 103365905588364)) (node (lf 1925339) (lf 1008916277895102488) (lf 1925339) (lf 1925339)) (node (lf 16040943843) (lf 8265096202707324796972) (lf 16040943843) (lf 16040943843))) (node (node (lf 10268893331) (lf 3211615) (lf 108864805060676) (lf 10268893331)) (node (lf 104465954029718) (lf 1026937272601968724) (lf 104465954029718) (lf 104465954029718)) (node (lf 8120967253) (lf 8412499009715336232988) (lf 8120967253) (lf 8120967253)) (node (lf 958563) (lf 9298276004821570879540) (lf 958563) (lf 958563))) (node (node (lf 121508719763613) (lf 107214867136570) (lf 103364830920736) (lf 121508719763613)) (node (lf 139100906021021) (lf 1008892088102420508) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202699579551) (lf 6346436652957855711262) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889492541) (lf 131956832010342) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8265006124671624741008) (lf 1135014318951071772) (lf 7305793455477668479024) (lf 8265006124671624741008)) (node (lf 9445602264933327044768) (lf 1035951069262037088) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1099005867797004484) (lf 9150395800859894513704) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 14167680481138641207360) (lf 103363220307976) (lf 14167680481138641207360) (lf 14167680481138641207360))))) (node (node (node (node (lf 548883) (lf 141303419248833) (lf 129751768203276) (lf 548883)) (node (lf 8486285992611741450374) (lf 878307491728326696) (lf 8781695117560772362300) (lf 8486285992611741450374)) (node (lf 8412670170696942895236) (lf 7822122132363240767512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1071984270166769830) (lf 1080980470076440616) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 147337511018500) (lf 3424567) (lf 107762474844186) (lf 147337511018500)) (node (lf 35737416622125) (lf 1008908580441292858) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040845519) (lf 1144046256949018648) (lf 16040845519) (lf 16040845519)) (node (lf 139104396091565) (lf 8486313017503677579310) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12416393353) (lf 3285391) (lf 130856782774366) (lf 12416393353)) (node (lf 16711622825) (lf 1035951072684589152) (lf 16711622825) (lf 16711622825)) (node (lf 14967070875) (lf 9297996768450533867548) (lf 14967070875) (lf 14967070875)) (node (lf 7852564533) (lf 9150593969139103825978) (lf 7852564533) (lf 7852564533))) (node (node (lf 122606218076311) (lf 139647641542782) (lf 9445723845626832846880) (lf 122606218076311)) (node (lf 4228341807) (lf 1026913083681701928) (lf 4228341807) (lf 4228341807)) (node (lf 6510321697) (lf 9150395795362336374814) (lf 6510321697) (lf 6510321697)) (node (lf 141304224653501) (lf 9150593984532266614870) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1597587) (lf 3178765) (lf 8117288045344570212364) (lf 1597587)) (node (lf 128105521160329) (lf 878304193461829676) (lf 9445732885811436437596) (lf 128105521160329)) (node (lf 128106595147973) (lf 9150296712871999160344) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915945) (lf 1135039058768003112) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 87970662154376) (lf 3522881) (lf 129753110380576) (lf 87970662154376)) (node (lf 97318390276241) (lf 1026927930309902400) (lf 97318390276241) (lf 97318390276241)) (node (lf 51132995625029) (lf 6862945485923151052828) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203907735783) (lf 1080990366083891246) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 18143888236557) (lf 3219847) (lf 96767358402586) (lf 18143888236557)) (node (lf 68723839311931) (lf 1135032459752079460) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218709) (lf 9298113862040845713436) (lf 139103322218709) (lf 139103322218709)) (node (lf 141303956283625) (lf 1117002671636545600) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 53330676293661) (lf 1035935126880305176) (lf 120958896275516) (lf 53330676293661)) (node (lf 1581121) (lf 1008901983707070510) (lf 1581121) (lf 1581121)) (node (lf 140752589668512) (lf 9298122870339612098590) (lf 140752589668512) (lf 140752589668512)) (node (lf 14093889002893577404478) (lf 9371981942711529554020) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 4764803079) (lf 3490077) (lf 7305703363693911605260) (lf 4764803079)) (node (lf 7315267629) (lf 1135014320024813612) (lf 7315267629) (lf 7315267629)) (node (lf 1486246157188972610) (lf 8486313005409049673752) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 9150666052579047833768) (lf 8486340038001930223660) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14295670937) (lf 3293521) (lf 120958090969136) (lf 14295670937)) (node (lf 169332575764533) (lf 126457260564582) (lf 169332575764533) (lf 169332575764533)) (node (lf 122609976533143) (lf 8412490002516081475612) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507192074417) (lf 9150449850652492824628) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 103914654638235) (lf 107212853870620) (lf 8781496940485470027802) (lf 103914654638235)) (node (lf 68723570745373) (lf 1144052853146370172) (lf 68723570745373) (lf 68723570745373)) (node (lf 105784551419033653416149022) (lf 9150611967044938924060) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980599003) (lf 1144030867007455316) (lf 16980599003) (lf 16980599003))) (node (node (lf 123705863938201) (lf 109964250284060) (lf 130856648556636) (lf 123705863938201)) (node (lf 106115557171361) (lf 136352864796792) (lf 106115557171361) (lf 106115557171361)) (node (lf 13134568226422340206660) (lf 8412490009113151242280) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 70927023841401) (lf 1114120) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 92919001325701) (lf 3162411) (lf 8560280119092047478796) (lf 92919001325701)) (node (lf 129754989961356) (lf 109964250480692) (lf 129754989961356) (lf 129754989961356)) (node (lf 14832738501) (lf 8265096191712208519192) (lf 14832738501) (lf 14832738501)) (node (lf 68726792478821) (lf 8265105209906579554348) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14429642899) (lf 3375461) (lf 129755526299716) (lf 14429642899)) (node (lf 3825639449) (lf 1117009268907638868) (lf 3825639449) (lf 3825639449)) (node (lf 1549304248956272724) (lf 6862999529118679597084) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2056437) (lf 8486367067296275890234) (lf 2056437) (lf 2056437))) (node (node (lf 121508719730829) (lf 13423370384) (lf 129753110380576) (lf 121508719730829)) (node (lf 106115557073053) (lf 1134992877669023772) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918371161194654) (lf 8264898036627138740254) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 114852675792889672658419804) (lf 138554572865660) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 811043) (lf 878297595452440606) (lf 8191246178216592326704) (lf 811043)) (node (lf 680003) (lf 1144037460319125600) (lf 680003) (lf 680003)) (node (lf 61029942616135) (lf 8486340035802906968104) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304359002305) (lf 129751499767816) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1138821) (lf 9482770506746634698944) (lf 84671790792716) (lf 1138821)) (node (lf 57727649128457) (lf 1008898684836642856) (lf 8781650085962545086532) (lf 57727649128457)) (node (lf 12027664488512300269574) (lf 8486204919017992585240) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 57731273498665) (lf 8486511172588747358248) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 95118293082253) (lf 3359035) (lf 127553684439066) (lf 95118293082253)) (node (lf 1369129474381430828) (lf 131954483085370) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 2752590) (lf 900806797361922076) (lf 2752590) (lf 2752590)) (node (lf 9298240007368016167084) (lf 8412553062806469427246) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 32437673631771) (lf 3391859) (lf 140753058660456) (lf 32437673631771)) (node (lf 11585104751533025091610) (lf 1117015862219309152) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1810525) (lf 954873082634993692) (lf 1810525) (lf 1810525)) (node (lf 16712114389) (lf 9150611983537613340730) (lf 16712114389) (lf 16712114389))) (node (node (lf 8191210140627843104918) (lf 711652308504789016) (lf 8707908125872637149216) (lf 8191210140627843104918)) (node (lf 8523341871) (lf 1134999474738790440) (lf 8523341871) (lf 8523341871)) (node (lf 1056865) (lf 8264979101420431556638) (lf 1056865) (lf 1056865)) (node (lf 139104664395965) (lf 9150612004428334268512) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 872488965) (lf 3293453) (lf 8781370831999322030092) (lf 872488965)) (node (lf 1044936279962468488) (lf 954870334929666092) (lf 9445795936206219739228) (lf 1044936279962468488)) (node (lf 127556839325892) (lf 8264898033328603856920) (lf 127556839325892) (lf 127556839325892)) (node (lf 132506789388457) (lf 900815594528817196) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 792721505079361672) (lf 3342661) (lf 1540156) (lf 792721505079361672)) (node (lf 132503030833297) (lf 131954483134528) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510330785989) (lf 8412471988117571960860) (lf 121510330785989) (lf 121510330785989)) (node (lf 140203907735727) (lf 1135039059170656302) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 51129237069837) (lf 3441021) (lf 120956614574106) (lf 51129237069837)) (node (lf 33539064438813) (lf 1117019164512288870) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053717661) (lf 1080981568782778396) (lf 139103053717661) (lf 139103053717661)) (node (lf 140754200461496) (lf 9371909865326282195008) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10625756967207516225560) (lf 1134990678310223896) (lf 140750105870396) (lf 10625756967207516225560)) (node (lf 70922862469153) (lf 109963646206010) (lf 70922862469153) (lf 70922862469153)) (node (lf 15504023779) (lf 9150593953745941037086) (lf 15504023779) (lf 15504023779)) (node (lf 141304358985951) (lf 1117024664419237990) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 13355901063) (lf 3440927) (lf 7305757406889440149516) (lf 13355901063)) (node (lf 33538393350157) (lf 864786795295408174) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925325) (lf 7896044216647034552344) (lf 1925325) (lf 1925325)) (node (lf 8255283307) (lf 900825490133614636) (lf 8255283307) (lf 8255283307))) (node (node (lf 954862087519273106) (lf 3490139) (lf 140749300564016) (lf 954862087519273106)) (node (lf 134153036562613) (lf 136352864755832) (lf 134153036562613) (lf 134153036562613)) (node (lf 122060220711062) (lf 9297933718055750565916) (lf 122060220711062) (lf 122060220711062)) (node (lf 141303419347121) (lf 8265105214304626065460) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 103914386186381) (lf 107213659177000) (lf 8560280126788628873242) (lf 103914386186381)) (node (lf 106115557187757) (lf 711654512695427100) (lf 106115557187757) (lf 106115557187757)) (node (lf 123710025162911) (lf 9150620974244193681436) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114816699) (lf 131956429357152) (lf 17114816699) (lf 17114816699))) (node (node (lf 106113677861009) (lf 1008892087766876188) (lf 140752387571806) (lf 106113677861009)) (node (lf 106115288670369) (lf 1026937272937513044) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307497681093) (lf 6641611585233067819048) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023808577) (lf 122054918258696) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 110512261177481) (lf 3178801) (lf 8560289126291302236172) (lf 110512261177481)) (node (lf 4228259887) (lf 1026927929504596020) (lf 4228259887) (lf 4228259887)) (node (lf 14832738445) (lf 9298122867041077215256) (lf 14832738445) (lf 14832738445)) (node (lf 1639370194860933164) (lf 9150593961442522431532) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 7895918115861830975622) (lf 3359079) (lf 122059079008326) (lf 7895918115861830975622)) (node (lf 8120705081) (lf 1008923973604081750) (lf 8120705081) (lf 8120705081)) (node (lf 6376104027) (lf 8412526031313100505116) (lf 6376104027) (lf 6376104027)) (node (lf 2056403) (lf 1008916280176803898) (lf 2056403) (lf 2056403))) (node (node (lf 34636831121435) (lf 117660831580246) (lf 8707655924293503942688) (lf 34636831121435)) (node (lf 139100905971869) (lf 954849992085504030) (lf 139100905971869) (lf 139100905971869)) (node (lf 1843297) (lf 7895981169550786134046) (lf 1843297) (lf 1843297)) (node (lf 114852565098911132447113276) (lf 9150548947436481200212) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3154452519) (lf 109964250300446) (lf 8560280138883256778800) (lf 3154452519)) (node (lf 1728707) (lf 1117019161089736806) (lf 1728707) (lf 1728707)) (node (lf 131407277777123) (lf 900825489865179176) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358904033) (lf 8781695088973470040072) (lf 141304358904033) (lf 141304358904033)))))) (node (node (node (node (node (lf 155653) (lf 141304224751809) (lf 96766418878476) (lf 155653)) (node (lf 11342766215) (lf 131951999082526) (lf 8781713125362212110384) (lf 11342766215)) (node (lf 1459212463387459588) (lf 1135043455203901560) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 128108608413863) (lf 1026930677478359080) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7379454317793297612932) (lf 3391797) (lf 9445777877827245113356) (lf 7379454317793297612932)) (node (lf 1071961176731410598) (lf 1144021519816441908) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 778319) (lf 9298167903037351002136) (lf 778319) (lf 778319)) (node (lf 139104396091627) (lf 9150611975841031946284) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3825410057) (lf 3178861) (lf 122060555403356) (lf 3825410057)) (node (lf 12416622761) (lf 1117010364661170262) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357961242) (lf 900822190524940316) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121131109) (lf 1080980471284400186) (lf 8121131109) (lf 8121131109))) (node (node (lf 86441664369572614550798358) (lf 126456924602470) (lf 8781496943784004911136) (lf 86441664369572614550798358)) (node (lf 9298010295745849426076) (lf 1144001176435408926) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8657838175) (lf 8264925058224903012382) (lf 8657838175) (lf 8657838175)) (node (lf 139105067180253) (lf 1080990368634028116) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1204359) (lf 3318163) (lf 8559982881516640485388) (lf 1204359)) (node (lf 89464347826477860678582280) (lf 131952670171176) (lf 8781641079862801956934) (lf 89464347826477860678582280)) (node (lf 127007083520135) (lf 6420178589958019465240) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835916005) (lf 1080989266169593896) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7527046286980976582794) (lf 3277117) (lf 96767761055776) (lf 7527046286980976582794)) (node (lf 106114751783081) (lf 1144021520219095098) (lf 106114751783081) (lf 106114751783081)) (node (lf 6107603027) (lf 1080950782456741916) (lf 6107603027) (lf 6107603027)) (node (lf 1957999) (lf 1080969475362652206) (lf 1957999) (lf 1957999))) (node (node (lf 10404369013426366930962) (lf 3375481) (lf 6493974574551758274586) (lf 10404369013426366930962)) (node (lf 1126004373065261210) (lf 1144037463741677664) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 68725987057693) (lf 1117002669220626460) (lf 68725987057693) (lf 68725987057693)) (node (lf 16443547861) (lf 1117024661466447930) (lf 16443547861) (lf 16443547861))) (node (node (lf 18144022470681) (lf 878307490654584856) (lf 120958090969136) (lf 18144022470681)) (node (lf 17114341567) (lf 1008900884195442732) (lf 17114341567) (lf 17114341567)) (node (lf 123710025212065) (lf 9371810767442782191646) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445872513899808129212) (lf 1117024664016584800) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221568645) (lf 3162395) (lf 120955675049996) (lf 13221568645)) (node (lf 1342104577880981538) (lf 1026915282369413164) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 127556839309448) (lf 1080958478769815576) (lf 127556839309448) (lf 127556839309448)) (node (lf 136905372803241) (lf 1080962878158569516) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403111059) (lf 3260747) (lf 1900648) (lf 10403111059)) (node (lf 7084346957107568115856) (lf 1144019867797536832) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16443482325) (lf 6420241642551826022428) (lf 16443482325) (lf 16443482325)) (node (lf 9372026984762365821102) (lf 8486340042399976734772) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 51131384569869) (lf 3441023) (lf 6936768489915630878746) (lf 51131384569869)) (node (lf 68723839311925) (lf 138554572824700) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298154428528259072156) (lf 8486511165991677591580) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8389615723) (lf 1117024661869101120) (lf 8389615723) (lf 8389615723))) (node (node (lf 106113677910169) (lf 878294296783290396) (lf 140750642741316) (lf 106113677910169)) (node (lf 106115691421873) (lf 1135009370343440442) (lf 106115691421873) (lf 106115691421873)) (node (lf 8634112179769926238370) (lf 9298194927933650157598) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 140203773386943) (lf 1144052859924365436) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1188972292462395396) (lf 3293473) (lf 8191237151226128269324) (lf 1188972292462395396)) (node (lf 130304812916909) (lf 1026927929101942830) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695883) (lf 9297996766251510611992) (lf 1695883) (lf 1695883)) (node (lf 16040960235) (lf 1135017068803883052) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080579607) (lf 3293533) (lf 127555966140476) (lf 2080579607)) (node (lf 1564839) (lf 963886881576763476) (lf 1564839) (lf 1564839)) (node (lf 8120967255) (lf 7822203199355556839452) (lf 8120967255) (lf 8120967255)) (node (lf 1153054011731804336) (lf 9150620987438333214772) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 14832378013) (lf 98965711314996) (lf 8707908122574102265882) (lf 14832378013)) (node (lf 139100906021045) (lf 109961632940060) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699612319) (lf 9298275991627431346204) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889607277) (lf 131956697792612) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 8264866511433774596240) (lf 1116978478823964700) (lf 8117414165925346115632) (lf 8264866511433774596240)) (node (lf 9445602264933595545776) (lf 131955757809750) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003074085041039229124) (lf 6862999535715749363752) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70926620958785) (lf 7305604282303086018568) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 286727) (lf 141303956250849) (lf 120955675049996) (lf 286727)) (node (lf 11745419399) (lf 1134993976845107230) (lf 8560280145480326545468) (lf 11745419399)) (node (lf 8412670172896167502018) (lf 6420169582758764707864) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1071984270166999238) (lf 1135017068535447592) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1269899) (lf 3522869) (lf 1261594) (lf 1269899)) (node (lf 130854635823270) (lf 954865384912748602) (lf 130854635823270) (lf 130854635823270)) (node (lf 7449862223) (lf 9298185917435860516888) (lf 7449862223) (lf 7449862223)) (node (lf 139104396091621) (lf 9298276000423524368428) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 88520954929289) (lf 3309933) (lf 140752253354076) (lf 88520954929289)) (node (lf 12953526425) (lf 1144031966183538774) (lf 12953526425) (lf 12953526425)) (node (lf 14832853147) (lf 8486340029205837201436) (lf 14832853147) (lf 14832853147)) (node (lf 8389566549) (lf 8412724206189379584058) (lf 8389566549) (lf 8389566549))) (node (node (lf 122606352326811) (lf 136352529252472) (lf 8560280130087163756576) (lf 122606352326811)) (node (lf 4362592303) (lf 109962438246440) (lf 4362592303) (lf 4362592303)) (node (lf 70925010329633) (lf 8264952079822667284510) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224719069) (lf 9298276022413756923988) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1335435) (lf 3211529) (lf 87970325725196) (lf 1335435)) (node (lf 101716705222793) (lf 1135014319756378152) (lf 8781695123058330501190) (lf 101716705222793)) (node (lf 8486430125394151096454) (lf 8264852997332330070040) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404873) (lf 9298194933431208296488) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 97317584773261) (lf 3408193) (lf 120957017227296) (lf 97317584773261)) (node (lf 132504104607919) (lf 1008911878976176192) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134419) (lf 6346436651858344083484) (lf 14430134419) (lf 14430134419)) (node (lf 13503584176538449985582) (lf 8486511175887282241582) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 8043618171440365453450) (lf 3473785) (lf 8560009910810986151962) (lf 8043618171440365453450)) (node (lf 35738222026805) (lf 131956697751652) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492374438441861148) (lf 8412670146501176623132) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2039929) (lf 1008916280579457088) (lf 2039929) (lf 2039929))) (node (node (lf 53330676293663) (lf 1008913529116033048) (lf 140749300564016) (lf 53330676293663)) (node (lf 12819226783) (lf 1135001673762045996) (lf 12819226783) (lf 12819226783)) (node (lf 123709958095008) (lf 1080980469405351966) (lf 123709958095008) (lf 123709958095008)) (node (lf 70927023824991) (lf 1080990369707769956) (lf 70927023824991) (lf 70927023824991)))) (node (node (node (lf 1105927) (lf 3326235) (lf 130851279847436) (lf 1105927)) (node (lf 1417261) (lf 1116987274916986924) (lf 1417261) (lf 1417261)) (node (lf 745539) (lf 7896017195049270280216) (lf 745539) (lf 745539)) (node (lf 9150666052579048063144) (lf 7822257251347178405932) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14295474329) (lf 3211601) (lf 103365904662576) (lf 14295474329)) (node (lf 8855301943827363070096) (lf 123158725681248) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 5839151175) (lf 900814493943431196) (lf 5839151175) (lf 5839151175)) (node (lf 141303419363565) (lf 900825490670485556) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10478164998020239958028) (lf 83572548526104) (lf 8117414153830718210074) (lf 10478164998020239958028)) (node (lf 33538661785629) (lf 1135043458626453624) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690001951) (lf 9371954881531346681884) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523833403) (lf 1008922878186094676) (lf 8523833403) (lf 8523833403))) (node (node (lf 123708011454623) (lf 837755301926486044) (lf 130855172161606) (lf 123708011454623)) (node (lf 141300197744817) (lf 125357748519012) (lf 141300197744817) (lf 141300197744817)) (node (lf 59930430971973) (lf 6862963506918730334248) (lf 59930430971973) (lf 59930430971973)) (node (lf 1153061708313116862) (lf 8781280757807751200776) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 92919001325703) (lf 3424553) (lf 8781541968785162420236) (lf 92919001325703)) (node (lf 129754989985965) (lf 1135014320159031342) (lf 129754989985965) (lf 129754989985965)) (node (lf 1794187) (lf 1117002668952191000) (lf 1794187) (lf 1794187)) (node (lf 16846282987) (lf 9150539918246993887276) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671562903) (lf 3244383) (lf 120959433146436) (lf 10671562903)) (node (lf 1515577) (lf 1026937276360065108) (lf 1515577) (lf 1515577)) (node (lf 6510256153) (lf 1080959578549895196) (lf 6510256153) (lf 6510256153)) (node (lf 1007715) (lf 900825491073138746) (lf 1007715) (lf 1007715))) (node (node (lf 12684861581) (lf 105562781081664) (lf 107762877497376) (lf 12684861581)) (node (lf 106115557138605) (lf 1026906486611935260) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699514015) (lf 6862945487022662680606) (lf 140202699514015) (lf 140202699514015)) (node (lf 70926889361469) (lf 1117019164847833190) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 8265006124671490523280) (lf 1144000076588236828) (lf 8191237171017337569328) (lf 8265006124671490523280)) (node (lf 9445602263833815416992) (lf 131956428898400) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1099008066820260036) (lf 900822191330246696) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 141304359002361) (lf 107761266884616) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 548899) (lf 9482770506747171700960) (lf 130851279847436) (lf 548899)) (node (lf 1384489) (lf 109964250382376) (lf 8191246189211708604484) (lf 1384489)) (node (lf 8412670172895966150788) (lf 7895909108658213191704) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1071983720075411622) (lf 9298113868637915480104) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 147337511141389) (lf 3473719) (lf 108861986488346) (lf 147337511141389)) (node (lf 35737416622121) (lf 1008913531397734458) (lf 35737416622121) (lf 35737416622121)) (node (lf 130856783569094) (lf 9298275989428408090648) (lf 130856783569094) (lf 130856783569094)) (node (lf 132507057627309) (lf 7084387489496965791790) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 101715631349897) (lf 3309935) (lf 140752387571806) (lf 101715631349897)) (node (lf 16711622809) (lf 131956428857440) (lf 16711622809) (lf 16711622809)) (node (lf 14698569883) (lf 900825489059872796) (lf 14698569883) (lf 14698569883)) (node (lf 7852433461) (lf 9298167921729048674362) (lf 7852433461) (lf 7852433461))) (node (node (lf 122608365592731) (lf 139651064135806) (lf 8707863089876363362336) (lf 122608365592731)) (node (lf 4228341791) (lf 1035920282936459304) (lf 4228341791) (lf 4228341791)) (node (lf 8657838173) (lf 9297969747952281223198) (lf 8657838173) (lf 8657838173)) (node (lf 141304224522429) (lf 1080989269256601686) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1597603) (lf 3195149) (lf 8191075021639542636556) (lf 1597603)) (node (lf 828759099802173576) (lf 878307491996762156) (lf 8781695135152958406748) (lf 828759099802173576)) (node (lf 110514274869385) (lf 9297870665461944008728) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608430249) (lf 9298275998224501112872) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 96766755176584) (lf 3547567) (lf 130852622024736) (lf 96766755176584)) (node (lf 132503030833321) (lf 1035935129564659776) (lf 132503030833321) (lf 132503030833321)) (node (lf 6241820741) (lf 900812294920142876) (lf 6241820741) (lf 6241820741)) (node (lf 132507192058063) (lf 9150620984139798331438) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 33537319477275) (lf 3375485) (lf 103364428267546) (lf 33537319477275)) (node (lf 33539064504365) (lf 1135032463510175844) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709890928797) (lf 9371900838335818137628) (lf 123709890928797) (lf 123709890928797)) (node (lf 141303956185273) (lf 1144024269400817728) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 53330676293657) (lf 131951596429336) (lf 122058407919676) (lf 53330676293657)) (node (lf 35738221944865) (lf 1026916382216585262) (lf 35738221944865) (lf 35738221944865)) (node (lf 140752589652128) (lf 8412724190796216795166) (lf 140752589652128) (lf 140752589652128)) (node (lf 14093889002893577273406) (lf 1117024664285020260) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 10134560903) (lf 3522845) (lf 8117360102938608271372) (lf 10134560903)) (node (lf 4094009357) (lf 1144008872681259052) (lf 4094009357) (lf 4094009357)) (node (lf 1695949) (lf 9150395792063801491480) (lf 1695949) (lf 1695949)) (node (lf 9150666052578913616040) (lf 1080966176693501996) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14295670941) (lf 3342673) (lf 122057602613296) (lf 14295670941)) (node (lf 169332575797301) (lf 16107765899) (lf 169332575797301) (lf 169332575797301)) (node (lf 122060220809414) (lf 8486276978811053899804) (lf 122060220809414) (lf 122060220809414)) (node (lf 141303419363505) (lf 9371810779537410097204) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10537361549) (lf 86871083409438) (lf 9445615755937240875034) (lf 10537361549)) (node (lf 95509714830349899919687724) (lf 1144052856904466556) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 140202833862875) (lf 9298185919634883772444) (lf 140202833862875) (lf 140202833862875)) (node (lf 16980598971) (lf 1008923977697722454) (lf 16980598971) (lf 16980598971))) (node (node (lf 106113677893777) (lf 954848892238331932) (lf 140752253354076) (lf 106113677893777)) (node (lf 106115557105825) (lf 138551888052348) (lf 106115557105825) (lf 106115557105825)) (node (lf 13134604257418583777348) (lf 8486276985408123666472) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 70927023841377) (lf 107761266884616) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 110511187370117) (lf 3195179) (lf 8707854071681992327180) (lf 110511187370117)) (node (lf 1062952877965025420) (lf 1008905281906409524) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15906480325) (lf 9150539907251877609496) (lf 15906480325) (lf 15906480325)) (node (lf 68726792478765) (lf 1080981569856520236) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10671546503) (lf 3391845) (lf 130855037943876) (lf 10671546503)) (node (lf 8120639541) (lf 1135023663659057236) (lf 8120639541) (lf 8120639541)) (node (lf 1549291054145634328) (lf 7084360458003596869660) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2007267) (lf 1080969476167958586) (lf 2007267) (lf 2007267))) (node (node (lf 8117414157133615939724) (lf 116557897359444) (lf 130852622024736) (lf 8117414157133615939724)) (node (lf 139101174472877) (lf 1144000076923781148) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918371161129118) (lf 1080956280149180446) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 114852675792889672658419772) (lf 139654084493438) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15235080355) (lf 878304192522305566) (lf 8707755012281399296048) (lf 15235080355)) (node (lf 811075) (lf 1035953268285292644) (lf 811075) (lf 811075)) (node (lf 13208364209916567371814) (lf 1080966176425066536) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 141304358969585) (lf 130851011411976) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 1204357) (lf 9482770504547611443392) (lf 6493947545257412608012) (lf 1204357)) (node (lf 57728185999369) (lf 1008913530189774888) (lf 9445732872617296904260) (lf 57728185999369)) (node (lf 12027736546106338197510) (lf 1080949682676662296) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500754985) (lf 1080987067146305576) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112711552868493) (lf 3391803) (lf 129752707727386) (lf 112711552868493)) (node (lf 1369129474381414440) (lf 1116994971498381370) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 22549364814) (lf 7822131141761518780444) (lf 22549364814) (lf 22549364814)) (node (lf 8855504637150434525356) (lf 8486340039101441851438) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 32437539397651) (lf 3473779) (lf 130857722298476) (lf 32437539397651)) (node (lf 105016045559963) (lf 1117015865977405536) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718605909) (lf 1008916278163537948) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712114357) (lf 9298185936127558189114) (lf 16712114357) (lf 16712114357))) (node (node (lf 999903581619609754) (lf 878296495538143256) (lf 8781713116566119088160) (lf 999903581619609754)) (node (lf 8523341855) (lf 783720902826508332) (lf 8523341855) (lf 8523341855)) (node (lf 794657) (lf 8412553054010376405022) (lf 794657) (lf 794657)) (node (lf 139104127525053) (lf 9298185957018279116896) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630585349) (lf 3326221) (lf 96766418878476) (lf 4630585349)) (node (lf 8560118009301034123400) (lf 963864887586111532) (lf 8781713150650979549278) (lf 8560118009301034123400)) (node (lf 110514207752328) (lf 8486258962213521129496) (lf 110514207752328) (lf 110514207752328)) (node (lf 136904835899593) (lf 1080959579623637036) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1204243) (lf 3162439) (lf 1605700) (lf 1204243)) (node (lf 106114751733905) (lf 1116998270033264704) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832804051) (lf 8486258964412544385052) (lf 14832804051) (lf 14832804051)) (node (lf 140203773452463) (lf 7084387492795500675124) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 51131384569883) (lf 3539325) (lf 122056126218266) (lf 51131384569883)) (node (lf 68723570860077) (lf 1135033563021803622) (lf 68723570860077) (lf 68723570860077)) (node (lf 9298167940976811344076) (lf 9150548916650155622428) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 136905574121656) (lf 1080987068756918336) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10625756967207516209176) (lf 1135014318682636312) (lf 120959433146436) (lf 10625756967207516209176)) (node (lf 96716463925156082222497824) (lf 954865385248292922) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15772459235) (lf 9298167906335885885470) (lf 15772459235) (lf 15772459235)) (node (lf 141304358887647) (lf 1135039062928752742) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13356032135) (lf 3490079) (lf 8117414146134136815628) (lf 13356032135)) (node (lf 59927477755949) (lf 878307492130979886) (lf 59927477755949) (lf 59927477755949)) (node (lf 1679499) (lf 8264979098121896673304) (lf 1679499) (lf 1679499)) (node (lf 893035) (lf 1080969475228434476) (lf 893035) (lf 893035))) (node (node (lf 954862087250788484) (lf 3178845) (lf 107764756545596) (lf 954862087250788484)) (node (lf 1396149973103722518) (lf 136352865214584) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 999917328870719638) (lf 9371720694350722990108) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303419314353) (lf 8486511179185817124916) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 121506572230797) (lf 94567664803884) (lf 8707854079378573721626) (lf 121506572230797)) (node (lf 106115557187741) (lf 756690508969213980) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202833862863) (lf 9298194926834138529820) (lf 140202833862863) (lf 140202833862863)) (node (lf 16846250171) (lf 1117015866312949856) (lf 16846250171) (lf 16846250171))) (node (node (lf 123705863905425) (lf 1008913529384468508) (lf 129757942218856) (lf 123705863905425)) (node (lf 141300197695665) (lf 131955623592020) (lf 141300197695665) (lf 141300197695665)) (node (lf 134706081112293) (lf 6862972514117985091624) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023611969) (lf 127552476479496) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 110512261243017) (lf 3211569) (lf 8781650055176219508748) (lf 110512261243017)) (node (lf 7449485359) (lf 131954483036212) (lf 7449485359) (lf 7449485359)) (node (lf 15906480269) (lf 8412724187497681911832) (lf 15906480269) (lf 15906480269)) (node (lf 1639378441399517228) (lf 9298167914032467279916) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1253401) (lf 3408231) (lf 127556637229126) (lf 1253401)) (node (lf 3825541145) (lf 1008923977362178134) (lf 3825541145) (lf 3825541145)) (node (lf 6241869907) (lf 8486313007608072929308) (lf 6241869907) (lf 6241869907)) (node (lf 1859795) (lf 131954818629690) (lf 1859795) (lf 1859795))) (node (node (lf 52229017165851) (lf 123154967126112) (lf 8781442900588476366880) (lf 52229017165851)) (node (lf 139100905906333) (lf 963857191340261406) (lf 139100905906333) (lf 139100905906333)) (node (lf 6510338141) (lf 8264916051025648255006) (lf 6510338141) (lf 6510338141)) (node (lf 114852675792886373586534460) (lf 8412724220483030745172) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6912548903) (lf 963857191004717086) (lf 8707854091473201627184) (lf 6912548903)) (node (lf 1859779) (lf 1135033559599251558) (lf 1859779) (lf 1859779)) (node (lf 128108608643271) (lf 8265006128515753967656) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304358904001) (lf 9445795890026731372552) (lf 141304358904001) (lf 141304358904001)))))) (node (node (node (node (node (lf 286725) (lf 141304224686305) (lf 103363488743436) (lf 286725)) (node (lf 15503532199) (lf 131954482855966) (lf 8707746011679214305340) (lf 15503532199)) (node (lf 1459221259480481796) (lf 1144050654458658936) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131407143526599) (lf 1035937876733116456) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7379454317793767399558) (lf 3424565) (lf 8781713105571002810380) (lf 7379454317793767399558)) (node (lf 130853696299174) (lf 864793392365174842) (lf 130853696299174) (lf 130853696299174)) (node (lf 909391) (lf 8486529178191163850776) (lf 909391) (lf 909391)) (node (lf 132507057873069) (lf 1117024660526923820) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10330428900450345598984) (lf 3195245) (lf 127558113624156) (lf 10330428900450345598984)) (node (lf 12416622745) (lf 1117010368419266646) (lf 12416622745) (lf 12416622745)) (node (lf 14967087323) (lf 7822257242551085383708) (lf 14967087323) (lf 14967087323)) (node (lf 8121131093) (lf 9150539925943575281722) (lf 8121131093) (lf 8121131093))) (node (node (lf 10551960982613844549654) (lf 16107307147) (lf 8191237162221244547104) (lf 10551960982613844549654)) (node (lf 9298023808193998979228) (lf 774711504548495400) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510338081) (lf 1080959578684112926) (lf 6510338081) (lf 6510338081)) (node (lf 139105067180221) (lf 1117024663211278420) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1335431) (lf 3514795) (lf 8707556834106585333772) (lf 1335431)) (node (lf 97318121824393) (lf 131954482937896) (lf 8707863110767084290118) (lf 97318121824393)) (node (lf 127008023044231) (lf 6641539518842936737816) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108608659657) (lf 9298185926231953539112) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7527046286980775231620) (lf 3309885) (lf 103364830920736) (lf 7527046286980775231620)) (node (lf 97318524493969) (lf 109964250579008) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430150867) (lf 9150296715071022415900) (lf 14430150867) (lf 14430150867)) (node (lf 69826438324271) (lf 131954818531374) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 6862900449933387776138) (lf 3408249) (lf 6936696432321592819738) (lf 6862900449933387776138)) (node (lf 137451571470490) (lf 1035953267949748324) (lf 137451571470490) (lf 137451571470490)) (node (lf 68725718556701) (lf 1135017067730141212) (lf 68725718556701) (lf 68725718556701)) (node (lf 16443547829) (lf 1135039059975962682) (lf 16443547829) (lf 16443547829))) (node (node (lf 35736342749213) (lf 109964250251288) (lf 122057602613296) (lf 35736342749213)) (node (lf 12819325103) (lf 1026915282704957484) (lf 12819325103) (lf 12819325103)) (node (lf 141302345490593) (lf 1008916278297755678) (lf 141302345490593) (lf 141302345490593)) (node (lf 9335178535360133824700) (lf 1135039062526099552) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1155205) (lf 3195163) (lf 122055186694156) (lf 1155205)) (node (lf 1342130966160048162) (lf 1026927928967725100) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 647235) (lf 6862972505321892069400) (lf 647235) (lf 647235)) (node (lf 132506789159081) (lf 9150395803058917769260) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12147957907) (lf 3293515) (lf 1933420) (lf 12147957907)) (node (lf 8855301943827497320616) (lf 1144021520621748288) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16443416773) (lf 6641602571436743295004) (lf 16443416773) (lf 16443416773)) (node (lf 9372026984762097385646) (lf 1080966177230372916) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10478020867438799962124) (lf 3539327) (lf 7231916395095520575514) (lf 10478020867438799962124)) (node (lf 35738221912093) (lf 139654083993726) (lf 35738221912093) (lf 35738221912093)) (node (lf 9298167940976408625308) (lf 1080987066340999196) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8389615707) (lf 1135039060378615872) (lf 8389615707) (lf 8389615707))) (node (node (lf 123705863954585) (lf 774704907143184412) (lf 120959567364166) (lf 123705863954585)) (node (lf 106115691421857) (lf 109964048859200) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876069) (lf 1117024659587399710) (lf 1876069) (lf 1876069)) (node (lf 1153061709118554334) (lf 76974940848136) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 1188972293469052934) (lf 3326241) (lf 8117459182130410602508) (lf 1188972293469052934)) (node (lf 130304007577741) (lf 131953073414190) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794243) (lf 8265006119719660945432) (lf 1794243) (lf 1794243)) (node (lf 15906726115) (lf 1144024268058640428) (lf 15906726115) (lf 15906726115))) (node (node (lf 5838675991) (lf 3342685) (lf 129754989428796) (lf 5838675991)) (node (lf 1564823) (lf 1008922874092453972) (lf 1564823) (lf 1564823)) (node (lf 6510272537) (lf 7895990175650529263644) (lf 6510272537) (lf 6510272537)) (node (lf 1153054011597586608) (lf 1117024661063794740) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 103914654638221) (lf 107214464483380) (lf 9445777885523826507802) (lf 103914654638221)) (node (lf 103916399599773) (lf 954848892573876252) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202699579599) (lf 9372062967922403770396) (lf 140202699579599) (lf 140202699579599)) (node (lf 68727732019293) (lf 1117018065336205412) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8265006124671624773784) (lf 1116999920441557020) (lf 8191201142220318539824) (lf 8265006124671624773784)) (node (lf 9445602264933595545760) (lf 1144031962760986710) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1099008067021611234) (lf 8486313014205142695976) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 14167680482238421467200) (lf 8707556831907562078216) (lf 14167680482238421467200) (lf 14167680482238421467200))))) (node (node (node (node (lf 548871) (lf 141303956250817) (lf 122055186694156) (lf 548871)) (node (lf 15503581351) (lf 1144001176099864606) (lf 8707854098070271393852) (lf 15503581351)) (node (lf 7822338331541218279556) (lf 6641530511643681980440) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1071984270166999206) (lf 1144024267790204968) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1155085) (lf 3359031) (lf 96767358402586) (lf 1155085)) (node (lf 1450033) (lf 954870335869190202) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 9150620972045170425880) (lf 14966972615) (lf 14966972615)) (node (lf 132507057823949) (lf 6862999539014284247086) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10805780617) (lf 3211631) (lf 127558247841886) (lf 10805780617)) (node (lf 16711688377) (lf 1026943869671735392) (lf 16711688377) (lf 16711688377)) (node (lf 14967070931) (lf 1080966175619760156) (lf 14967070931) (lf 14967070931)) (node (lf 8389566517) (lf 8486511182484352008250) (lf 8389566517) (lf 8389566517))) (node (node (lf 122606352326807) (lf 138548129915004) (lf 8707854082677108604960) (lf 122606352326807)) (node (lf 4362592287) (lf 954855489643642920) (lf 4362592287) (lf 4362592287)) (node (lf 794717) (lf 8412526032412612132894) (lf 794717) (lf 794717)) (node (lf 141304224719037) (lf 8412724221582542372950) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597579) (lf 3227913) (lf 6493974566855176880140) (lf 1597579)) (node (lf 128105521225897) (lf 878300894926897196) (lf 9445795924111591833670) (lf 128105521225897)) (node (lf 8486466154191170060422) (lf 8412426949922274918424) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404841) (lf 9371981909726180720680) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 97317584773257) (lf 3440961) (lf 122056528871456) (lf 97317584773257)) (node (lf 132503030849681) (lf 1008913531800387648) (lf 132503030849681) (lf 132503030849681)) (node (lf 8043744303020015894674) (lf 6420223628153316507676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192090855) (lf 1080987067548958766) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 8043618172539877081226) (lf 3539321) (lf 8707583863400931000346) (lf 8043618172539877081226)) (node (lf 35738222026797) (lf 1117018061242564708) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839492374438441811996) (lf 1080980469271134236) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8658034793) (lf 1026930679088971840) (lf 8658034793) (lf 8658034793))) (node (node (lf 35736342732825) (lf 1026904287253135384) (lf 107764756545596) (lf 35736342732825)) (node (lf 17114325167) (lf 1144008873016803372) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564941984) (lf 9150539910550412492830) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023726687) (lf 9150621013826612281444) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1543577607) (lf 3375389) (lf 140746884644876) (lf 1543577607)) (node (lf 4094042157) (lf 1116999921515298860) (lf 4094042157) (lf 4094042157)) (node (lf 876611) (lf 8264952076524132401176) (lf 876611) (lf 876611)) (node (lf 8855486620552901755048) (lf 7896044227642150830124) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12147957893) (lf 3244369) (lf 107763951239216) (lf 12147957893)) (node (lf 1482805) (lf 125357748478052) (lf 1482805) (lf 1482805)) (node (lf 6376054855) (lf 7822194192156302082076) (lf 6376054855) (lf 6376054855)) (node (lf 132507192107185) (lf 8265006135112823734324) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10805813403) (lf 107212585435160) (lf 8560136011600552755226) (lf 10805813403)) (node (lf 68723570810925) (lf 1144050654123114616) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701855) (lf 8486529180390187106332) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114833147) (lf 131955624050772) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521223381137) (lf 878307490923020316) (lf 122060555403356) (lf 88521223381137)) (node (lf 141300197744801) (lf 126457260146790) (lf 141300197744801) (lf 141300197744801)) (node (lf 64328745918533) (lf 7822194198753371848744) (lf 64328745918533) (lf 64328745918533)) (node (lf 1148555359906676926) (lf 84671522357256) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 110511187370119) (lf 3457321) (lf 9445624755439914237964) (lf 110511187370119)) (node (lf 129754184654988) (lf 878304193998700596) (lf 129754184654988) (lf 129754184654988)) (node (lf 1925259) (lf 1144024266716463128) (lf 1925259) (lf 1925259)) (node (lf 1126030764565946594) (lf 9298113870836938735660) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 14429659287) (lf 3318163) (lf 122058944790596) (lf 14429659287)) (node (lf 4362543157) (lf 131955624009812) (lf 4362543157) (lf 4362543157)) (node (lf 8120868889) (lf 9150368772665060474908) (lf 8120868889) (lf 8120868889)) (node (lf 1007699) (lf 8265006138411358617658) (lf 1007699) (lf 1007699))) (node (node (lf 14832345229) (lf 107215269789760) (lf 120957017227296) (lf 14832345229)) (node (lf 106115557138589) (lf 131951865495580) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161194702) (lf 900812295054360606) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 68727329366109) (lf 1144040762612105318) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1335331) (lf 1144021518205829148) (lf 8781532981377116962864) (lf 1335331)) (node (lf 565315) (lf 1117015862554853472) (lf 565315) (lf 565315)) (node (lf 1099008067021611204) (lf 7822257249148155150376) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 141304359002353) (lf 120955406614536) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 9518817198302440767492) (lf 9482770506747171700928) (lf 140746884644876) (lf 9518817198302440767492)) (node (lf 26940786663433) (lf 954855489308098600) (lf 8191345268403510935620) (lf 26940786663433)) (node (lf 1630279) (lf 8264843990133075312664) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 8265105207707556298792) (lf 1908841) (lf 1908841))) (node (node (lf 1206988891270258692) (lf 3506487) (lf 120956614574106) (lf 1206988891270258692)) (node (lf 35737416605737) (lf 1026922978950807610) (lf 35737416605737) (lf 35737416605737)) (node (lf 22549364814) (lf 6641539521041959993372) (lf 22549364814) (lf 22549364814)) (node (lf 139104127590573) (lf 7822257252446690033710) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 828750302635278472) (lf 3482023) (lf 129757942218856) (lf 828750302635278472)) (node (lf 1531963) (lf 131956428505155) (lf 1531963) (lf 1531963)) (node (lf 16846119067) (lf 8265006121918684200988) (lf 16846119067) (lf 16846119067)) (node (lf 16980582645) (lf 8486529196882861523002) (lf 16980582645) (lf 16980582645))) (node (node (lf 855771900802187414) (lf 702645114081869848) (lf 8781650066171335786528) (lf 855771900802187414)) (node (lf 8523341883) (lf 131952670801960) (lf 8523341883) (lf 8523341883)) (node (lf 6510321697) (lf 7084387480700872769566) (lf 6510321697) (lf 6510321697)) (node (lf 139104664527069) (lf 1080990368768245846) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 7158066364012550996100) (lf 3244301) (lf 8560009903114404757516) (lf 7158066364012550996100)) (node (lf 1044936280432255142) (lf 109964250415148) (lf 9445777921807710224476) (lf 1044936280432255142)) (node (lf 128106595147913) (lf 6641584554839210524696) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803301) (lf 9372062974519473537064) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 96767761850508) (lf 3195205) (lf 140748226822176) (lf 96767761850508)) (node (lf 106114751766673) (lf 131954281373760) (lf 106114751766673) (lf 106114751766673)) (node (lf 7852433477) (lf 7822176177757792567324) (lf 7852433477) (lf 7852433477)) (node (lf 132507192058031) (lf 9298194936729743179822) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 51129505521691) (lf 3391869) (lf 107762474844186) (lf 51129505521691)) (node (lf 33539064504349) (lf 1144039659006836836) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218701) (lf 8265105201110486532124) (lf 139103322218701) (lf 139103322218701)) (node (lf 140754200461544) (lf 8265096213702441074752) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 10625756950164884652056) (lf 131954482806808) (lf 129754989428796) (lf 10625756950164884652056)) (node (lf 70922862567473) (lf 131953073455150) (lf 70922862567473) (lf 70922862567473)) (node (lf 6913040483) (lf 8486511167091189219358) (lf 6913040483) (lf 6913040483)) (node (lf 14093884496544365527102) (lf 9298276031209849946212) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11208302727) (lf 3359007) (lf 8191147079233580695564) (lf 11208302727)) (node (lf 7315365933) (lf 1144021519279570988) (lf 7315365933) (lf 7315365933)) (node (lf 1679555) (lf 9297969744653746339864) (lf 1679555) (lf 1679555)) (node (lf 1925227) (lf 9150422824656682041388) (lf 1925227) (lf 1925227))) (node (node (lf 810733705035399300) (lf 3490133) (lf 129754184122416) (lf 810733705035399300)) (node (lf 12685090997) (lf 16107765827) (lf 12685090997) (lf 12685090997)) (node (lf 122060220809366) (lf 1080958479038251036) (lf 122060220809366) (lf 122060220809366)) (node (lf 141303419347177) (lf 1144024268595511348) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12684861595) (lf 107212988088350) (lf 8191246166121964421146) (lf 12684861595)) (node (lf 95509714830349899919622172) (lf 109961364504600) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123710025195679) (lf 9371972895929856196636) (lf 123710025195679) (lf 123710025195679)) (node (lf 17114816747) (lf 1117010368754810966) (lf 17114816747) (lf 17114816747))) (node (node (lf 123705863938193) (lf 954870333855924252) (lf 129757271130206) (lf 123705863938193)) (node (lf 141300197728433) (lf 139651399680126) (lf 141300197728433) (lf 141300197728433)) (node (lf 130307766132963) (lf 1080958479843557416) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023841345) (lf 108860778528776) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 92919001391241) (lf 3309867) (lf 8781641047976964751372) (lf 92919001391241)) (node (lf 1433647) (lf 1008913530995081268) (lf 1433647) (lf 1433647)) (node (lf 13758931085) (lf 8265105198911463276568) (lf 13758931085) (lf 13758931085)) (node (lf 68726792429613) (lf 9371909854331165917228) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14429708439) (lf 3457381) (lf 140750642741316) (lf 14429708439)) (node (lf 4362543145) (lf 1135023667417153620) (lf 4362543145) (lf 4362543145)) (node (lf 1549304248956256280) (lf 7896017197248293535772) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2007251) (lf 9150449853951027707962) (lf 2007251) (lf 2007251))) (node (node (lf 1302559) (lf 116561319952468) (lf 8117360113933724549152) (lf 1302559)) (node (lf 139101174472861) (lf 756691608480841758) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918370892693662) (lf 9150341752166807830558) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 114852675792889672658288700) (lf 1144052857240010876) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15167963299) (lf 864777999202385950) (lf 8781541988576371720240) (lf 15167963299)) (node (lf 1614019) (lf 131956697333860) (lf 1614019) (lf 1614019)) (node (lf 13208337187768711561254) (lf 9150422822457658785832) (lf 13208337187768711561254) (lf 13208337187768711561254)) (node (lf 141304358969569) (lf 8117414143935113560072) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1335429) (lf 9482761497348356702400) (lf 6936669403027247153164) (lf 1335429)) (node (lf 10920724719606218145800) (lf 1026913083346157608) (lf 9445777908613570691140) (lf 10920724719606218145800)) (node (lf 127007486189767) (lf 9150287705672744402968) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500738601) (lf 9150593959243499175976) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 6346382602072256233604) (lf 3440955) (lf 130852219371546) (lf 6346382602072256233604)) (node (lf 97318524526761) (lf 1116999922454822970) (lf 97318524526761) (lf 97318524526761)) (node (lf 22549364814) (lf 7895918118056491204636) (lf 22549364814) (lf 22549364814)) (node (lf 9298240007368015970476) (lf 1080966176827719726) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 50031738724379) (lf 3506547) (lf 140753327095916) (lf 50031738724379)) (node (lf 138001394393243) (lf 1135030260728823904) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718605853) (lf 1026930676673052700) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549861) (lf 1080990366889197626) (lf 16980549861) (lf 16980549861))) (node (node (lf 999903581619609750) (lf 810731505138958360) (lf 103365904662576) (lf 999903581619609750)) (node (lf 12953575611) (lf 837764098355052588) (lf 12953575611) (lf 12953575611)) (node (lf 8657838113) (lf 8486340030305348829214) (lf 8657838113) (lf 8657838113)) (node (lf 9445872513900345131228) (lf 1080990369439334496) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630618117) (lf 3375385) (lf 103363488743436) (lf 4630618117)) (node (lf 1044936280432255112) (lf 963877534184423468) (lf 9445795942803289505896) (lf 1044936280432255112)) (node (lf 1044945627757707400) (lf 1080956279746527256) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835899561) (lf 6862999537914772619308) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1237139) (lf 3227975) (lf 1622086) (lf 1237139)) (node (lf 132504104607913) (lf 1116999922857476160) (lf 132504104607913) (lf 132504104607913)) (node (lf 14295916741) (lf 1080956280014962716) (lf 14295916741) (lf 14295916741)) (node (lf 9372026984762366017742) (lf 900822192135553076) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 33537319477261) (lf 3359103) (lf 129752707727386) (lf 33537319477261)) (node (lf 68723570860061) (lf 136355549110392) (lf 68723570860061) (lf 68723570860061)) (node (lf 8265136760400524181660) (lf 9298122869240100470812) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 140754200363192) (lf 9150593972437638709312) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 88521357631633) (lf 1144021517937393688) (lf 122058944790596) (lf 88521357631633)) (node (lf 96718788228421268288241712) (lf 1008908580776837178) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15369789603) (lf 9150611968144450551838) (lf 15369789603) (lf 15369789603)) (node (lf 141304358887615) (lf 9298276032309361573990) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1122313) (lf 3178785) (lf 8560136003903971360780) (lf 1122313)) (node (lf 59926672416781) (lf 109964250431534) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695939) (lf 8412553050711841521688) (lf 1695939) (lf 1695939)) (node (lf 7449960547) (lf 9371810775139363586092) (lf 7449960547) (lf 7449960547))) (node (node (lf 954862087519223940) (lf 3195229) (lf 108864268189756) (lf 954862087519223940)) (node (lf 1564857) (lf 138551888011388) (lf 1564857) (lf 1564857)) (node (lf 6510272597) (lf 6641611578635998052380) (lf 6510272597) (lf 6510272597)) (node (lf 1153054011731837160) (lf 1080987067951611956) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 121508719730843) (lf 107213927612460) (lf 8781641055673546145818) (lf 121508719730843)) (node (lf 139101174472891) (lf 774704907478728732) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025097375) (lf 1117024659453181980) (lf 123710025097375) (lf 123710025097375)) (node (lf 16846119099) (lf 1135030264822464608) (lf 16846119099) (lf 16846119099))) (node (node (lf 123708011454617) (lf 1026906486276390940) (lf 140753058660456) (lf 123708011454617)) (node (lf 141300197695649) (lf 1135023663994601556) (lf 141300197695649) (lf 141300197695649)) (node (lf 130307766132933) (lf 8264925063722461151272) (lf 130307766132933) (lf 130307766132933)) (node (lf 70926889590881) (lf 129751499767816) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 6198790635083801870468) (lf 3260721) (lf 9445732841830971326476) (lf 6198790635083801870468)) (node (lf 131403519221927) (lf 1116991672963498036) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062970472097415308) (lf 8486511163792654336024) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13429788191944845590572) (lf 9371954890327439704108) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1677910025) (lf 3457383) (lf 129755660517446) (lf 1677910025)) (node (lf 8120639529) (lf 1026938372113596502) (lf 8120639529) (lf 8120639529)) (node (lf 8255152219) (lf 1080962877084827676) (lf 8255152219) (lf 8255152219)) (node (lf 137455329886418) (lf 1117002671233892410) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 52229017165847) (lf 123158389719136) (lf 8117414157129253093408) (lf 52229017165847)) (node (lf 9298023808194401697964) (lf 1008893187614048286) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6510338141) (lf 1080958479172468766) (lf 6510338141) (lf 6510338141)) (node (lf 141304224768237) (lf 8486511196778003169364) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 6912598055) (lf 1008893187278503966) (lf 8560289146082511536176) (lf 6912598055)) (node (lf 1613893) (lf 136355549151352) (lf 1613893) (lf 1613893)) (node (lf 128108608643239) (lf 1080969474959999016) (lf 128108608643239) (lf 128108608643239)) (node (lf 141304358772929) (lf 84671790792716) (lf 141304358772929) (lf 141304358772929)))))) (node (node (node (node (node (lf 548869) (lf 141304224686273) (lf 107761535320076) (lf 548869)) (node (lf 11745419427) (lf 1116979578335592478) (lf 8707755018878469062716) (lf 11745419427)) (node (lf 11953940565910645915652) (lf 5829873772398985314328) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 127008828350631) (lf 131954818482216) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7379454317793767399556) (lf 3473717) (lf 9445795892225754628108) (lf 7379454317793767399556)) (node (lf 130854635831471) (lf 878307492936286266) (lf 130854635831471) (lf 130854635831471)) (node (lf 6375989319) (lf 1080989265095852056) (lf 6375989319) (lf 6375989319)) (node (lf 139104127639781) (lf 1135039059036438572) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10805780631) (lf 3244397) (lf 129757136912476) (lf 10805780631)) (node (lf 16711622837) (lf 1135024766928781398) (lf 16711622837) (lf 16711622837)) (node (lf 14832853203) (lf 8264979100320919928860) (lf 14832853203) (lf 14832853203)) (node (lf 8121131061) (lf 8265105217603160948794) (lf 8121131061) (lf 8121131061))) (node (node (lf 88521357615255) (lf 16107724944) (lf 8707745996286051516448) (lf 88521357615255)) (node (lf 1564735) (lf 783718703803252776) (lf 1564735) (lf 1564735)) (node (lf 8657838175) (lf 6862999530218191224862) (lf 8657838175) (lf 8657838175)) (node (lf 139105067049149) (lf 1135039061720793172) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1597575) (lf 3547567) (lf 8781343810401557757964) (lf 1597575)) (node (lf 128104984289447) (lf 1116985075893731368) (lf 8781650087062056714310) (lf 128104984289447)) (node (lf 8486466157489772093634) (lf 6862900447727854010392) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108608659625) (lf 1080990365681238056) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 88520417976457) (lf 3350935) (lf 107762877497376) (lf 88520417976457)) (node (lf 132503030849705) (lf 954870336271843392) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698586323) (lf 9297870667660967264284) (lf 14698586323) (lf 14698586323)) (node (lf 69826438291503) (lf 1144024268192858158) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8043492070650799079562) (lf 3424633) (lf 8117288053041151606810) (lf 8043492070650799079562)) (node (lf 137451705688218) (lf 131956697292900) (lf 137451705688218) (lf 137451705688218)) (node (lf 12839492374438441861204) (lf 1144024266984898588) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16443416757) (lf 1144046259230720058) (lf 16443416757) (lf 16443416757))) (node (node (lf 53328528793629) (lf 954870333587488792) (lf 129754184122416) (lf 53328528793629)) (node (lf 12819325087) (lf 131952939237420) (lf 12819325087) (lf 12819325087)) (node (lf 141302345474209) (lf 131954818400286) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445872510601273245884) (lf 1144046261780856928) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13221601413) (lf 3277083) (lf 127552744914956) (lf 13221601413)) (node (lf 1342130966965370924) (lf 131952939196460) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 745551) (lf 8264925054926368129048) (lf 745551) (lf 745551)) (node (lf 136904835670185) (lf 7084387488397454164012) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14295441555) (lf 3342667) (lf 1949806) (lf 14295441555)) (node (lf 8855234388183685070992) (lf 116561655914580) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1098999269653364932) (lf 6862963500321660567580) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372022478413690945710) (lf 9150422829054728552500) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10478164998020239958042) (lf 3277185) (lf 8117360110635189665818) (lf 10478164998020239958042)) (node (lf 68723839311917) (lf 139654084452478) (lf 68723839311917) (lf 68723839311917)) (node (lf 1826911) (lf 9150593952646429409308) (lf 1826911) (lf 1826911)) (node (lf 8389615675) (lf 1144046259633373248) (lf 8389615675) (lf 8389615675))) (node (node (lf 106113677910161) (lf 783712106397941788) (lf 122059079008326) (lf 106113677910161)) (node (lf 141300197744829) (lf 131954281414720) (lf 141300197744829) (lf 141300197744829)) (node (lf 59930430972003) (lf 1135039058096914462) (lf 59930430972003) (lf 59930430972003)) (node (lf 1153061709118554302) (lf 76974940848136) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1188972293469052932) (lf 3375401) (lf 8191246158425383026700) (lf 1188972293469052932)) (node (lf 130304812884109) (lf 131954482987054) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925315) (lf 963880281621315608) (lf 1925315) (lf 1925315)) (node (lf 16846266603) (lf 7896161321232462676012) (lf 16846266603) (lf 16846266603))) (node (node (lf 5838725143) (lf 3162463) (lf 130854501072956) (lf 5838725143)) (node (lf 1368215) (lf 1008922877850550356) (lf 1368215) (lf 1368215)) (node (lf 8120885273) (lf 8264925057125391384604) (lf 8120885273) (lf 8120885273)) (node (lf 1007733) (lf 1144046258828066868) (lf 1007733) (lf 1007733))) (node (node (lf 121506840682637) (lf 102264246198330) (lf 96767761055776) (lf 121506840682637)) (node (lf 139100906021037) (lf 963856091828633628) (lf 139100906021037) (lf 139100906021037)) (node (lf 122609976598687) (lf 9372080982320913285148) (lf 122609976598687) (lf 122609976598687)) (node (lf 70926889492573) (lf 1144039663100477540) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8265006124671624773776) (lf 1134992877333479452) (lf 8707709976285125509168) (lf 8265006124671624773776)) (node (lf 9445602264933595480224) (lf 1026943870007279712) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1062977070778040516) (lf 1080962877890134056) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 14167680482238421270592) (lf 96766150443016) (lf 14167680482238421270592) (lf 14167680482238421270592))))) (node (node (node (node (lf 286739) (lf 141303956119745) (lf 127552744914956) (lf 286739)) (node (lf 15503515783) (lf 1144021518340046878) (lf 8781641074365243818044) (lf 15503515783)) (node (lf 8412634141899923931268) (lf 6862891440528599253016) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1044962122311188646) (lf 8265096200508301541416) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 147336437276676) (lf 3408183) (lf 103364428267546) (lf 147336437276676)) (node (lf 26941189365801) (lf 963877535123947578) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040714439) (lf 9298194924635115274264) (lf 16040714439) (lf 16040714439)) (node (lf 132507057823917) (lf 8264952088618760306734) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12416458905) (lf 3244399) (lf 129757271130206) (lf 12416458905)) (node (lf 12416524441) (lf 1026943873429831776) (lf 12416524441) (lf 12416524441)) (node (lf 16846151899) (lf 9150422815860589019164) (lf 16846151899) (lf 16846151899)) (node (lf 7852564565) (lf 1080987068354265146) (lf 7852564565) (lf 7852564565))) (node (node (lf 122608365609119) (lf 138551552508028) (lf 8781641058972081029152) (lf 122608365609119)) (node (lf 8523358271) (lf 1008898685172187176) (lf 8523358271) (lf 8523358271)) (node (lf 8657838173) (lf 8486313008707584557086) (lf 8657838173) (lf 8657838173)) (node (lf 141304224653533) (lf 1080987070233313366) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1335443) (lf 3326217) (lf 6936696424625011425292) (lf 1335443)) (node (lf 128104984289417) (lf 837764098019508268) (lf 8781650099156684619868) (lf 128104984289417)) (node (lf 8486466157489704943750) (lf 8486213926217247342616) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915977) (lf 1117024660258488360) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 792721505079361672) (lf 3506497) (lf 127554087092256) (lf 792721505079361672)) (node (lf 106114751766697) (lf 1026926277485690944) (lf 106114751766697) (lf 106114751766697)) (node (lf 1744981) (lf 6641584557038233780252) (lf 1744981) (lf 1744981)) (node (lf 140203907735787) (lf 8486529190285791756334) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1286173) (lf 3187075) (lf 8781370839695903424538) (lf 1286173)) (node (lf 35738222026781) (lf 1117018065000661092) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218715) (lf 9150539909450900865052) (lf 139103322218715) (lf 139103322218715)) (node (lf 13872528070710125199416) (lf 131954818678848) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 53328528777241) (lf 1026927927625547800) (lf 108864268189756) (lf 53328528777241)) (node (lf 17114325151) (lf 109962840899630) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564941984) (lf 8265105202209998159902) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023595583) (lf 9298194966416557129828) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 2617319431) (lf 3391773) (lf 6936768482219049484300) (lf 2617319431)) (node (lf 3288702989) (lf 1135001673426501676) (lf 3288702989) (lf 3288702989)) (node (lf 876635) (lf 8412526029114077249560) (lf 876635) (lf 876635)) (node (lf 9150634525732254580904) (lf 8264979109117012951084) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14295441541) (lf 3260753) (lf 108863462883376) (lf 14295441541)) (node (lf 1387172460931514421) (lf 125357748936804) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 122609976631495) (lf 8264916049926136627228) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303419363561) (lf 1080969475765305396) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 88521223397517) (lf 85771571781660) (lf 8707709964190497603610) (lf 88521223397517)) (node (lf 68723570810909) (lf 1144050657881211000) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364418591) (lf 1080989265364287516) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980599019) (lf 1135023667752697940) (lf 16980599019) (lf 16980599019))) (node (node (lf 106113677893785) (lf 109961632899100) (lf 129757136912476) (lf 106113677893785)) (node (lf 106115557171377) (lf 16107765904) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134604257418583777378) (lf 8264916056523206393896) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 2105473) (lf 87970057289736) (lf 2105473) (lf 2105473)))) (node (node (node (lf 84122371432581) (lf 3522857) (lf 8191345237617185357836) (lf 84122371432581)) (node (lf 1062952877965025420) (lf 878307492533633076) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8634058124478226382986) (lf 7896161310237346398232) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1941613) (lf 9371900847131911159852) (lf 1941613) (lf 1941613))) (node (node (lf 10671546515) (lf 3514795) (lf 127556503011396) (lf 10671546515)) (node (lf 3825639465) (lf 1117009265149542484) (lf 3825639465) (lf 3825639465)) (node (lf 8120967193) (lf 9297942725255005323292) (lf 8120967193) (lf 8120967193)) (node (lf 1666398940121808978) (lf 8412580091001303466042) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 14832607389) (lf 13422952587) (lf 122056528871456) (lf 14832607389)) (node (lf 139101174472885) (lf 1116978479159509020) (lf 139101174472885) (lf 139101174472885)) (node (lf 8265145767599913156766) (lf 7822176178857304195102) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 68726792364093) (lf 136355549610104) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 319523) (lf 878296495940796446) (lf 8117459201921619902512) (lf 319523)) (node (lf 581699) (lf 1135030261064368224) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 8264979106917989695528) (lf 1892455) (lf 1892455)) (node (lf 141304359002337) (lf 122054918258696) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1106053) (lf 9482770506747171569856) (lf 5903651734897633214476) (lf 1106053)) (node (lf 57727112241161) (lf 954870334661230632) (lf 8560280149878373056580) (lf 57727112241161)) (node (lf 12027736550504854511682) (lf 8412417942723020161048) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66527500755045) (lf 8412724196293774934056) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 95117487743109) (lf 3522871) (lf 122056126218266) (lf 95117487743109)) (node (lf 1369121227842879528) (lf 1026927929907249210) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 22549364814) (lf 6862900449926877265948) (lf 22549364814) (lf 22549364814)) (node (lf 9298240007368016167116) (lf 8264979110216524578862) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1269787) (lf 3359091) (lf 130857453863016) (lf 1269787)) (node (lf 4094124059) (lf 131956429316192) (lf 4094124059) (lf 4094124059)) (node (lf 9224371956933029675162) (lf 1080969474154692636) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114405) (lf 1080989267377553466) (lf 16712114405) (lf 16712114405))) (node (node (lf 999887088878043286) (lf 878287699444989976) (lf 9445732852826087604256) (lf 999887088878043286)) (node (lf 4228243487) (lf 1116985076229275688) (lf 4228243487) (lf 4228243487)) (node (lf 70925010313249) (lf 7822257243650597011486) (lf 70925010313249) (lf 70925010313249)) (node (lf 139104664527037) (lf 1080989269927690336) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1089541) (lf 3260685) (lf 8707583855704349605900) (lf 1089541)) (node (lf 1044931881915957384) (lf 954857688331354156) (lf 8781713149551467921500) (lf 1044931881915957384)) (node (lf 128106595131529) (lf 6862945483724127797272) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388489) (lf 9372080988917983051816) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 96767761850504) (lf 3227973) (lf 1441840) (lf 96767761850504)) (node (lf 132504104607917) (lf 131954280783936) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544308438262509879364) (lf 8264898035527627112476) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140203907735759) (lf 1117024660661141550) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 33537051025421) (lf 3416479) (lf 108861986488346) (lf 33537051025421)) (node (lf 68723570860085) (lf 131956831969382) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218653) (lf 8412679153700431380508) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153058410180968632) (lf 8265105220901695832128) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10625756967207516225564) (lf 1116999920173121560) (lf 130854501072956) (lf 10625756967207516225564)) (node (lf 70922862567457) (lf 1135002773273673774) (lf 70922862567457) (lf 70922862567457)) (node (lf 7181475939) (lf 1080987066475216926) (lf 7181475939) (lf 7181475939)) (node (lf 141304358985967) (lf 9372063007504822370404) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13355786375) (lf 3408159) (lf 8707655913298387664908) (lf 13355786375)) (node (lf 7315234829) (lf 837765197531136046) (lf 7315234829) (lf 7315234829)) (node (lf 1794253) (lf 900822190256504856) (lf 1794253) (lf 1794253)) (node (lf 7449976939) (lf 9371783753541599313964) (lf 7449976939) (lf 7449976939))) (node (node (lf 954848893111255172) (lf 3227993) (lf 130853695766576) (lf 954848893111255172)) (node (lf 16443220149) (lf 16107765955) (lf 16443220149) (lf 16443220149)) (node (lf 118211594469526) (lf 9150359765465805717532) (lf 118211594469526) (lf 118211594469526)) (node (lf 132507057856689) (lf 8265096207105371308084) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14832345243) (lf 92368641548328) (lf 8191345245313766752282) (lf 14832345243)) (node (lf 106115557187765) (lf 131951597060120) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202833862871) (lf 1080990364875931676) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816731) (lf 1144031966519083094) (lf 17114816731) (lf 17114816731))) (node (node (lf 123708011454621) (lf 963877533110681628) (lf 130856782774366) (lf 123708011454621)) (node (lf 141300197728417) (lf 1008922874427998292) (lf 141300197728417) (lf 141300197728417)) (node (lf 128108474425541) (lf 9371720700947792756776) (lf 128108474425541) (lf 128108474425541)) (node (lf 70927023808609) (lf 120955406614536) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 110511187435657) (lf 3326251) (lf 9445723834631716569100) (lf 110511187435657)) (node (lf 3288719399) (lf 1026919680415924276) (lf 3288719399) (lf 3288719399)) (node (lf 15906611405) (lf 9150548914451132366872) (lf 15906611405) (lf 15906611405)) (node (lf 1639378441399517284) (lf 1080987067414741036) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 14429642887) (lf 3539301) (lf 120959567364166) (lf 14429642887)) (node (lf 4362543129) (lf 1144030866671910996) (lf 4362543129) (lf 4362543129)) (node (lf 1794139) (lf 8264952078723155656732) (lf 1794139) (lf 1794139)) (node (lf 2056419) (lf 9371810782835944980538) (lf 2056419) (lf 2056419))) (node (node (lf 18144022454295) (lf 117657408987222) (lf 8191147090228696973344) (lf 18144022454295)) (node (lf 139100905971885) (lf 774706006990356510) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371950412022486253726) (lf 7822194193255813709854) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 114852675792889672121417788) (lf 8265105231896812109908) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1368103) (lf 878307491057238046) (lf 8191345257408394657840) (lf 1368103)) (node (lf 1630403) (lf 1117018061578109028) (lf 1630403) (lf 1630403)) (node (lf 13208364209916567142438) (lf 9297996775047603634216) (lf 13208364209916567142438) (lf 13208364209916567142438)) (node (lf 141304358969537) (lf 8707709954294892953608) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 8117261023746805940236) (lf 1597573)) (node (lf 10920940896786848227366) (lf 1026927928699289640) (lf 9445795923012080205892) (lf 10920940896786848227366)) (node (lf 127008023060679) (lf 9297861658262689251352) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621361843598295080) (lf 9298167911833444024360) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 7526974222789667537028) (lf 3506491) (lf 140747824168986) (lf 7526974222789667537028)) (node (lf 106114751783085) (lf 1135009370007896122) (lf 106114751783085) (lf 106114751783085)) (node (lf 2752608) (lf 8264852999531353325596) (lf 2752608) (lf 2752608)) (node (lf 9298226494919463764140) (lf 9150422825756193669166) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10404368998033204142098) (lf 3539315) (lf 140753461313646) (lf 10404368998033204142098)) (node (lf 104466222637210) (lf 1135030264486920288) (lf 104466222637210) (lf 104466222637210)) (node (lf 68725987057749) (lf 1035937875927810076) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549845) (lf 9150620990736868098106) (lf 16980549845) (lf 16980549845))) (node (node (lf 999903581552459926) (lf 837753102903230488) (lf 107763951239216) (lf 999903581552459926)) (node (lf 12953575599) (lf 109962706681900) (lf 12953575599) (lf 12953575599)) (node (lf 8657838113) (lf 9150422816960100646942) (lf 8657838113) (lf 8657838113)) (node (lf 9445872513900345131196) (lf 9150621011627589025888) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9463472261) (lf 3408153) (lf 107761535320076) (lf 9463472261)) (node (lf 3959808045) (lf 1008900883859898412) (lf 3959808045) (lf 3959808045)) (node (lf 1044945627757707400) (lf 9150341748868272947224) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108474212521) (lf 7084360466799689891884) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1269907) (lf 3162443) (lf 1802332) (lf 1269907)) (node (lf 132503030800529) (lf 1135012668542779456) (lf 132503030800529) (lf 132503030800529)) (node (lf 134705007206597) (lf 9150341751067296202780) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372026984762366017710) (lf 7822257255745224917044) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 51129505521677) (lf 3383707) (lf 130852219371546) (lf 51129505521677)) (node (lf 35738221977645) (lf 136355549569144) (lf 35738221977645) (lf 35738221977645)) (node (lf 9298167940976811344028) (lf 9371909845535072895004) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056315) (lf 9298167925027583557696) (lf 2056315) (lf 2056315))) (node (node (lf 123705863954589) (lf 711654512359882780) (lf 129755526299716) (lf 123705863954589)) (node (lf 96718788228421268288241696) (lf 131953878761530) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15772475619) (lf 1080990365010149406) (lf 15772475619) (lf 15772475619)) (node (lf 141304358756543) (lf 1135043461646352504) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 22541666164741) (lf 3211553) (lf 8707709956493916209164) (lf 22541666164741)) (node (lf 59927477723149) (lf 1008913530592428078) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794255) (lf 8486340027006813945880) (lf 1794255) (lf 1794255)) (node (lf 8255299691) (lf 963880282963492908) (lf 8255299691) (lf 8255299691))) (node (node (lf 954862087519273092) (lf 3244381) (lf 120958896275516) (lf 954862087519273092)) (node (lf 1515687) (lf 138551888470140) (lf 1515687) (lf 1515687)) (node (lf 8120885333) (lf 6862972507520915324956) (lf 8120885333) (lf 8120885333)) (node (lf 1085498367919587504) (lf 9150593965840568942644) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805813389) (lf 95667176431662) (lf 9445723842328297963546) (lf 10805813389)) (node (lf 103916399665325) (lf 783712106733486108) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202833862815) (lf 1135039057962696732) (lf 140202833862815) (lf 140202833862815)) (node (lf 9372081034554964132026) (lf 1144037464077221984) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 123708011454609) (lf 1035913685531148316) (lf 130857722298476) (lf 123708011454609)) (node (lf 141300197630113) (lf 1144030863249358932) (lf 141300197630113) (lf 141300197630113)) (node (lf 134705812644037) (lf 1080959579355201576) (lf 134705812644037) (lf 134705812644037)) (node (lf 70926889590849) (lf 130851011411976) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 7379382255801213173892) (lf 3309873) (lf 8707908114877520871436) (lf 7379382255801213173892)) (node (lf 131404458762415) (lf 1116999922052169780) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695823) (lf 1080987066072563736) (lf 1695823) (lf 1695823)) (node (lf 1639378441399468076) (lf 8486529189186280128556) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 31338296188937) (lf 3539303) (lf 130855172161606) (lf 31338296188937)) (node (lf 8120639513) (lf 1026938375871692886) (lf 8120639513) (lf 8120639513)) (node (lf 6241869851) (lf 9150395794262824747036) (lf 6241869851) (lf 6241869851)) (node (lf 2007157) (lf 1144024268998164538) (lf 2007157) (lf 2007157))) (node (node (lf 52228882915351) (lf 125353990381668) (lf 8560136014899087638560) (lf 52228882915351)) (node (lf 9298023808194401697948) (lf 131951999713310) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010329693) (lf 9371720695450234617886) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224768221) (lf 9150593983432754987092) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 11342766243) (lf 1008913529518686238) (lf 8781650074967428808752) (lf 11342766243)) (node (lf 55531042021381) (lf 138554572406908) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407277777095) (lf 963880282695057448) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304224751857) (lf 87970325725196) (lf 141304224751857) (lf 141304224751857)))))))
set_option maxRecDepth 524288 in
private def p36102 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d84235936703424d8c1f483a321b21d8422d808926d204bc9ae8543098602d439c89890fa226429b4d36703420f9c2d9808902de02d44a75363a6ce4364186830b03424d8c9a88089016a26244a587d11322155c4bbc4e712ed4d8e9b1933ca5fb0e7c97e5367a69e0684044936726c14d76045808926ba406c09f9146a6cf20440d08089016a26129b2c11906314d8e9a781a1011602240cb855926c602d44bb896b0742203c0ca898901d6139c4a5536383424d3c044933b26c302d44b5535f81164d5617082dd03294cee045933aa69f0684044934f21b21f549aa92fb016a26429aad35526794d6e03a80aea69f1f3c9aa934f0342022c04480b5267a4bec0cb854713221d049ad838f0f66252c49e81ad05ee24fc4a788a902e60ca41de535b93221d0404581a1032e151c04480eb032a0e1c1d3896726b61ecc198894f128224dc44d831926bb04c409a9052a6b7022c0758195070e065c2a3899126861d043d9935991524d5e49f893ca6ab4d3c1d881a1011602240ba838d26aa1f3c05a9325260a05cc19480c90196258c4b982ed0e260b3c96a83bca6ab4d3c0d085b2a69f0684044934f26aa168405a90d9264a1f7c4c28989251e19044b75355a69e4d4e9a8933d8342022499e5351a1a6022c0bd908ca69f0684045808925f6065c2d080b521b21f544c84abb83362aea9a6c3110e6d4d2e17283e8a693075c1f3534783a60f9a9a2c08f0006047a9a1c08b01d603240ca8963074e0e844b3924112d522d649888b4a683020c059533f811202ca99ec0b512a54cee1d083e905c2065299cc11f266f4984418533587da4cae01e932b011d4cce3239296a66303d4997c4a509ad4cb61f680912657100c994c83b114e22e2993c089016922c645888b3127531ce0d0808b005a00ac00c802108c64c9c0cb8569075e0654639897b0366252a993c953035625ea992c9530352252a991c08900f202ca442c92911094c8649f889893732c740d989b894af0e241c58a56a63f080414082dd04694c761d58280a63714dc982c94f260a254a989c62d26254c66045931786c64b0a98ac96b13121f644c85313840a183a41fc83f059d4c4645583baa61f15dc2d7530d8baa1bf2985c311259d4c2631e8736a5370e4c08c82ff01c64a6a977c6f90f414bae1d686c0a5cb1c74972529586120e8c15e83e2968b4bac94a4b1396261f5c5a2529b83060b6c94d8858a5d74bac97752f993b21f744f3488b87524be2413c82711154c1e3a687c4a60b06944b548418a6e075c045808910814c0e15c826ca60324fc4914b4196821f7c55a52ff931a1f7c4b5486d922a21b297ec3e905be0a0297dc08b0abe065a97cc08b25ef1d6419352f581120adc13452f3a4ce0b3a978c6910f454bbe56187e31641249e4948926a5db1c743d052eb8fae1f6455552e98c6e1b92973c6b905094b6e04592daa5cb1a2c3cf52e3910624920cdc19b163a1f7c555419b8fba1f8c55f4197832e0b940cd5129862e44a2970c7210f414b7e41388b0a5bb4564838813123154b6e1ce831e91fb245447e52d98e2e4b5c16f8736922f1c6c1838736905320a448b86ee907f220c41f52d78b72183a96ac8ab110724dc44152d38eb21f22446c829111a0b6a968c8ad10d724a443548f9927e23e2967c7150e6d21061ba8172904b20944204b4d8eb21bf25a4cb49169a1f5455d52578eb2495a966c0892597469c12b903aa5931f845a452c791f224fc43352c584ae196c33d42878e9a1f1a142c28505c60a1a3d3c50b024d1e8e3d386f10f454b0e3a98324a58303b4513c4a509a9286638b8c76942b286451384e9142949961c583c10bdb0b6c93288a88bcf08242e0860c87d7179c37985ec87cf0fac16e83e6a57f0c4438c873aa57b0b741718238a5773d0c7df87d51f814ae60b184c10a794ade0b38047013d4ad639185e2a5671ff4958c3a30f914abe0af92aaa55b032c955c089008a027a480c115031e0ba21edc3db07960ba2411c82312014aa69409283254f241c952c921116d08ee184823b25470b8c1f152a188f201140b6809ea53f0c3439e529d98724a3c70e5253808e494a94dc929112110ae1fb842aa5330224023847501414a5e188873ca52b2d3458c87db15754a4e26a82e50f914a4637886f9098d184618780ed022908f61028610846f08dc16f823c98ef0c4439d4c7381d603a42b7846b006931c66388c7318ee1374640528f86261cf2946c3130e7531c66378c7509be31c2637c4e309d231ba945c20d251316e430652878e2e1cd2942c833126221ea438c92f10e14a0e1f685cb00761012410c091106a208445b8404a503172c33c527f906e49f648888e090eb208c43a527b8a1a1bf2439c93110e549e6288846ea4ef014403152758cc209ec12252738e2a1ce2938c22f010149be1878234a4db0c2c1f4526b926e246245dc92f117549a632d8678a4cf0b6c4409265927e223292dc3af0e9a496a931c10b05d149864978842a4bf242c4768838a4bb147c3858774a4b7157c3f787c8a4b30814174525787520c9a92ac3a90eb20c8a929c475081d494618581d902291aee35d924f841a184a7dccfb90c3238ba926c2050c19492e04c8272a49303b426a5247845a089c174524587120e2c74f524380b210ba920c2ed06560ef291fc5b50be5314e17682f718a5) (ReplayFast.packedGroup 6 0x16549c05391920a24c49a9538f921249f4295538d8af2127a9c5c44904ea0c5c12353878a0a1eec9c353898a0a4e1e2d08572a40f09341289206a70b164c24f53838b3e127a9c0c1410a551e9e04580bf0f4d4dfe22491c90cf62414498937d91964de29bdc03926a14de62cc849ea6ef04f4049537581264dc641d88a711a6127a9b7c167013d4db601c8090a6c7127c9b0c29b26bb4b2446853539196127a9a8c4492601211e4888846a69f1b4c3615345862e04829a1c7bb0ae54cf60218082a6771e043c686fca64b015c219842aa63717fc35e53159206242c49788ed108620e49a25301a602024292fc76f04be050c33d925f0125238e55f88e2a60b0f341ee82e8a603497c33d52ff8b1a166c8c452fb8bfe10c421552f98ec219ea969c1391a414b26476887ea3cb16642c0858d24614526014801b08f602928a2c2310222020a5a8c04908e213042064b4983f648fa561c595093d2afe476890a957711d40524575861e04522b8c57508be15c254dc6b70d5e11ba542c0f109a9281e1d492d293eb0d7c16c495390820da4235845b01120064014812f12a645144fa82d506fe0354445810f0626452455f8541150a43624fac9f5140e4514097884106d211ac22d8089150a15048a481e503ce04340594a8586d2428c2d38aba93eb281c8a2884121b247944fa8119157e222c5428a9f0fbe2a6a55fcb4916a22afc3e88ac2a3cb254c097801900521ce416b871901b92d463ec87df16a12d065a08b3c9577022486881392005281e5038abb0112400a55dd145027243420cdcabb03364b2458c5149a05a04e48ba4a07825e2104235845b011215042a184c3140e168c2d0855f21b202d48a44a0788b611ac0978543098615040ba808b032e169c86c88410e72281a505c2e105ba067a503c9f503924bfc4c449f593ea282c3ef8a06a3c7168c2a051498e724c528a2c08b2261450e04890cb9076229c4698498918f231c2284b4587da00f424b8403131b22d44654953825e0da4235845b011602244a991232286406c4c682530a82150c2bc85a3098245248a2848313d700f44e5c0911373125c4c8c83b114e234a4b5c30701a9256e1d3831e92a70224865813720052106235845b011221044a981df03a615044ad896b131a264409d8139209d2646829813723c526360458089168925ae4ad92db1082254c0e381d903a6077c4ec8995139625ac86c898d0fee13bc4f1498d937e2764235808b08c615cc4f5854d23ca0c5c8a4496b93ce1f3c96a936d061a257e1d183e292b721044a981df03a6076400c802907ae0f4486c895b25f2278c39c871901ad256e4ad884107ae436422d895303be11ac0e98541038e257c2c791a292bf022c4fe896b1521256e420895303a607644af4953908226344ad81d703ba072c4dc899112a52b763a3839302320c6444cc899127e21340a34991929e022c4af896712d70464898495f803200a4980495b931a2b7486c884108d6116c0458019005225ec97d87d3061a26444c2888b07464b9c4b383e312be4c142a0894f0a46451c11f896b12b6070c1b580d4a60b0dc411f895aa6030d5c06a482d924220b297dc9890fba25ea96ad2f913c549061868c738c821cf25a2d1432036050c8a349c5968a272c19d89c4968b0cf41a88a2e95bb21041eb92db011226344b38add067609a44ad4add87ae432a4dcd2db12ce022c0eb81cb129e254c19e8119228525de140820d0d7925ae4a9895f12ce046411f894f06e2256a420d16706d34d3c4b5898d10820da40d0837513720f9a420c84112d60da40d08add12ee26e64dc836903421fc44b1935295bb26e49a7846b08b64d8c4f349b992d64d3c4c6884112d60da40d0880912ef4cec4a9484192d60da49a781a1003200a49a8884112ee069c9ae898d12f6168429883e706de0372420d35112d60da49a788410342258c4c683750fe20f9a420c96b06d24d3c420898c92ef253c4b5c1a1264d258e23584630ae64dbc2b64369a69e06844b1836915ba26e249ed3011279252e498890486d331cc0d0836926be258c4bb8089016a0684045846b032e118c2b680f5032a0e9c1c3854712f625ac4c88967036206cc3a5894f12961ecc4a292df268525de3e792731689258e0d08089016a4d3c4c6896306d2022c0d081970ab24d7c639924121b220044c48977129549063e792732629258e639899106d2068404580eb032a0e9c4b3874b269e26341c381970a8e258c86c87b30b4224f49ae893f129e22a49a149638f9e4dcc98a436998e64d3c1b4896324824c6c55f5241a1b24d3c0d09241264e2642920c1a10fb24c9c992898926e626324b1c36921b231cc23584630ae64d444fe89f50fb628321b4cc7308d6118c1b4857326a50da60d0808926c24bec3e7934f0342022c04480b526a64cf4982898d0b420e340b983691002032c064832912ce26244b9896305f21c1492092d5059d4bee0d08089016a4c924dcc9b9157d31ce9a781a1011231cc97d80b5131a1fbc98d4add931a4dc456e4c738342022405a8c72a637068404480b5263616ca9b9c31324e54dc60448077015d4dbe04583a101ea06529b6c9d90fa627aa9b5c71926d3190c9a64c7398e625aa9b3c3a30ff60fa29a9c1a10116065c9a953638a824d729a7d34f0112068405a859b12f54d3e0d08089269e)) (q (ReplayFast.packedGroup 6 0x22cc43748539166214a447c929111d21de45388769097229c42548bf926222fa281c8ef0a05235647788d490a323bc42848f5922a23d2488c937123123ce49b893491db24dc479489b926e226a427c937109d215649f885491cf23b44a448a591da229246cc911128d0056490801491af248446b48bd924222f2449c92f1125231649788e68ddf247c37748c3923a1bba460c91b0ddd140e46c850288a3230c22848bf9182114244ac8c508a1224e45f845085b7225416d489191260b6a447c89105b5207e44782da802b207c00a53f1829e027c22b8126a647010c2074abb81122aea920c80d24814c2615f9322950b12ac54252d986224c2294ac62325b1490e3fd92948253022c094412581160492095c08b025504b6045812c885f0fdc217442787ee109a629c3f72485286617c8c52824f022c09344ad87f212b2051c0890145029604480a4813b022404e440d87ea1032216c3f7085910a61fb84288b870fec2e1440b87ea102a209c3f5082510461fa8410881f0fd420740a18112028204fc089013d18f631e8a18a4a70fd492953ef895e14f29f6c48f08dd4fae3d68fc0a2fb14248be53e98e5a2ff29f3c45308be14f2489c8ed12254f962eb85df0df94f8e1fa8441081d4f860b1810d03d520ce4988832a7ab04349ea53df87b24f62419c83327b94f6602993d8a7bb095c04853db8bde19329e9c0a727a54f6602a82e8a7ab4f5406b536f811202ac23c936ea56f11c404480ab256d4f5e46589311066095c04953d5804601f2963d2c7043d4f4e044847902ce00fc04f53cf80724f3a5a8c3f516a120be453882ea7a311c404492b6a79f432c0474087845e02160428017010d4f3638e879ea7971dbc29553c9820216440dd53c780a2407a935c2db0dde49ac44753c5861603528bec5070df944960078122904300f441048e391c619f2118c23105d1225e16d88b3112d21164988844a05f194c32885b90c254076892902f203a04d482d5125a24a04c409f914aa24b45f409c9124a78724c441953c187f211ba415c82b011d4efe5568ac50fae2af29ded3bd20de04ec81053bd826e050c8ab53bb8eae1f22942c76f0cf538de942829a9c6738cc70f87d71c6d4ee61378e86a76f010403e5127874e0c8a415c833126220ac80fc10100c1405e80b813d0266050480f5017a24e050c09d9016a24f40c409b9126a71f1124223876f271d4ed62cb852aa7671bf445b83fb08dd4ec61fc84d686a712041a953af894a1bf29d6caa508dd4eae2e2861ea71f4e3c33d491992321bba9d1d3a302454ea60228153274f02fc06e53a59022335242dc8ef10b54e8e0078248a73f0014124435582660d529c8c3f5086e2d429c3c03d0b9620829bac5910a514cc60808064a65705ec2c2810103690d4e1a990dca62b111c259849f0a524a8646e88caa4534e449404905920a24c446552258b2a04fc9ba4067807a4dc4048406580ce00040325213a4a20c2c8f1c2e507c1471e04492a0a0cf12fc25c88b690bb0fd442e487f898214ea42ec0490825210e1008282888b210c497885c86a70d4c222887e921714148f144458906111487c4865914e2192222c44508f212141a9876108fe141448590fc921322dc23748b9863e1d7a45bc66b0cd21bf2222c353088a21fe87e876f21ed20ee1d981b6888b0d4c43f883b11721d84222848320ce48943b492290b4e22dc285890902c6151425784c12656484a45bc761116d22e63b085050b4622de0b18540907721fc22b8471238e22dc1a987610906419c91292130ed200f404892291076229c45c85a7088a100c25781630a7d471e43f90fd238e12142388457116e0d4c23f8449088e1da480490ff220243a49a181750316424c09b9315250243ec367816316d9471e8e484850b46115c1a9876108fe1da487f910126861eec0de818d0ada4cbc29f487fa38e43f4242850510fe0d4c3b0847f12171da487f91010b424e1c3dd853b266215b243fd1c7121621fc87e490ba15204f4804487f86a61da4242847108b222dc23f84492152402487490ff22020ecc04987bb107223b4485887f25020a6487d8275273d4e862428483244d4e7e36786c2a737094433d5399806211ba9c9c0fb01ad4d0e2d293428f871f0c2b9537f8f761b0a9bbc5a3257311c495c53458ea60c82903c3fb0df9455618583e0a0d315fc2954fd5821a01fa484d067026e4552470c275048922de12d825920d10d5618b83549147229c41d43538892481c9bf90fd21ba19ec48588ed1072241c49088b7120624bc421848321f211141a990a90316424c451900901122384097813b21ee168c282847925424ae429e80a721d212bc7ea803b0805238624190f90316424c0ba84472689228e09b809286a7242c47688391212244447088a3120a24c442f848321f2121487f817508fe0ecc9c990f70a0a4ddc8048089273204bc0999093032202fc022939b0256440418a859f06a606e416680fb01a94e661d989051262217c0ba9398a7371eec282847902da168429e939b0ad9471e24191c690c32444430539d90f60a6246ec93111b94e6e25d84d6a733166c0db537f890a481c241847f0892111c9bf90ff21fa43e488090dd270e1eec33d90f7121224444709393215216942b98511212604ec2c6852aa727111c9c9539791964e562cd849ea727) (ReplayFast.packedGroup 6 0x1a72abac74d0f9141a627c9068aae71414248846eaae3121424c556f80a24fee9fd956daa5e2482ab5c89b10d155a609f952d2a691f361d787ccaacf164c24a55658caa1d8434e4903895a51f20f8c53d0a8a13dc3b08893120619ea0f7c1f103de557aa53c663294e11baab1c86d110d537ea6f93f6aabf087caaf85ceaac311a434d555f91da21a2aaec4690a79556e25e947caab301140b680a4aaaf1314a0645398dae011c13285dd0a71555627f94f6aaa7054c9fb55518b364fe480f554faa9e2644a9a554f8072553609f808eaa971204aa4c59b278e4fe641784968a73029420985390d414e7e43993c30cb6095c45f809109ee00149fc812a823b21cc9e1865b04ae22fc0498091023a4e7aaa3c14d03164fdaa3dc6a10d361d3ca3d4015802a20d2aa2c5dd24c5550e3c785a70a8255062348696aa7b4f0ca9e88cb092d54fe3338665097e12e437e553d80a220c441a88bb105a01842728418aa772afc33c553991262322a9bc0ab255d54d62ca8496aa67232424a482f905e234a93bd277083554c63c7853aaa5f22f4466552d9322023aa95d2a10a5954a632d95278cf254964828920aa4700e4a90c92113220242a8fc4ff117d49de30c9276aa3b095c82e551b87ee16f42dc8035085a10ac2468a84aa3316842a0490987ee2422a8bc60305d15456246842a8047008c04155138a220672a07c03b281d544633186c2a843011ca10550f8e4a0b62a86c2750d81542e337826aaa131d8434f528184a24a02a83c5b90df95416287850d29ad53c632d825129e1540e44b892caa0316f410381f4a9ff182436354fd83260c82a7dc19d05c203ac9ff54f991ba534aa10c0bf28424ea2a7bc65b117d53d62dc820903e9523621b948ca9e71eec35e54f19126240c33c54ef80064f1a484c48f121153b632d8251048953ae32d8244a9d304aca4e8126a9cf1b2c1f354e585e61cbaa71c5410a7a1c7c3a786fca9c31d641d487c6a9bf0e9c09554dd91e61dcaa6dc0a904ca0282a6cc5150a26535e2ec85e10df9535626e8418a9a712cc9ba54d1841217040fa54cf88662d42a66c04109824fcc06b80dd0e4a044416c54cb81ea1362118c2290461532638e85e4a503196c94054c78a02122e2458892a98b51fc04a54c39426187456d54c1897651f2255c4ab09ad52fe0ba8576a97b055ca5dc0bf025552e6237812b0eb60c82a5bc0c1099e12b2a5ac50508dd52ce0bd8501023d4fee24493faa96351f423754af928e15daa56c11127b122de45b9278a9270fdca4954ab80b60ba2a54c08b08ee198c364849124f2529e1fd945ea94b195c33c54a388ee1e542618542a943198c93cc08b24f1527e2a1812b293b0e9c9a240df81be1bf2a4dc30502295266a3f808ea86f1714a1b4937891e24da2bfc57f0a4d525e02280a4a92b00fc053809ea927198c9f6549188f602ac13280a2a8db1c6ca36548f8a8206249a2548d88e617749914087815a021aa45c4cd290552261848234a90f035439380d6a24f1d4c89354858b4e1502a41c4890be2105aa40c09128ff4ca4202547d8cce51ee33286fca7d71cb49f553ff81aa4ffc06b54798ec2149aa3bc4cd083151d68be86fd0cce11baa39c5dd27e551c61fa847308dd51be1098062a687198c24786c9268551b6183873881bf030425640d981be006c06c546ba78651a61278090a8cf11cc2ec85e1081245f42a1868708dd519628986fca8c716d40fd85f30e1e518647d88ed0b9d517e23b869727831e543c1917d27821bf2a1dc04328755176005841aa8b724d403e545988ee515e3c78696a8ab02b4a29c043021a50eaa28c0ab04ca4a62a27c831012951361d487590f994c362ed930c9183173c47a88c0a897114c230869aa89323f444854478cc61b3434d52638cc61b2434d41138226498aa16c4f92859228e451808ea88b11cc2f0869f0e3e104aa21c71f0f41510623986d70bba1a6aa1fc04704d62aeaa1ec26b013950ee219805700fd03ce3ae912681df0ba407780f3006950e623a92aea86f1d8433e543584d60292a19c7670cfd50c6011807e884f17fc213542f814e4abaa16c57b0a5149e62489278a8571034a14c7230bc9509e2e284af082550963b3867aa8474b04214542181ae507e392941d860a0b62a0dc475008e027aa0cc15f0139505e48888faa82b05349fb5413815a08bc164540985ee5022a08c03d281f12cc201540d897a1bf2a05c67b089e14aa637c14d18dd24662888918a81317b41df54078e2e188c2dc85e4a80b4b7c37754038f762062a00c04300ae10cc04053ff8e4e0b629fed26109fe048c0088892a7f717c420d53f9862a09229fbc0bf024d4f7e1e493dea7eb00e404753b7821a4eda9f9c4710092130420953cf807a100a9d0c43116a14e1e24793438bfe1b0298ac25d26d94bee083810f05d14a6e24784288c031804325514584f638ea637c0bf01ad25263008210928f1d641d48320927f00bc06a49378bfe10aa49ac22504560ba2498c471264524060758900925f163498a492989024f3a490c4810931247e1f69386923b068c94d491b8082451248cc49126851f0e24887c2922b13bc637440387da100a203c3ed080d10061f68400880b0fb4202441787de105a20dc3ef083523be30b8f6e88330fbc20c48b389024e82453c48f25f5228645988a090df))) (q (q (ReplayFast.packedGroup 6 0xb7403b81148b3b5804abf8e4e81e71c8438a86f10b3a03cc6c48ed103620ed41a28ee522f20ae47224d89ac0255fc72283391d8d03ce1a08335069603ccb00957f1ca903ce77a80f3140e36847a481a70a9a464a2cec7210e3a1bc437a87e30fae167419a834b05e636241f38d951dee03cc6d19249034e3ce42a591929b2b55d45039307070e0eb41d78ef31dde3a4c6ca86a30d62069c7789193225a07f4ac7817f289136266c48e5d140e3bcc15c8e469cbb3d1c15c8e5c9b13314cabf82c107463c9a2cec59d07ce314c16083a31dcd16767699575140e0ebc75d8d890232069c89645839a5216742c1919290bf0edc42f4d298e3e1c5437a8d471a52492426f8d349a271e643c5871d0e3e1e5439095f501d21c5406c84791a2602c283fc61d043e3fdeab182d09dd7167c72cd3712b35344e03b806f01ba02fc689918120be167cb078d1a9a2701dc72c8d13206e44b42cc81371a35344e1db8d13026604f48124e5980ee01d41f382c10ca656e488a40e98e421c7c29b80e901b1217e1da91788d6726e4047461187ee4fb2074c71d0f2a4fcc8df87150f321e2c38e87950e4257d429b85350a5e1bfc3b0871f0d66076c9f9885f01f615e437880e90aea16c421d844318a61234308938d1cb203b420f8559022a192c9fb82eb0646127c46888cd11a6239c41688650fce06e40dd839b1dd63fdc8a795df023205dc02792f31d753bae29b87210f2a1e646648cc5057209aa765c5b524d539662468761093e234446988e710ca1f9c0dc87a9297d37e6098959a884f123c2134c99826605ec64c40e98e2a1e643c5871d0f2a1c84afa85370a6a14bc38f86b303b6217c37880e90aea314c9c68d13236a04f40998df91cb2194c83f93a922c53966765833506963bac72c832305724ea405c538d876e46d2629c30b07c918ce07684d68aeb0b9416e811481d3076c38a87990f161c7438f87950e4257d429b85350a5e1acc2ba80e901ba011405846118c6615d43088c52a30f019441688cd093d217e0ed90b08d67076c03a807700de217c8c0938d11964f0c8c386b3206e04dc9d3912c8d6758448c08089015245e41f386e10dca0ed432786ad0d664eb28c3d323230e4604acd960d206e0ed40549178ac23194cadc919890bf01bc42f90e5027a04ccb0893a72049584603780a92869583e09893a7229d217e03b932300de076c07d857921ca0edc0dd885f27865836b0696011a25583605290492b3646fa9ccd3990255582e01f809e96cf2dbc5b284df16cd4fe69fc8060ac134cb497182d0ac0f2dbc2748b68ac0b11c42095603883654bc24c5601856a0f9aaffc4812bfb166c24b55fb8b12125aafcc645046d57de2388043082557d63ca878b23c157ce238840aabe3185c5e655ef8a621c7c3ce55ed8abe0ebc3e555eba17657a686185cb2189579e2ab87f90b61579616080b507ce16ccaf1c47902e20292a8ac4d72a2a1352067c2ff01c6223a063c0cf018e00d271ec07b0c8a1102664c34506960ce475d4cc59c7a38fc662832b199138fe71e832f066a38fa71eccc71c7a0d0472355d7abc63d4eaeb8f52abc73cc412b8255209d3cc67aa90569e5b094c8244df99e623cb430e8df8abc3058c260804901b9577e01d8060abbb00f404855db82d257663c9853eabaf09747aa55d5908e233aae9c6cb2aed57462ea917ca93300f4a4c55cf81e200d2ae6c46908be1b3cae5c5f90d813d6e302842e84bf097c8ce4f55a34e09648da4f53ab7e4122635c78b0e4614fa634c8f312811d461c5829303f21d42633cc671ea631a42718c6a9ea7139c2728f5a98cf3d4c63384ef1ea9499614981f924c9572602080450165571e2c095c589061272ae1c98d0801570610c8ff0ab7f097412d903ca9cb11a422b86cb0d2d4cb638394e49f23209c49d4f7f8c36355a78ec61b1e393de699089329eef00f49964efb80b210aa64bcca7192a0cdc64b4c719df6348408c8da6922b31c448a8f7709ca13847bf4f779ef213ac7c8491589da24542738f76ab7b189496b55bb881a17aaadcce071ec618747b755b78cae1214449534f8f764d3aa9cd539093556d64658498ab67120cad8d5ad2b5f232cad555ad89f2120c45f4545906a4f0c95288cb0806125c25785790a7f14fc22b8544ab57163424b554d807a5532a6dc03f29b556a6089945a87b3043402083c907a60f649ff93d9017a516aad3c47b2555569608882d501a9516e056945aab47196c12455a180a21062acfc58d0966125cacec98d0805566e01e808e8ea30bd43a855998cde09b2acbd2a10935536e23d94daab2b07ec30c82208d431f2c3e282dd0de21ce2323c64718ed1a6634c84590d41564e2888128ab23155c95986f924914b4601a820705d11d4611183c1a5a20f023a7c74f0ea211ba1ccc3990f61563e30b923eab1b09ec123558b886a015c49b558987ea11c4237558788f2059c29e55858c7a4afc20855839036206438a8c7690430fb441055818e960c62abfc39d064555f638585250ee955ee0eb836d07c955e63a087b0a5531c2c17b929386860b3a3f6c7ed075a1ae41434f6b8faa0e3c1df4f658de21bd42ab92929ec31ac43e54e09871a0efa702ca9b0f8d380e7b08e091c0a185c7014f619eca187430d8f609ecb3dac30c8f64a5074a0c95492a50892233424c55778cc6) (ReplayFast.packedGroup 6 0xbb41de88ad110a022c50e963d059e2cb43868b310ea61ffc19383a5058902be5218089224a02bc50e8295155e0f5c05a40af9486449404492cd155e0d6c1eb89dd2c6202bc03a89ad164e06bc4088b0ca59b0a445938a61050a1b3c98f5265a4ca2abc1df897f01124b3415a826ca59b499455783bf12fe022452192cd26060f5405a562f964e4cfe99f8a1ca607290c04495d72c5e0aa453052cd81120f7c1eb95d68c8f1c643235265a4ca290c1df897f2606287414a96492599592e2778b2cac9308fc5309647855a2c9a981d26526054cfe9848acca6074c0c521897f267e0a94b22c23f14c14c0e4bf8079159949961df897f18ef02249818b2690e31c3416743bf964e1f3c4bf80890db21b2c05a8285034229844388b2d18ee499454a83bf155e590e0ef81d9161a13bc4d643bf872219bc1df8b310d2258ba1dfc2f90e020cc43a383bf116322c43b95265965a25fc045888b25b60c7c19292c3102e0b9437c81db0b4a26b426a84e715f931de36c86cb050a29840d086d50cde1f3c19487911dce2cc4557870105f20e2c1df88ab11e61dcc3a38741152a222c59a48718db21b2c1428a6112fe022405a81a10daa19bc3e7846d08b620343f987ff155e2cd4598869f07161d04b2083292c8631dc9328a1d152a0a4c1b28870ac871bfc38d877314ee24ec17692df077d499618a8aaf034225fc39d95c518ee4a34175837f143a26b40de926501c62802b20c08904d158fe045831f064a0b74378873aa52f190c94b563d85fa29dcb1dc707059d58e618096378e420b62b1ac803061a49cab19c5370b6558c604496312055091e1a18a95048e2cc2b18d62b148558be11f8a42ac5b022c8528317211158ae12b9170ac531c5439a5627910a0b3ab12c08b2955588e3a38318ac430eb43e5561f8faa58763a087b2ac370e94193561989d213bc57480d11359449604492cd04da290a4a9c3a50d8521c64a989dc86cf06340c7945a848f022c1b392c2848721c493082470486113c89256178eea58564798924ac27150c203c5c5095e101ab08c7930a81583e04482b901692cf63a587b296272c4c59e4a598b8a52624e3ca5903a6271ab06c71b2b890f0617a83c1043d57d60de81d50ae55716183873aab1b0c1c38d82d8aaff0ddc2a155618f921af2a98c46d08b60224181826904e20b6415987250e421a5a579c35725b52b965798b1d0a4a2b92a5fc6d90f221a72a55c3a5063d51ae3cd869c95e751ac290852315e551ae4e9851f13cd27ee2a4854d13f5505e1fb83f90c6525ee4be897b0069108607b8421265d257e18687f712bd4fbe38c928ca7db083414453ad8f7e063c2b953a786e20f9a9ccc8cb12414e3609f809282b7056c052537184b2050c049535180fe191403e533792424bcea3588ca8f3302449e188cb2ae1013e3cc86fc809b01340274ef58f263bd2950c5410a7a11bc3cc87870976481a93fc153255549de330958c889b01442268920a4d7185c5cb520583ea00d28c3c057010141fe18b866127f9417e24285930ed6559c7a4d2a10a553cf631b83ea9e73119c01a4f35a90e131c06b45e7804a179c215484980ae10aa417c5b90c1511364178062889705840f54011889600442268123062e2124796c8750491061e0b282610139048e18b813b0245030e0618187024d3bde0a0883a9deb05841eb83849de349fc0494eef8afa5712773c3d707a61b8a772c4850906486276cc4572ac13b5e02184109da70bcc1684ed18726225a2fac1fb0b6a17d275dc3730f453a4e01d88cb1192233445a88bb105a49dc2024895890a126a423c08b0a2a0c749cc465f8cae197c46044518cc611dcab993bb08dd003e32d8255062e114444a884710ea048c00795a2814711ec13380a29cbb0ecc14d4e5984a2196c24d89050cf1393e01d84029c8f10dc99146598b6a172c32c9417247d391623b84690d06150a720c0510835368e3b086769b4309740484d95a2fa14ea6c4c12f27dd34a612e9350914714ac45188e49a27166c080918691bf237c9528400988f4cdc0474c41879e0b1242fc7910d31127628285a12a61016602c94aa868311d420643238b321272079c0a9087503a63cc871d0f2a1c84afa80f306821c7c0748d1302c60364872810703b2166419185052a8e166484d81371a2a33dc19f80668b3b093c0334583808e104a1a0c79501e6058c2c1901086471c8438f87150dea1354694832306823b7c76b84df1db1160e079871f0e4203640ec810701d257d43ca87990dea561c055850509aa166438f871521ca43541da83239e7a3cd426f8f3681e757d42cc80f2809f013c44640f381e61e5438e879906461c543cc871d0e3e1e5439095f501d203cc3c5859d0b061bfc42f8c412c023cf42768f3498831c543cc871d0e3e1e5439095f501d203cc3c5859d0dfe217c620816d1e59310673c84ed1cd1217e63d8c81189a311c632885f067e31fc15c8c40988f0bcc9a382a905760a346238c3903f241fa689d3f3237d167607d8323025e160c85881bb10c2233c24f4583876e42c2191c12f27e605b49028e5920bd03ce07495f50e421e5438f878b0f320364689853d0a0a142c87287210de2160c07983230b3a3b34b00957f1c820ce4760459d876e0ed41a291791dba0ae472043238de20d0419a834b0b3a3bb41918f2b05ca)) (q (ReplayFast.packedGroup 6 0xb2ab20c50b0c2158f64c684049e5b20e43308f2cac77161c24d563187720a62b17c39f051158663cd9340ac1f10144c69570abf713e42a855efa90e131aaf3c041017e3f54086814d015a020c06a830304694bae97586bcabaf0f240f355c58b72189c92655af8b4614f26c4d3cf1b12566a55dc04715751e9e0ab87a6aa8f10cc991549f8a12535aa3bc0512bbd4f8e2408e40a683142c0ae85428313054418d818902494cfe0c5851102a2049a98fc26701413f560208fd4a6330c4c39c4991aa6a26449c65271808610dc9385311807a567a971c03d0b36127c46593c3129622d404892e308094c26246846ea60753dc46552fd896650b2971c67525894b3606280348a5f14bc2375265895e3dda92dc4832bf5247e12e891ea40f0fe490351e788f205b405f850b293e554a892c03b2b3d43662238496a09f171472c501d846e2e5259ac7190e692cc62428b2d893220ce41988ca964f1b0435f83af0cd62c962af87c8961b01249f14afd8a22551a579c05114392ba629484832b2d2b369fa93c32b5d2abe021843308192a5605f812c94ef129426946c58386314a35fc6c508c21afa530d63b25c64cb252bc47b0149290e05f8124943b121ca3b4a018bd211cc2f249dd8f96281c1d18380935b1d044588f6a92ff1d1c3ba49778e220b3a454c08b0112222e80b901c907f0d1c1dfc6750ee50e96235846312c6070c2b942878e061874123c2fd0e5d0876236846312ee0a120d7c0f5033d02be4bf8247015e0e9450e40af835e02bc86441af835e087459682fd048e290c057897f08da116c41f94470d361a7c16082ad155e29843f187d9071607e45868b3524b6222c983828714022a542ab82dd065a2bf41df80e70b66207c3cd88832c6e58f241fc21d165a0bf412381af148602bc4bf8b2705820ab45578a610fbe1f8c3ec838b03f22cc45868b3524b6222c3a68a01152a57bc1968ae9077e579c26f8afc877f08745968247051a25fc0d081db077626b406788ac843b2c9c057946d14ee091c14681af148625fc04482bf05820ab450e8aaf14c20bd419f838b03f20efc598870d059e221c441886d115608741dd805d034202c21dfc0af0e2a1cd43208acc848f06bc057897f08da116c04480190042091c34d869f077e2cb494b871526e61cd43209340877f0efc53b845b08da06bc123869b148602bc4bf93272c862abc19f883f161a1f8c86c8acd052a4c2450e483f83420bcc38380890392076c0598a01135a01743a8c0e3107e04121dfc1af08da116c123869f148602bc4bf808928da2cb41df8aaf264e1d4458681db016626b427384ed159a2bf457480790a6228742d482950aae43643ec8b348ea302bca36961916590efe057946d165a06bc236845b048e1a7c4bf836f2c860f9a123c3bf165a091c55781af148602bc4bf875115e62a54b2192fd2c891d461df8b2d048e2abc057897f0ea22984b2192fc8ea302240d78a432bae091c557897f0ea20dd499380190052076406a4751848e2abc89281af14860a3c50e830914ee0224aeb8329077e2cb4057897f01161d441ad839d064e0fa439f81df13b91d460d78a43047e2a521dfc247155e06bc52180af12fe0224b1a830d28da210439c86f12bae1d44530828f077d1d4604592fd073e074c1938382848f06bc52180af048e2cb48928295077f287494b8b26848f06bc52182470fb22c9c59a888b25ce591454a4247835e290c057897f21b20a54b1741af877e06bc05783bf0ea22cb44548aaf14ae2cc43ef90d90e02091c4bf846d08b619bc34b8b2514c20a4c99f4b25850a4b9c3518b35071e1d04abc8c690ee5295e1df808904da1a445934751877e02bc00c802928da59043a8937306f603523a8c8a9155e02bca368a7705da091c1df897f011602245988b25252e287413687510e6a4a3c39e86f10e3226b4b0782df05ba2ba40d0832705024aa452b8a6111060a4c9884751943a022400c80210c2a19043648285016a02cc53081a100ba020c3a881db0fc22c32592c3bf08da116c044869704d922a61df80af01122c944548b2d061a1ce438c8269003200a41b880dc91532c9453b8247077e25fc454837306b20dc45988a950e8e27740ef932693bb2774598870705e62c3463bc7dd0a461dd4b138938915302bc454897e964b02bc4bf946d06d62cb4454d6432c01091e1df80af12fe0ca41238aaf2c024d1c96d81df03b2277454a8b0d135a0cd453b946d2c95091e19483bf015e091c53b946d2a622cb44548a1c848f0cac12348a981120ca41378b270d222cc419887df152a4364b12829314c10efe454897e815f25fc1df8c77015d22a615c8b26835f022413640afa4ca2a541df808b0112290c05792db258658945578b3114c20d1c14881af209e095c8f341afa4ca2a5405792db155e290c04592c316620d1c4bf81af24ca2a5404580af064a1bc418f82dd05b102be9328a95077e25fc0579647259a499454a836113ba0ca43e7888b166a4c64598874112fe0efc057828d07aa2abc1c79303143a0bd41de88ab11e655f4574872711524d5cb0f85472af2298416286a70db62c94ae28b2d102e1c043ba8519159a16ac0e480ad140211042a7841f15f94c0e1d2897ea59b499454a897f077e02bc1ea8329035f06bc1d2c2bf164d06be1468aaf11162cd41c787cf14ee) (q (ReplayFast.packedGroup 6 0x9f613e9752a7ef05549fb5709a18e562cb8490bcaea709fc1745751ab1642f2b47d2730e721c642a1549d8f4e52f4a4e968eabd319bcaf4574f8db65d22ba6c3d528d95d2e400946cae930f5416257018b3627aa971d70125c64282ba3c49f0b32447a749ce9312415d16b5989132e872344ab8574191960c8a8eec5cb23b95cfe2ff84271df61af497584d50df21f22b9ec7672d895cee02b842cae730164268842eae6f195c33b573589f2149ab48d6912ae15cce2278526a7ab058c9ea4087821a021ab80c2572e025cc6864972f8b32019aa40c5c529015cb620f8914ae57112433d57298c06192ab93c05708712086af58820ae4b110c5e7571b886a015c7ea49378db6123c2ff89371df65c6c92349378db624dab91d46502595676ace8498a30f10d48c3570184ae5c02b90cafd21155c06b808f772e3f12cc85f571d8966437ab80c2572e0124de24785ff126e194477d805b0e660ba4b8dc27f0f7a1afab8cc6530ca216e42f557019eee12bc01e809110722afc2d397012e09513e18b81370486513a6c4d3c3116a3622b8bc20b25a15c5627f908aa76b1d9c9da5329807a14ec2a084af025e4ca2b89c50b02ba1502b47c1572d1d26364c68894aa4300f4a90547f8b8a51fab88c4af0b465c12b50c5852d41474eb8291d2ae1f0c5c121459d8b321672ae0d5c123b55c362418581049e27aab85c4830b0227aa9cbc09127864e5a8c0c13702624602aecc16f2bb15c262cd848113d55c1e1ce835d26895c160b1853e988f04c46239703826252cab80c76125895ace24296b28cbf1214b33465d8cba197a979d2f32ae15bfe18082e8adfb18b436f56fb84da2e7a91dc48324755be61359418adef030426356f5862e49dab59c6570d5154ce2c696b3090a54caa97d5c72a5e2872b79c90509292fd61f58bf48cfb096c33e56f1ab3e410ab77c76f027614aab61c4b30b1a0fb4ae388cb2d8656b2b76d5c72607140498156eb916a1002b74c8cd2b8d5b9e2c08beaadcb153c7b956e3840208d2b70c9050cfd19f63b7865b0cf9589eb13889cadbf0c54a5e444582ea1e9a090c1330242111441d56dd8cae122445f56db90220f9ab6cd2c92d755b5e2668ac891870e8c3e545038a06230ab6ac65725f14b1e27c94f681ff2d240fd80ff258d39062408e41092d518e0998121862e0482720c051090200ec46588c9119a3a4c45a88bb105a393c2028e4128c6018aad0c4b30b1a598aa3bc921119622d472788cd105a232445d84812b421384a3b56d3ad96232cb68c8b5281d4be6aac96bf04964be2b67c26b2ab14a9e953939b8cb64e6a9c9c153017e4e4a43cc27b10f15b361259558ad97163424f55198a0a5462b64c5ff085d5b1e12d876f2d8b195c33d540b84b61dbc0a0940aad87113c45a88dd080219c429356c18f821d7ab5fc47902da150ab5ec3b32d7709ec1268298a977054ca5d54618b6a51842f956b991fa24aab5bc5590b61244648888fb16915ad601d954aad6713fcadb56b189ce2c025dac27b17695abe1a18a60ad5b16548fb56ab82e209aab54c49926ba0a5ab53c16b013904260208109017a035ab52c5ef2d1139761268e5cad47055409556a1899a1542b4fc29505223772b4ec0eb05d103e608480bd01f120ee0bd883aad3723444899688801f13fc09d800ead33162497f5517895e100248dc4351236545c2154879849a21e2b4bc5ab1eb15a263309688907704cc41d569584b64a12934c25124d155fe27f9694a3cf4ea40a984790a165564abf91e6ad2b04d4294415b88f2056ab49c4ff2a6a5a46adb88c8ad1f142c2a1455182f614042a84879876604cc18b8299048621e2b46c89b103d5a2e05f815301ad5a2613d86a8ad0f054c521564188f25902b42c13d036d52f628594bcad070edc0db4a95952a05cab40c4ff027214aa1c2c3d3070959fe22b84690d3959f6b3e813702864572b3ed1510272483a722c4770d32391434f4323890a0c8a994c0952652100a796c03d026e0c5c7968094acf7094c8db567984c659de3cd8698a32f15f42c99196aceb10e4040567384c651aaa3ac47728e959c623b869708d214eab24c4532c913a4e24080511d2558f6b1e925aacdf120cb36c5011125122e27c866109150486280817b0241436686c852aacd745b409c9120acd316242cf9230accf00f48a1566589663ddaa32c51528c9598e2019661931a127ab2fc4832b3d597622b965b88d21a7a497d54d027e4f0c465892f2a6959662429310acaf53042a153178ea61c8498b87a70f410df622984610d3d05461be8151064d595637886f70bd1594e07a82e8aca311dc3cd8169121541fe3d68c00935b1f544d64e3f827641fa4eed30713b920fe384883e9993332471f564f890254d2aa1c4772a855086a108582a75b1214ab34a6185e62982091c4ff02452b960978ae4802716949d640118026004212fc25d04bd569602095a48a7311ec29c557b860255ea98fc47b263d1b161d086c4ac3f0e3cb0f41878156061a59ec395167917d630c85f49da71c1c7694f5b891e3d6aaedc5a72bb556061ca95809233062c48c4b498c322d22aacc4792ab158e61b79638ac9b20049b94341808e0d022c1c4750b05592e076932ea5b31c5c96c564988c21a72124c6610491591e2bc8540ac8b58f424c546b88ee51aab21c0ad07a6) (ReplayFast.packedGroup 6 0x3f3e7e781370286456a7e7d14f02724832796d181229e04f48964ed9aa2604aa720c25323692d56202840314b317142578e4492cf002450e48e1a5a2082c174487584a642e242fc483220512d616280c385be030a223c4770d3259fc52c8540853b1c3c258865c820f0374a0e80d681bf563406d40c385ba0a2a05dc4772946150c3c180de812b030c083829d012a59948824095a636030c083829d007a12d48718095215e04f40489499107220c49e185c510ea49844658e41021e426418b9701088e11249d14095a1c6010401e83fd015a04340b183d903c243949f081750456168c9ff910d017602fc84c81370a024ce404a44b581864c6c01e826302de0244a3f944a864708bc36b82632c850a761918f77096612d48559701053a1204884958b21ed12d67bb84b3007a024441888bb045e0104056810d230e01f487b804b090253544f543239eee12bc11793d521425c2414ec4852e01041e01e80c3020e3f6c0488835254a10142e293c311963ddc257931b07fa0234a07970b044e110c882910d21f611dc282848d049242bc058859b2e0225bcb2b8485294e445a124c50502c656ba122c13f02864292116c16107a607aa0f7c76b20d1043e23b94bd0f4e0e9cb3c8321268a199c34b4107820e4c6c36b80c3007a02447bb8839106a12cc43a882d03de3f5c80f93c72e02002c87b844908fe1214087910883df4c6c23b808d020e068405880c307fa5c2cb80847f090a12040f7843b21fe43e44b8896f0cc652d20f7c0c3020e5c04242970b263611dc01e8091106a4a9420285c51eee12bc04681a101621b5c1168fd91fbe14149c58663288e07bca498307062600a400c80da845b030cb80848508fe11242cd803d01224c6c36b8835254a10142e29679106e2184416883910ea040480f93310016084c116813d03760ec447082c8845b439c087c6630bfe54341224107a6361b5c06192e3007a023414680911eee20e441a84b5096621d441692a5080a171408390ab01623f3cb85822708ee59e485690a9214a1414246810f045a42cc33194a9294e1a5c961962d12cd08b679682492dbe4222083c0c3020e4c6a0f7c5ff091e1b0414e864a821f002c0308063020607ba083c03d012220d495284050b8a20b47bb84b307fa5c2c083843b021e3f5c87b8227890254f2087c4af0dae043c329822d1db2089c5e884ed16a9043e36b81632a8611dc42f810f26e65504b474107ae1600f40488835105a3ddc25990e11fae440c0838213045a01949c584eb221212144f54107a1c23ddc259970b22062bf484a848d1fae00f40488835254a10142e293c3119620b425786d7020e0c8cb96885f02c25c749c59109090a125c27595df00163cb29c5c48d0dae198c2ff938b25d65ce242fc6d701b2563442f946c8647192caeb85ff0b4a0c8ab96c03d01224f0c4658f77095e1b5c183873301b20c8c0b086630bfe5c743608275289d575e325972d0ca5041e57e9095091a3f5c01e8091106a4a9420285c52786232c4168f770dae03ec08781072bbe002c9c591090646217c796971c90bf098c42f538b8dae198c2ff827d0d814386b85803d012220d495284050b8a20b47bb84af0dae11dcb3c816321c208b476c822701b258dc34b890188d2150a113c22d044e084c0b180fb020e01947ec92471202168caeb4ed982c659e423b82b11db21a6429e963703b60362870c03d012220d495284050b8a1b5c0b195432cf25c2c41c88751eee12bcbb2810f2ec25d7c2bc81c50b4607744f587a721c2425c9c582c8aebf11dcbaf576582c61b5c01e8091106a4a9420285c52cf25c2c7bb84af01b256343258653083e17fc48a85790b4627acbb1c48522215d860b1954308ee043c0ed975face24f9c29e927308d611a432585fb28bd4f6e2e293daa7ab010405693d4aebb1dac29640c384a6030a52cc12f14b15d6e05f814d01a95c9e2e2963cacef0d8c06e5661886a10a2872c0ad21b3043402080852e4e01f2061c0c321b2430a061c0c321ca430ab2bc6cd092a121488b53dfacc21012872c04104964b8c1179657214a4394056810d0dae01f49ef82caacaf4b8c125822f218a1b5cb2190a08187430c06190d9a172092c97190c52cae526486c85c52ced595e1258131027e1b5c85f908b2cee1e6c23b96730bb653049a056478efa1bf2061d0b90186430aa25c79b08ee0624bac8469095e591cb314e418d9a55c488b41898f3611dc34f40c3818600f420292a5119a4c6ca4c90a104960622191d1090646442a0c4c1892eb642fc57e8eef2181062636b81612cee59cc3cd84770bb611a4b2b40c39c82171412592e301864c6cb3b90d881871714125931b0dae3b64b3b812f21425d6c1e980bf01860b2c0c492469c83390412585c526361b5ca25531ba5c64312720d2e31c825d7486cc03d011e4f0c465883724fa171412590c50dae1a643b08791217e43242c990d89c835d7cbae824b0b8a4b8c86286d70d321e4404680b1218e3f4485f90c92eb6198c2c98afd017e39040c490bd2aea4c6abafd75d011a02c42e2824b25c6431436b86990f220fb485f90c92eb619849d68afd119656b4860575d8b8a092c971967721895d6e8458139217d59de36b9676aeb31e6c72245038996140aa56c041010252b4042575785d209f4164975587461b0aba9c271058d))))) (q (q (q (ReplayFast.packedGroup 6 0x103a73ec45f28cd39d62a888949ce301449fc45fb8bf65d9a6bdc47b292d2c863a3877316133de418c4af98c3a5aba506c1f9051e087a3bdc3032c6d1dde91e91dd24391b9e3bb86e70ef527f6312928893f727ec5908af90a9e27f24fdc9fb1612152c5064a658a8e4792510ca4714420a3c5324d799af239c46bd854f1cf935e673a8d790a9235fa73ac54b0a9a39d27a2cf4525765e9c7a357cf9c8240f2bdbc0570866010ca1d808125825714b9d5677808659dabb2c4732ec95e7e021843300ae020abbac21921853d163d48f44a99b11c4a66548588ee5212ab5c3372ad55dbe17b976eac83022cb20569983425a628cbc595232d50860a99420a95f168ca57576b861a5dd2a6fc0bf29bd52de389976aa5431434a5b40f980a603e2255c0f52f6d03c607884aa8cb305bc95045cd8b9a1962a5cc08b2971519e1fa9466abcb077caf254e388d2538a938c4750112015c02180a924e259daac3c0ad24e14ae6285804909821e9c95c81c518dd52be2829586829f5e7c0c5814f0a22114ca579592af9b152c8d9491b80ae246a9a7c491269d565e27f95970a51508eaa38ed708a6508abe5c15301394ab623a92ac9a27086468955498baa5522be4c0472cd15f1e3029766af8b10c449b57c3914e005cb3453f989024fe2be0c6fb0bc95efe9758280af7b1af497593baaf770124b3457b9877246e2230c4610d2d532625781f09df71a2ca644a279df6289aa47c7a7291e52f2bdbc559144d50c600d9430af6b4e8c06d57b3821a05840f057b1a8da0352bd7d3c31b415eb635c83ad0f8d3d56177976c84bf097c7aa57ab804a0074040484384ba473a153c2a710853d1695d97a71e895ea61d58288af4f1f64bd34f458fa23d12bd3c7df1f855e8e72d8e870faa3a22823d7a3208d5e9681f97a38b964122b71c2a72dc55e8626091e6863b145418e5677aa8e10cc02b951b2851533602180bf02ae1304a669341acee4d02a42c78f29092ba62be84f915d15e7e0a79494af3b17142c1579b8b062aec34a8542a8f3160c34b84af28f15e66b3f8540af2f010c991840d0e4616ee2dd85e4af2b124436386c10f761b92bc9c251062a49dabc8c66708c2015c5579765094a10a2984c51101160fdc98453778a0a4ddabc7c2672bc55e36b2a8696a92f099ca4b578b891a5e2602b842b2b8a0202bc3c16b2555231e42588c6aba700e49e1971ca8071694a0155078a1a143c23484910f761b2cae9869b0d7a1e24a83575f87ee0fd421c8970a0cf419cbaf578591964f0c43b540b8b2a54d446588dd1296502abc1c39f05015e062d98bc8a853551ca148aae8b6f16dc338874311815dfe09c93f4ae1f09d4b87449d88ee1272bbec2090b82183ab3bc16f017e59dca5e53d589824f52bbdc15f2ef3029ca0d5777859e051c4288888aeeb203431a8736aee70c3438b880f0e715dc60ee8c5307ce0e7c2ba8077058d5abe3ef96aeaedf06a4704576d859e558c110576b85e20b42680c635250d24462da891099e759243614cc99ac235743eb8d44998b33146648d0119e20cb46794d01867e0ccc6805769a3ca2f845f684df17ad5d9e33285c2aecb535caa357618e5a4172bafc3f508e255cab9ec29507795ce62ad855308dd5cde23b878f2ba55cb60af80b6ae3b04e4047554f8902553a9d1c7190e7121de127938c9097212c43b93a2aadb55b49f1411da7864f74003811cae2755c4465914310e65c260029274add312449bf56df82be5242b53c66308ee55cab51c0a708f64abab47c4752a6d59c63478b94acd311cc2ee8431081d595e038806b00694d769ae849e8a8b00f4a4c8091025e1512b21c4730bba1a5ab16c5050a85577e2ca8e58abaf05ac55d55d1843211329cbc257272d56de01c9142ab5f095c4c8549f8152471a956c0a9086e08bc1a092ad0109503e2398431281d311e240949e905711dca4940098072311c0988009105555ae386897eaa9b099c52b55498bb651d28c0c0072b6d22f601c8b30907320e48c093f2906320c4aa6431d817e0c74b5147bf828222f2399c81d10321ccc3df82e8aa8316fc30655138b8a544aa9ec4f728e1545e2e29516aa77176cae855138cae549aa86c47307ea05bc3cd8b5109824fcca3394d588be150aa5ac7e911b2233a280c0450a0152a61309298a8bb1b64a2e54a78ec214b2a4fc0392a91522e3c79670a15311dc8544da38b8a368a9d6d3ad120a5cf2a3fc507293d48369068af2a8bb1e3c34c544b8db216caa07c5dd08154f1eb3f8542a76b02fcb51490f89fe04d49da490d8ece5cda45ec76f0a59122632b84890d5224344878873117a5174a75539f817e4e7a9c5c00114394ce60a9941aa663114c20652ef8b323e7a930d48b241b22f4b7451818b8a54ea4b3c0ed09b123ae2d88fa691d3094c8d64551920a5292280c2612d4d047e266817b0aa2140409988e911d6211445e8967023d457633094c69d071214241907a9cff417409990349ba339fc6e8861b1d05453e34e86990cca17a287dc13f2cd543e6098915ca1cb1bd497750e187be169c0f54a59807a4f0c45a808f080a100c0978a58a15f199c3e350a98f365c4a3c3c55909a9013e3c3804ea13304b4093835b06ca0b2a844c5952cd141a6ab582229c83095c7204245848a42ac09e90dea03f12ec06080d69ed33dbc7b4861b1c0d) (ReplayFast.packedGroup 6 0x116448043cb84723ecc0688305283a1c8438d872501920f2ca5e87771e2a3482682cccd1a0a0cec6984f158a7e077468d8653045e04525e1cf1517860ce45d54f1586a20cf45ce4777a38e0ad4aac43cba83a1c9438d823907960aec32990c287975074392871b04720f2c1e490c3248e194a1e5cf1501920314066941d0e4a1c6c11c8fb301a20c143bb83cb1cf339fc08a4e2b88a610aa3bbc4110d8a314c52183a31f420abc3298e7904ca340c6648e2b0eee34227d0c09d15de2d8a7becb032f9e332a78ac1dd060a3c5408a4f1b87420e8c1e5930e9e2b077473f83cb0b653a2e69387d11a4539e65278a431cf139fe49a94ac9cf3346c5b14e5597e22f842a78b7c9c6715dc2d84e2d8e7258d4407853e9a37346c73f90229a37346c8a6813d2255346e09b813122fd346668c8d250a3e346a681cd0322fe453409a920a9a07340c895813b231538ae66491649bef44ac81a917f1ba70c5c1298cc69a070504099915896073494681833b19952a7e6ae8f7f1979240e34e967f1205293e1d08b02938b27145278a9f0672279a68fccb30c36347a6e8c06d15b12fe6229845f17e7150c2d94ba5895a1d7c37e4b1987465bfa589c39f041a5bfa581ced903292bbe1d083c91486222a56cc1dd0229291603b9250942b4094099903691df32cc30e8d2285470434221423981a20c14a87958d2c72032411c80210056116c23580af0a8628541518a4509b222a415583c904224bea151ca1501a258e411c845b019211ac2a183052a1e2174057846d08c60b64378958d0c2a3ecc15e82bb05460abc3608ad9126a2bbc0ee83df088623bc3e38b13074a46e48f289c51f412bbe454894e95b30aec15e8615257a01ec6e84a1581a258e411c845b019211ac2a183052a1e02bc236846305b21bcc37a958d0c2a285415e82a324b25d549264a158192034452288a903ba285430e8b1915de2b6426e97ed160529164f1861d138108e618282d90de6032406696392b1a543c30a8fb301a22914b7f83db07462e94125823917e6183c30683f729a24b3421195b908220b04366809d2f9e3904bd28f1a97e713641608bf317f23c546a68fad1f5e3ec419c8cd38fa246e25fcd01717ed2fce5f991b917f218649354bf997f2187471587d11c5908e618282d90de65634a878615057a0aec11c8cd300f63d8c6e8c8ef17992e961828615174a0af4157823900f63982669c305047201ac30783f71ba12e9606480c50742049418282d90de60334b1c958d2a1e18545d2860f07ee334cadc84231ba353449664cd387ee0b0415b94d1259a108c5cf4ba58792136416082b7013a37446e98ba522d240f40989132974b335c30b8cd2948b033406483052a1e563406280d11f6658e416c86f3148a5f7c54b84d905820adc04e82e30de22e946fb8e331ba7395430b861d1ba539567458cd7067a3952719c2b71c6607741ef91b90b32373c30e8e789c670adc62988110a7e45a48d8903d027e5faa6fbcbf32f9e1b346fb86d918a537de07d81dd2e0a0f7c8dc87c71bee3df4719861d0c323ef27bed1b90c2a3df4396929d0fa638d27bec6191efa46c26fbcdf71e43356430c8cbe9bef185443a976097e72fcc19d8351196218746874bf397e60ce4660861d1ac52fce79086191bed2e9626c82b705822e940ee83df1ba22fcc78dd4c306a20ce478d4bf39ba213648dc97cf0d9a1f1c7db901717e53ede7db8fb50fa63e6280bc61b17212e9626c82b70582314c40886d90a7e3b6480b97cf17493b6676c8124a02f405ca61cd531a120cec6684a9784125ffa522c2e3148a0af492c893507ea0fdc30a843f159e23bc5684a458066009c522821105561362522c3f50066009c1fb8615041a182c52282c12cea10f4a618ace948b119c22a86971f720ad40528b3f2ea62a5c5228b332fe70cecbe757538c3a28927dcd2ab2ea53ece182839d2fe60b6226cc4d91f723ecabffc20f25995ff6292852317ad3df629285231ef9374e65d8dd306a238aa69fc4df12f127564eb89d509be2792654cca91a7e34d42a78d4a9a7f15342a58d3e9953327c64e854919515feebf7851f0a462d92bfcc03913955fde06280cd01a24b344bd8975282e5fd626e8978afe71bc419057f1afde2da428f8b64afdf2dc45ee852117dd59d610889490c1259d2bf6c41f09ad5fae6678cd90a3e3332bf4c30505d2080c0ff92cd819a4b32befc2032fbd5ea610097a8af6f1d2c9ab827b07315e2ebc597b6afcf1ae414157e58b1e1d9cb405393895e4e4a2a8c5512ae15f8e28283f508f202240b693f309825e6c29e96bf0b421d3c9e657e18e6a4a1c38a8696afbf07fc01a57dd866a25dabedc7550f89525e0b79758893b11dc282878f093a15042579496afb30fb424545d58daa1752a95c5952a5654d2b23d2e321b5557622c955ca9bb1c1c99685dba9ba24922eac5d528fa1e242ed86988bab1a6c34e85db0baa591abebd1a32eea3fb208fc487023d5f562628582afa716f40fa4f3f9dc20cac79f54cb8ab2532abe8c6fb0dee145a46fc4b311be14b27d5c0eb1c4f157c0cc44d989b2388c30b8e2689b3187430d8faa884b2a1401a842501ee13628b2d1b9062e45926bdc16b1af55e9e17182dd046552c61fa95052961525e0979334a7f3198c2489470a65704d499552bb88e62aba8eec04929ae)) (q (ReplayFast.packedGroup 6 0x1bcc0fa43db84a6513a1e5c1c307420662151c39f04165bfa11cc2a308aa116c1e58305047201b408a83c92fd20f2c06482a307b629142118239138a0c14036811507be51b41e4950f2dfe0164107843e938b01b40688305056e39047d78a6484730c1416c82a308b6115496683052a1e0f2c52280c904721c6c4e28e41055e0adca688aee938b03241ed80d10e4214fc38d82a308b6115496683052a1e108c1e589c5022a0f24bf496ff04122994325844294cb11f436b8442938b032418282a307960f6c06887210a7e1c6c22d8455259a543c211823900f653444e2864b0dae11f2211c0c508451dde319856e88470f2c11c84230862430a211cfb301920a8c22983cb148a293c22d845708b251c4238941b07b6108c3bb856f14ca0f7c3d1827123ca314a532c2a308ae0f2c22d877707b6114c7d980c9060a2914527856f08b251c4238941b14ca108c11c8115086e58e41388df72d32314a3bbc30509ae1bd416c43db8eee203c40882a308aa116c18283cb2a1e2b6403d823907b62a5c577c64b21851dde151830507960774a878fb301922b6403d8a45084608e42d9877727e611dc29a8aef04e25dc2577c2b715de4014a618b5d16e2359e33a901095df02548df964704a62d72151c2a3060a0344a87885d01922bbc11c89c49a37346c4f146018676333a151c0c92c72034418283cb1f66108c15182c1056e0af436d860115b21b4436b82d90de25634577811507921f1c6298d671a1e358cbf98cd69acf3c6c3ee87d71acd3c6e8dc84e91a09314e6838d492fe6333a300c30505b21bcc37a80d12c72563406280cd00da04348c38c530c660b8c30089d524091b163e88d4a8c03118c23589e31a36150c78d42a3860a0b6437a80d12a1e2174b1c958d019a03245778423079608e415183df07b6291408a807b00da27148c3864b0c662c4c10489d51f724b34236869685471b1418282d90dea0344a87885d2c7203340648aef08460f2c11c8a451efa0a8c7d88fcf079215d403d900f230e18cc30085b12c5a16ca807d21d012a420a7e7c42301925634b1c8f7d07960a8c7d886c5060a0b6437a80d12a1e217406280cd15de08e462996ff03ba043430094172fda49241d284432fbe192a300cca90ae241f404a921a85470c1416c86f101a2543c42e958d07960e8c58c87c718a60a8c92386009f63357c3e88d609efb0f2c522958d0192108c5b74f2d952e2c62569c0c5019a0a7c1cf8ad29a37274c27489d8978707645b7443f8c9610fa581c7dd23712bbe95582b5019a0292532cfb3018a03247d049c5a01e025487744239efa2714211812f0472299472081d90eee340a569c3052dfe5fa4b8b82c694cb0c14a878239138a346c06683df03b2108c1e58fb301a2346c09782a32c0a217423987a315a63f3c5818a6495a72f0c82e49c5884604bc7d980d1060a271416086db0d8a39045218aef15a607747d74ad3825e108c4e282c11c823ecc36d86c514862bbc06883051f5e271436d8c53074604bc21182c11c823ecc56986c514862bbc06680d1060a2b642d891870a0a0b64b1c86f517f218cc2bb4e41819a0272577cfb3138a0b0436d86d10dae108c3d18aef178646e482d91b520c25f3c9d64aef8f463f3c720967d178646e49d690de938b2b4c182950f138928567968a1495a7108c0978fb301a20c1415d877b045e2b64066853f013a2bbc92349c5938a563432549c588460f2c5898a45058d108e09783cb01a20c1415a82af056e108c0ee83c92a1e3ec44e2853f27e60a8c086963515a53ec61e483cb2836563408682a315a710ecb9496fe938b0c14a878fb304720f2c15b84230792070c1ef8ad3055e2714086946d1f624594812813b206e41c2812c305204640941745165879608e482e9037adfe40963258a970c06405e1fa843a9f63108c7d981c315a63ec47dbc1430272423a7d8c4231f66070c56990df026e4252569c12f1485108e0978fb315a6115c21180c50255108e569845908aa114c15b82af056a27141e58239060a3ec4681950f05b25634379864b152e5344bab92cd0846184a7d8cad308f211dc1384fafac6e14fa569c2b5025e034478a8f7d2556222c2a18465056a3c547be82b7055e2714097823901a20c1429f850515b2582c68d950f2b1a16c4569864a9efb04bc7d980c51f412b4e54b83da938b0c14b1b845b01a204bc4e2830507962b4ca98846d056e0a7c182950f0d2e3ee24e2c12f1f663c544e290b89e2b0c14b1b4ad388d6116c09781d900ee22a456c853c87970f2c78a82c115a53c564b783ca9c8b203448b4b03826e050c8ac43cb860a0f2c16c4a65a0ba482c8a6951d02722d721e5c3cb1c8a033415b82c10192027406282391f662994581905d2416293c521914d02722d8a581ca6507961c8438d87251c8a033415b82c10192027415e8fb30db61b5c32786c514862c0c4458f7c960746e40ee83c92dfe2a5c4bec59912f929961e587210e361c9472280cd056e0b04064809d018a1bc437a82bd1f662c0c57796ff1f42222c78a81dd03860f7c368864f0c061f1c54b86330ae24ef45328d7906722a4a7d0ca43149f070c5274f158472430a722c72501a21c6c39086f307960af415b82c104723ecc18280cd019252f43bb8e450a7e07744088c5305c63df468d86d10c9e184c8c381149203) (q (ReplayFast.packedGroup 6 0xf840e781d9101a2db21d2c3cd0c2a58341e68239074a185418282348847273c4e88034874b0f3421180c9074a08e4a0f88ef180601dc2ba46018c023c846a846018c0232e430b8cba8c03186c30e8d4c8aeb076405c43cd860a0f34390857510061ce22bac239079a180421180c9074a15d45e19305016a03443624bc384720f34300857501920e9406883e703b21b165b484e916c918060ee880907cd15d61d280c90472351c2ba87cf17860f9a2bac3a501920f3411c86010aea46aa300c6010d8a093466b46c581a210fc0ec85752c0118068dc8575900e35721e6d58d198603241d28b1901a20f346688d030d8a351a21fcd2316c90f36ac680d1163210fcb7f838707420e942ba842301920c143008cc3199a08e41e6810d05b209cc1f386ff10261b5411a853f19a233a46718c9b1a6634bc0be8cb499d3327c6a38cb702fa352a671c51f0b36462a668cd311a9213a46b143cd819203441d296ff060a045492883cd1ac932a62a38967195133366718ce709d233b4675880d28d9330e2ba80c9074a5bfc1d0843f163208e40ee8bb907ce1f3c4078ceb060a03441c3950f1abe330c6508d551a5635446fb817d19725e9c03d8d1c99870e1c6af87091aba328c6b0817d197a5e9c03a8b6c82fb07e417e824712464d5c446961d2af205f40bf827b224518062ba842301920e9421f8b1904723ecc66885c5198633bc666860117721a646748cd50cea3cc2300c0d11a0a33bc29f860119d2147c8298dd3228d33a6688823f19b133367d9843f074a108c064823916323344661824d19a203447d983a50846032411c8b19087e330c6828ce91e9613a46678bb919a9331e03a811499871714068919d1a123dec66c8ccd19b6331c6618cd70e8e1f448dc97b71266497478d4f7ba33a3e0434c8f7b1ef93e068ce825123693dee36a8f7a9efb0f9c8dc81d916e22dcc3e88b6e9a1346742e283050e3633a412891b50d32203439c4ce999aa2d7440681d907cd334606483a5087e3ecc182950f1a1233a411f8cd09ef7093c82e4cab99b2333466d8cc71986335c655870b0fa25edc49182469e9f18ecb064f4b9a1e358c19d8cd69e374e946674cef99be33bc19d8cc29bef1c143858d6288470e9411c80d108460f9c0ee81d9039e35965b2946d2c0d348e2748b6e93ab147c4ea8d038fba1f4c6b249d5942a48c2211c3a50192348c4ea8239019a50f41d280c91a46275411c808900d2108c06684552869275606895a72b1a01a4681941713a9348e18293050229180668386011a91347e68f8d2298072dac5b7861d16b515d606485748c1f18543078e0297730774b6d4a1596d22d642a68b7291df23bc68e45759f665bfc1d08a42874b5bfc1d08fb3025e290c06883a5047207741f38809025e15d4480845908ce0c1458c843f1022285404496ff2a1e4aac21181dd07ce203c4088dd100d25e9c6014575860a034411c8b19087e0e940ee83e71022202450a880f025e5bfc6fb950f1e2a2ee48da84790aea582c52280750ca656e48cc813322c53c5623d86969bef0c140688239163210fc1d281dd07ce20444048a151bee04bc044830505b2033437980a5013a07d422a8e55a59a01a405b4df78472542a50ac12f111624042a586c3142a543ca2c454b88a653521d2c12f2dfe0e8421f8b1904723ecc06883a507ce290c2a5888b0a7e55749f3878f100e1b0c50ac26f142a37dc12a8e551e2a451480d813d22453c56813813d225d395612a8133026e40b48a290389bef4674128914522a2460c0989060942b28548da454b874a152c1fb949b00ae340a5dccbb9236a050409d912c9a0702242114cd38b024bfa629cc530a4214947ae4c539e96148c7a74c05980a14842918f80980b3dec2928f9a977346d48c6813322b5152e1d28fb32dfe0e8478a823907ce10fc58c8c53060a0454182950f025e290c068853f19a602242a5807700d201d45dc86cf18092ee6b068d031c065df430783fb2599152e09792ab08a611645c086c312ce1b3c2a5843923662f4c19e8bb899a7543c2c14c53825e3c547d996ff0742290c11c83a507ce2c641828c532a1e334c09780d10a7e0c14ad382d92b1a01dc03a86f31026184c36a8e031a05334e182950f01a20c1416c958d0dea1bcc40986330c261b7c669807700ea193a669c571025e14fc5f28cd298a704bc0688f150a7e5bfc1d083a5163208e41828c53170202dc5f282d90dea136c669c54b2399314e09780b725553016ac68812980756e43298d0297cb04bcbfe97ee970746740a1813b20352bbe70785251c3d299619e8b0290bb4564396915e874b3ecc58c96ff074207641e68a6528da04340978a4301a22bbc1d28571282e2e0442e8b7917062f9497086f90e9e123426b4be597ba2f7e2748c0297072e0c19e8bbb09d22f025c1c5232372452c3ee8119178121765c0946d177a2fb45f8885d0ae6143c9708bef067a334a42ec0d1060a1234a87885d08762f225c0c45308ae15ca577c12f14862e048d98aef2b4e1e8c8f28bbd067a2fba5c0c54b24921bd437c87a117022ef45eb8b7d17de0464292833d22952e065bc854d180a13a45ef4b7996f22dee2748b808a9739542a58b830a922dea577d3bd2365299609780d1060a3eba4e2d1b90b0e46ca2a5c54b0a9a2f9221fc2392f05108e18282d9259a) (ReplayFast.packedGroup 6 0xdbc1b6820503ba03442ba8b69282e03344b9960d079a57dc0518b9909b2259c2d8805710220f1c01a96ff04122df25d8cb21174d13660ee85a10dca430c5b884d9083e10e25ccc30503fe0dbc1b6820501a215d45b49417019a25ccb069591079a152c48080a307aa0f0cb7f93d9152e4b4436386dd16f92e3611a8b7d89b2430a5b4c1ff040a07745b483a306da0f3418287fd07d251b449a8b1906de03442ba95f70a962df403b8b8985822dfeadc90c296fb0c149ec94ad08720fdc54b842e96d307fc16b8b6896e700fcaf1406f80de578c05a4b7187d21b9417182352b712da60ff836f06da08140ee80d10aea0f342a5890106ae0c141be80cd142a0e841e38e3316b314142d84b21849e4b2a50ac3fb2dfe4f640f9803492e75f7cb7f83c3046915d622d846b0a850f3610283bf83ba526a1bed17d174908160ff836d06de034429f40a383fe0dac1b680a301a25d62051c1ff06da0dac10283bf06fa028a1dfc03f14ad0df60ff836f06ae0dacb2e93b4814725cc18281ff06de0d5c1b6836b01462c6410283cd2cba0df41948b210aea2df45ac8a1516e22d845b58b5d16e62da43a383930e121f4c1df8c690f652df60ff836f06d6028c10283cd16b61a625bad1fd16db093c655457583fe0dbc1b580a3040a0f3434c857516b70b0405a457583fe0dbc1b580a3163225cc182837d2cba08141e68b210ae907d60fa92cc96430e84b29856d033115d60ff836f06ae0dac0518b19040a0f34194897316421a64722866f0aea2a2cb7f83c723c92a2e5458b7d07262ef2590c6990cde0c1436b86d507d20e1c1d08575016a51b48f28a8b96fa2fbc5f68bbd17e2046438087d1164125ce0ff836f06d6028c10283cd0d3220442d94601a5ba1804811813f225518065ad92dc879b0f140894205814607fca4d83c52dfd028e0ff836b06de1a641e686d721860f340ff836b06da0344bac835706de1a6416080a30dae39141e983d5040a59745b68777152e4ed42d9860116f62a2a1e6c3cd060a07fc0ec836f06d61a6417183e912e6081403b86d5101a2db43bb8a971c06430a5adc135027240d24b9cd7b01710f3610281ff06de0dac34c836d06ae0ca418283cd1c8a25cc0689759018a293c34c82e307c219bc5bd97d716b62e645c68b97171e2e245ba87050fba0e4c08c8b2096f72f94bf8497381a207fc1b7836b0d320c1417189730d9604341f44b65807a5682546c61b173125ce0ff836f06d61a6418282e306da08141f083cd1c8a25ccbac80a316da1ddc1ab80c5149e2a5c546860116ca2da46718b70951b2f945464b6d88b611b434f4a8d94862a2e8219139026259aa4ead18920de04c48ab49739dce1a623bbc45508ce1a7a1e6c1ff060a0dbc1b5869905c61b541f4810d019a07fc1b5820501a2214c1b7837d060a0b8c34c86d507d2070c1b697590c2a0f840fb866f0eee0fdc02d8603085610bc92080c505ae25cc34f846d08d2199ca3e92d11c0a133c8f283cd171e2e8c5d8828f21a125ce22d92d112e62fa45c78bed17de2e8c5f38bb10b6a1c0417e828f2abd25cebfd859923a5214e23984128eef07fc1b7836b0d320db41be830505c61b541f481c3040a033406897590d920f84062946d0876193c104820f12f647942ba87c70eae1be43bb457586fa2e04b2d8572879b2f94bf78b6513aa2da21d2c5712ed1081606680d103fe0dbc1b58699057a0db452b83cd040a084c1d89759074a214c114807b1c8a10448dd897323f215d4838497397a257c45e5485383fe0dbc1b58699057a57e40ff836f06d61a641d2836d2eb2295c15e83b10822084c8dd91a3208615d601e9469049e38da1e6c1d926b50e960ff836b06da0c141b7869905c60af41f083a500ea0f34bf843e183ba20441f443cd83fe0dbc1b583a500ea1a6415e82e3060a0f341f4881117c90f360ff836f03ba2f921d2c1ff06d60dbc34c82e3079a07740ec8be507490f3615e830507d21b5411b43a586de0db40ee97f08473354c695851f1a81080e22d84552fbd07fe11c8305074a0b8c1f081dd03b20f3406881ff04060334062958d0aea00d44bd898909d225ca2bac02d2fed0f361829637079a0c1411c83a505c60f840e781c303b207741f18fb301a214fc2ba880d1486214c5f28bbf067a452c08c8b7e90a70c1411c83a505c615d41f1880d060a08e41d282e307c207645ff45758aea214c1828239074a0b8c1f081d91f662f041828239074a0b8c1f081d903ba3ecc2748bbc90a715d41828239074a0b8c1f081dd079a0f8c3e781c303b22a2c292870b067a1b1449d885315192c261c99364951b06840a3811916f62df2545c30504720e9417183e103b207745f7857504720c141d282e307c207645ef4575860a08e41d282e307c207640688bdd060a08e41d282e307c2073c0ee80d10a7e07645eb83cd060a08e41d282e307c2073c0e18fb301a2148c2ba8dad1e0a046419e8a43229515d61e68523060a08e41d282e307c61f3c1f081c31f66034438085751612186c545833d233a08640868ff4951703445468a8b152e3c02584c1d9161115362a6839b2c392c263e785230e02091c49288f317761b1619e897e8aeb35bc6f6839302320cf43a38b0912fd0f361e68239074a0c1417183e103b2073c0ee80d1087f10fc5b443cd860a08e41d282e307c6)))) (q (q (ReplayFast.packedGroup 6 0x2945b14bb180f62b625cdcb8903fe0f540ee836b06da0c1408a8b99173629145d2cb9f16c52e6e0ff832906de0d5c1148b991c1637ac3fe87cf0e161d1c4bf893326424d5c5848b9b1c6a35d45d1d581167a045c2a383ca9737077426f8d6d1bfe15642d54b9983fe1ff440883c703ba03441b5836d06de0c1448085a1022a51ac0ff836f06da15d42a58901018a03340378725060a28548be8b990bc92e260ff80c5019a1ff440883c707aa0774068822900de1c941b5836f060a04545d3807700ea01a410e84d90ca228545bfc5e914021032324d4170c9108a6114880f28d908a60ff80c501a203340378f4f0e4a5dac1b5836d06de0c1429f822928da18f41ea83c70fee087450a8b5901462d8c7304b71946a0a8c71c4b63a086093c8d14b599af62aec2f54aefa1f2463a481c547256235e2327cba320850a8e1cf82a325a119261fa83fb08aa240c2f5423987461fdc1f440738cc633ca037c0d103fe0dac1b6830500e603340628b6303b208e404480a508aa01bc5ac864915de193ca688e5496b301bc0ff836b06da033411c80a508aa02245d28b6280df07fc5b1807300de0f5415d8917171101be0ff836d176201cc1b7806f0145192603a82030465028e6298d1880df2d8c0ec8305022a0c145b181d903fe01bc32483e9101e028c5cd807300ea2dfa324c3c70b650f8622b845307420e8c2bb423996c62ec403981ff00de028c1b6836f060a23bc3248239177608e40ec83d5078e203c5b883e1218519260668073082219245ac903e977707642d94bb787aa2e825acc0a30c92411c1828b6311de076403980b505822d643294b63819a07fc1b5836d013a2ec4324836f16c640ac0ee8b7a96c707fc1ab836d06d601cc32480cd176202740628fa116c62ece09a9018976301bc85f4ba580e607fc1e182bb05825bfc54b864c974309449654b9f807e02725cdc8110dc92df612891a28a433ea42908f8a8c932df4182864911df0764663464980e607fc06288ef16fa0764577808d00de0dac1b68357060a2e6c1e182c10c9256e476c860119952e6e5cd8b7c96e31854adc881116e12e6e0ec808d016923be5be8aef00e6028c0ff830517362e7c12b88ee973f023415d8b2091df02341b688ef16420f0c160864923b52e6e5d2813f03b2028cb154b7d80e607fc1b68b7d173607740378357018a293c52190fb16c50f861f0864896fb01cc5e581ff06de0dac0398b9f17422df25cdcaef03fe0dac2fe81ff06da0dbc5bd8b9a974319d45e94b9b95de01cc0ff836f17922f4c5be867517362fda5bec06f0146473a5b4c74716123de43624aef80e62bbc114d25104512bbe5778b59ae9a07fa577c71b00e607fc182960d0e7208a41e3880d0fee01d403484d90c99210e4208ccf19b2336c3e9923084531c6c0ff83052c1a1ce41eb83c7022a5bfc11494ac80e701bc05181ff06d60db41b7830500e61c6c9208739148a0f5440780cd013a2ec404e8aee8b83148c75c407380e61704522806f03fe0dac5b485fc80e7210c2e08a4500de07fc1b5836d16fa2d645d08073013a410c5d2c06f01462e8e12b91ce974301bc05181ff06d60db41828115019a0f4c04e91fb04ae414a5cdc4e917b12df60378b6983ba16ca5acca4503fe0db41b78b7a8473301411c4843948a01bc05181ff06d60db41b78b5903ba033404e884290835fac5b488411cf52da629285231cd125ce5b489730a46147c65a4b699c26387c2908cc0908717f45bd884296b31704522806f014607fc1b5836d06de033404e8b5916d2210e421904296d316cc5bd4b598b6617f22e0ca4500de028c0ff836b06da0dbc18283d707aa0454066807b00da17042fe809d16422bbe5bd904292e72bbc65b48418a4239b22fecba3175213a45d045c183fe0f1c1ea87fd1022170426c8b7c843b210410e8a2089b307fc16b80c5019a0dac1ab836f16265bfc104837d079a1d7c90384d88b8307fc16b80c5019a0dac1ab836f0c962c4cb7f85fd04120df41e68ba5282e136654b846d944221021e6c46d1e710df62358465006901be0ff836d06ae0dbc182820501a224041e6857509b201bc23285070a12141492492b3019a031416b8e2d12e620441e3864900f6374432580350b820df2324c65324b219224b9c20503ba2d64037c1ff06ae4ed40ff836f040a0774068836d0a8611542ba83cd0a962ecc2d080cd018a0654037806b00f65f7cb2b8b191c6607d4a6886fb2a2901be03781ff06de0db410281dd01a22ecc1e685a1032a51b42a1845509b218541b5857500ba0d5c1948b6912e60f0cb7f81f7152e193c03b8bab173a2ea45bb8b5d170a1d1c58482fd20d125cea36836f0c2a0dac5b981dd060a25ca5b4d46d06de18541b58b7303ba0c14146897387d202d41c383a3073e05f65cd8bab17522ddc5d68b850e021f440be406f860a08140ee83cd176616840ca81ff019a0dbc068836d0a86115426c836b16e615d42a580a3176e0a341f482e307460e7c719806f049e461c31986fb03ea01b44b98b68832b0e840ca4bb783fe034426c861506d60f345b995f701464b2c800809504ae46fa5d9c1ff06de08140ee80d106da13642ba83cd0a9624042d887fd078e2e660ff82d7018a03341ab836f060a285448d896717492da65db8d67176525ce965828f17151366062830503fe) (ReplayFast.packedGroup 6 0xdb41b7830503ba03440bf8203019a031412383e1077e01ac2d68bf312ff116c44dc6490e0b5f4c01a45ad85c608941f443e187c201bc10180c5019a0c145d880d10e4a07fc235846508ae5f7c20685eb0b7a5bfcb2b83c32f4d0f860ff836f06da0dac0ee80d1060a01bc0bf8203048e13642d94247857a18e41f482e30469080e0bf81dd01a201bc0ff836d06de226c38283e103ba05fc44d8247040607fc1b5836d06ae0334af2809d0b5a193c450c51127690f8618281dd02fe226c068806f0e4a07fc1b5836d06de0334af281150aea152c48088a10a0a56242a18f3d0bd60faca5686fb230e135c1f048a183ba16c244dc17f03ba0344037872503fe0dac1b6836f060a226c56c806d114216cc2d889010a9615d428295890bd60fec49cc5bd25992286b3f8bf308ee16ca44dc1ff06d60dbc1b6806f0e4a08a40ee80d1113605fc2d9489b92022d44a35888fae320faa327c64f0e9743ec5d9902a8e0b16cc2d8868d2c59156e1fa84550d3a17aa26cc90128d50f2e55d8d7b07d5091e1e5824703fe0db4114830503ba05fc1198b6e848f07fc1b6830503ba05fc1e5821d073e0fa4119824713862704569424783fe0db411481dd060a05fc1e5821d16262a7c0ff836f06da08a40ee80d1060a05fc1cf83e9051a087458982472b2234b426f8d38848f0bf426c8fb1048e24ac4368d5703f6087a1e5c1ff06da0f2c6708a4516bd0f2e101817f045207fc1b6835706de0c141e544d99bee1c0469843cb879608fc5b043cb83ba29141e583e9074613641478cb289b346ac7458d24879729141608d20840707fc1b5836d04062d745228cca84670e7c15483e8843b0e7c15583e8840707fc1b5836f04062eac5228e62840705fc11481ff06d6080c74280cd2bca2ea2101c23303ba07fc1b58357060a080c7298dcb043a395c9b382c1173908760ff835706d628bc518870b00de0ca43e887412afa24e449382471c92186c26f8e511c9a2a5c20f95bc840708cc385852503fe0dac1ab8329060a1d1c1018dd50796375c3e8821d2afa24cc990935717450f2e0ee936705822e12101c7470e1614940bf81dd01a201bc0ff836b06da0dbc19482fd04060e4c584889d114224ec36287790fa219bc1e58b192b2207dc44780e7147639cc2ad8e5e879705fc0ee80d100de07fc1b5836d06de3a245298e650b6216cc5fc89010a0a562479e420382fe07fc1b58329060a080c1e584d8840705fc0ee81ff06d60c141d1820307d235f41608b768ab716cc2d889010ab6154c2a195890d1a3cf226cc1dd1d1235fc1d083e905822eb21e5c74703ba1f44abe893326ae2cf42a385b0846705fc0ee80d1045207fc1b58357065237347358e4b05fa1d1c1e58e6f0fa208cc28c84d9161256046bb81170329136644d8941167a151c2d643cb81a207fc1ab836b1c9605fc1948b192b22080c0fb8e671aee0e4c58480e72d1908ce06881ff06ae0dac7258747045239ac380836d06521b144999321161235dc0628a4e843b372c5b48d6884070e8c2af87c9063a0f2a100c55f0b5d05fe0bf82030ffa20443e780d1045207fc1ab836f06520874100892326424d5c11985251f862ef479242339f123c0c3a59581167a2c2408b8547079636aa10ecfbf0a4a3e12100c17f040620440ff80d106de0c14100821d0a4a38445d88f4c843b20447188bb11ee108060ff836f03ba0344408820102fe080c3fe83c707aa1f3c1828213022a091c30d821d0a4a3d345cd8f82843b084c3fe881103fe0f1c1ea87cf03ba03441b78ba51f0d080638287011f0d05fe40881ff06d60db41ab8d0d19aa05fc11f8cea82ff07fc194836d0f9e0f541e38811060a0dbc1ab836b04521ff46868d5d19aa35846af874702fe248c3808b13040232f45d88d2084033dfc123417f872a4c849ab823f2b022cf43d88ceb022e151c35183cb0506328c0fb820102fe32f417e888c840720440ff836d06ae0874686821d04062e2440887cf01a208a40ff836d06de0ca46ae8d2d1abe32f4382897f047e24e4675892716262a7c123421d840607fc3e7832904662e645dd870b09b21d1c4bf89391266249c990935716122efc3fe88110f9e08a40ff8329043a37145d18fc0843b2c4c0ff836f06d620443fe83c707aa08743e78229060a091c30d8f6909be36fc59b8ad900da3e5496682072ca52efe0ff8329171213645dd87470f9e2e64385897f12664c8411f8b091272249c119881104522efc123861b09be3a947548d851d62107c2ac8966977f08fc75b44d997322eec11982030ffa20440ff83c707aa1f3c114835706522efcb7f820f09b12efe793870b0e8255f449c89271e463c741234bbb902207fc1ab836f1e4a20443e78bbb26424d5c5de81ff06de1ff44088fc2977b07fc1b783290e962c24ac08b3d022e151c1e58dc697772e6411982030ffa20440ff83c707aa1f3c0ee822906de248c7df8ba583fe0dbc1828705048e186c7b88fbb022a2e6e03684d8973320440ff80d106de3e1c40880d103fe0d5c7818233102203441148f850e8e07fc1b7836b10221ff41e383d5040608743e780d100de0ca4380897f127224cc4939357048e3e24576861b072a1ec47a68f830d462a5c4fe4233840620440688b9b1c21080e5c481ff07aa0dac1b68305019a03145cc820300ea2e92101c2330406)) (q (ReplayFast.packedGroup 6 0x28fe0ac8261157528ee01e879b28d61a5c1259480946f10c425c95f2945f07f4353923e942b0e4c18c818310b6227a500c1f90526087a4fdc8dd117e559429549c384ca295a4e0c4792a6d261602b8435010525fe05f94e892e7010cbc549678952158428b496385ea5cf249cc7f70f8d240e3a38b0891df58ac81548a788d2528ca60449d8b4212722dbc7090b6d226e3968e2e911f08dc703460980b6182421544898be209ec244485d89f250b41a4852690871714a2c484184a6450a417c65b04aa4a12382c48522491bee2e296448d1b0994aac46818cc61b34b3946738e3e556a328c24f2e1251a2327c4ff027216341f7849711964f0c46e88bf012619ccb40464988e65d9425e8aae8c4f11cc0248853254201b2300c51921f517f612789ca8bcb198c2d585b30b7b1244365937e8a6b0e34933843e8a5f14d429745bb85f216b60d28e088ae30c3439b455b861a203c9d1452187464eea1d5c4772d4e42bcb9c40ef875603ba236c3ab2d3910fe386929287c31c6498c40f781ee573a110c7111fee08821e6c4a52a290f2ebed93070d390f1e1269276878708bc8c343bf895e5e721d2d2992d56506a1c3c26702e21e6cbcc4305a6f6450a163c3df28050a8e29984c6848f14c426342298c2a0252043c437010d081e0598984840b186486141ff84f62eba0facabf2e85065608e95b482ff5494934417d972e2e4c30b8b90819b0594a0d40c582ca09aa051c599235501ee2b483af01ea1f2437c84da80eb229c00b8431084e1164335840d081e12949f24073872e038c446406d8bc252c2034c06924a201b2038c561277501be78881191b7101b60348305022a07fc1b5836d1c8207fc1e9806d02fe08a41b5836d06de0344038406d82fe0812034c10d00d101ae8bb857d22e901a603481ff00d60f1c1ea817f045201bc392836b06da0dbc18280d12bb201cc03a93d900d901d668d8ae516c628dc51f84e9149501ce1fa83fb08ce17a42f586d50ab501b603680d102fe07fc03595d900d20f54114836b06da0dbc038cb7b16c617f2036c06f060a031406680350b7a034403481ff00d60f540bf82290e4a23bc03b8b7f0c2a01b436a93670d9e56ecaec83c706ae115c9da96ff07aa0dac1b6836f040e01c40398bb7108101ce5be8ccb00e645d48298131228d01ce039907504f62dc2039cb7104f62bba038c36b06da0d5c1b78071231a41cc8fd915b02622db2038c36b06da0dbc42089730c9e4b2c147858d19cd01b60bf822903fe0dbc4098f2d0ca101a6037872503fe0dac1b68089173e00fc052806908aa24e45ac406b80d605fc114806f0e4a07fc1b5836d06ae0dbc18280d1019a0314038821d00e60f2c03d817d0d1a01d42f48b7f07ea2abc036807701460fa43668a4f1db220bc12387c70df218cc5b3853f0c020a8c0fa8195171e186c5f44247905e293c337853f065210fc12382a397da0a8c16381a716f10b1e2cc91908547148c29042478a7e18040fa8195151507d65468bfa832b148c3ee885d232204c483b40a385c60e8c1e181f52b7a1b8c23186c680eb07fc1ab836b00de0c14038821d00e60db41e580c5019a0344035817f04520dbc37d83fb0dee16e42de8fa1032a028c1d183c3048e01b403480570c6615c403a8d1f19522dd483c40758a7e01d4151424783fe0db41b7817f0a7e08a401a8d1b15ca258c92489fb13a905f6392821d0bca16e42de86e50786028eb7f93d9042101ee34085ba80e70c14038806f00d618dc03997ab05820fa417197d280e70c140ff835706da01bc0628071019a0dac114817f00d6034431b821d00e60fa47d083a1070e4d9c03d857112c62e04a0b80a5006a01a430a836f06d6028c0be407b860a07fc1ab836d00de031403880cd06de0dac114817f00d6034431b807307d23e841d093670c4214fc392807b048e01a402b809d12ce028c4208d7913a9028e31b836d06de14fc0518b62854714fc420890313a9091e1be83cd0ebe481c01a846301122b942158b6313aa259c481407b81a2346c03d806906fa0f3401a82038ebe481a03dc53f013a461c654884300eb2dec5b1407387860b0473c4071860a01bc06280cd01a201ac0bf82290e4a07fc1b5836d06ae0dbc03883c300e601d432896ff0c924f641048035079a116c206869d111d01d603981ff06ae0c141b7836d06d601bc392822902fe01ac06880cd018a01c40368077086e0274163807b079a01d42f5855b0d3a116c01a407b805600cc151407383fe0d5c1b6830500de03141b7836b0e4a08a40bf806b01a20334038807300da01dc163950106da0dac1e5872506de0f3403a8a010d3a179203ac35707860db476c836f0a7e0dac37b8a1504fa1f1c22d8d1b12c61a7432791e5147d01ce1e187252dfe015473f823316fe16e42de821080e314fc1f482e307420e8c1cf8649148611b403883cb00e601b4034805725ae3da43008cc916f648d2039c2e3113501c6171807100da1c12038c6510b722d6403885eb081a114c22c80b50d86461c817407180e640bc05a918680d701bc39281ff06d60dbc182807100ea01ec03585ad01a2091c0628203081a0efc313822f07d20e942f5869d2fa60f321d2c3a103fe0db41b7817f01a214fc58c82290df654541d243bfa29e0faa101c2470b5a01ac038897e82ff01bc39281ff06d6) (q (ReplayFast.packedGroup 6 0x1b842b2869308dd017e16083a30ff60dac12583b12c020f8c4af9243268e06840ef81d9038e0b7c17589470e521cfc3a689b10252017c44b82891d82341c6f78c5b1e2607ec1a78871233a2204039935d05310a261448cf11a22303c65887070fba07ec30d872f124601ccbf38cde851313bc5328c4880bf3b1c6308df51e22367c6878f2903f6038c3868523069e21c48ce88811112209c039882510a224ec14c810502961de443d805f2f5d04a64d887290e9a1d543ab82c107461fec1b59243268e4bd4b0081d9038e251c1f182eb03be257c144812911861adc46c846f0a82479458d41298eae1d3439f81a10a8e1f0409486e10dc619bc34786930c2a15043f28cbf194a354467f8c1d03f616d43888b9b11ee173a3f2c91d0fca36e40378c8116f7038c50a491d867a0cd477447e5a3722e8c2c981191b7a36446e487112fba3e443bc428993620b041d187fb24860dac97a83e305be1ca43ab87550e9a1be49a3960103b2071c17081df16f6230c3f28547128e04a45c48565051224745cc8ba523722ea461587dd18652ea608c908e974b0cf419a8c54974746e42c9914a9733304c2718c14923b24742778b98973b07ec0fe8cac9737038c7684b9989ce34d248ecb99123a13bc2738dae973307ec0fe84ef1bb92e262b7846f07ee135a5bdc7550eae1adc46c846f160700c400f80d493630b041d187fb25ea0f8c16f87290dee1d5c3aa8b932c0207640ef895f16061adc46c89b108dd2c0e16083a30ff60dac4af9243268e58040ef81d9038e0f8c97a894705be1ca437b87570eaa2e4c5bd874d1186151c1448b8916062e6497791b89713363c5c48de497332c0c8dc8b9918fa1f746474b9989de2df66da8e191d562df46a149b196722c4427789b097271ac47b0861307ee12345c8c46f0fcb1a4c370472985820e8c3fd836b24864d1cb0081d9038e251c1f182eb03be06844af83b10f925eb43e385472b261ac446c872916f62e442e2868f25ca242c3f28b931f3e3b8c6ac8dc11f7a148c581870d02325dda5c9cb9317320cf419b8cfa973346e48da87670fba452c6da81191a852e4e6ad8dc31d6a2df46474b03866a0cdc6ad47e59c3237947148b9916051ca616083a30ff60dac921934725ea58040ec81c7128e5eb43e388d90f920f8c17581df12be1ca43f2868f25ca4ba477e8ebd11f6316c6078a659736318a47dc4ef1df1225e6cf8d9909de309a3f2c6a30fca225c6c38d9f1b362d2447d88831da5225e0fd86a3112e3c646308e9f1692038c532489783f61a8c44b80e309de3c2c74b8b4914cb0e5ca24489783f61a8c62e8c4513422d241cb8a9b11fe158444b80e718b11f9661b8def09de37d2394c2c107461fec1b59243268e4bd4b0081d9038e251cbd687c711b21a8c3e495930a8e0f8c17582e103be06844af87a9076229943f28ba30d221a3c3949207153615845c947298f92251c3e388d90d221a3c0d086a314ca151c39486a3172601c45d24b9383f621f41c98b93173a038c16d885b0306046469b84e51a812e96a49932e97470b041354b9d9916305c63d8c8917371f741a791b89727313c1c980e305b6216c0c1811916ef33d42728cf690fb07ec5a488ff1da2038c073887d1895236604d869304dd21f65a488fb11061c4416847e58726092c43e87e511b232fc6f08c3f03fa2e4a46cc61711b230242778cb691b30cd408c91b9233a453414d86c910f64b248da894b11a2127c24c87dd2e5521f66578c351bd22e6c6ec47e584962e648dc919d053621f45ce88d9197e38743f281190a462dda5cecb03196e30e46ee8b9b83fa24725ccc335066e33049728cb89607092c8dc919d0fba0a6c43d894b0cfe46d4348868f1c4929965328d751ae213bc6104a65972e29945818db91b7a329434792e5066a37242918b9910e12c0e3838b03193e36cc19a868f25ca46e48da8dbb059e1d9c5ccc88910a2052c046826e96072e6465092e5194e325c5814b99866a46e43ee84ef185a4b946194a659b22362c6c68c9525ca29946c94b97969223ec4418b97184a36442778d8a972f1c441678335193e32942778c0697231f1c35887c90a8e5eb45bd8b911b8230bc2778db497232e4470c8e2909de30ea5c8cb8917223eb46428eaf16fa35325c8c39317223acc6ac8c8d03f22e4ebee80e324cd2e465c88c7d18320cd42cc91b897232e442778d42972324740fc84ef1d552e267488ee319f631445bec1f912392dee62f8f1f09de3c321b5c30106d60f8a5bcc55725612dde386834f2eed2dd610682e896e318dc21c46c38d7a08343614b6f88e647725b6c47308192da633186c90d79165e2cb975c8dd312ec26193b28ba71b543be86968ba3174437485d296432e84590904896cf164cb79943289b31e6c26c48a7914e240226cd46b114e13625b0ca5927312d7e241963a96bb3e8c7d287df1e752d662d3961095b3521436a8ad8967b16044dc446b88e22abc25c84bf2a8e015c219804308d61424a8d86fc96271ac440b4aef84ba450a572d287166a58124dcc9b91b412b66a9d954295a71b24abb4abfa8fe597254fc8cb0496296254bc6cd2aed2a3617082dd03392a2e3cd84d894a7012423884c12681293ea8293f8949700ecb224a458efa1e249034677889e19da2bfc4f90ece15fa521c47b008a054c93f89c3016d) (ReplayFast.packedGroup 6 0x129437e826d0d1e1a4cbb3802b1535026e044809b1535207e16083a30ff60dac02f8371041a03623aac99509d6274a169c05b05820e8c3fd836b00be0dc40388553041a230c3e386f90de21d5416989950dc21b8c34982672ca211bc2b28c130166523426384dd18210b4e1d187fb0f8e1d5437888c300b60b041b5805f06e201c42a983d1041a0b4c3f2c02900320352169c6e10d2611bc2b284ef09ca1ce469d418181c60e4442a818480b70b041d187fb06d6017c194837106e604a41d5807103be0684106805b182a327c6a48cf70fca339c178839301c615ac440885510f6350c7b0806f8a8e061202dc05f00e20f440ef83ab02520b041d187fb041a0dcc1b8835906520dac06c81811856362c6dd87e505e215ac3a38d831102220c1c8932106324e8c03784e71b5e0b4c07082e91b4a036425284d700b623dcbf695c9127e0842169c81f1b4a07e447b8d7083030b041d187fb041a0dac02f807103be0684094837306520e4c08c82d319063b84071884710b20602423c2f1110a0b3cbee87071f3634047d442d38252046416083a30ff608341b5805f00e2077c1948903113a22144238c4d0e1a0b4a423c88502521d1c1c982c107461fec1b5805f065201c41e881df0342038c50a854725623d8446186f10d7215ac76d8e8f03fa033c39c8ede8ad70bc4438455385820e8c3fd820d1605069e08c8b7a812f499c438407185820e8c3fd820d00be0dc41b58b5b0112099c04b809b0dc201c446c85530a4101c63fd82c100be2d6c13383a306d60dc409483ab012e026c37286e10d721ac4351808907d20c3418482eb05c20834194856b0c6e01c447d85210a22151c05b861500ba21f448e8847034e257c6de491d89de138c5cc81a7185121f648e899f134221f470a8c3909ce38724d0cf9918f6139c7c6499f9b662e5c6b841a78232069c890495f9aea2e5c6e0491d9f3e2df463e48fb87460b043fd820d11b32a6c01880d480e31abc0388a9b0c224ec22b5c2c10ff61b8404483a307d20c24106856b00e22a6c0138083016d15ae3fd82c107460fa4186820d18cd0eae1d581c707460b043fd83e926be0b84106805f06e20dac2b587c90ac623ec5818a9a908f356465f8d51173a33fc2f9c7112ed915ae35b86af0f82211c0cc43ab87460b043fd820d00be0dc41b587c716060eaa094c56b0252071c1d182c10ff60fa4170820d00be0d642f988d90339211e42388fb81361a4c13648d985820e8c3fd81290ad6083402f83590abe1f041d58a9309de26822f9c7c90abe15a42f98c5b09c631622f9c4e709de3c1a2b5c3a305821fec09481c707d20c34106805f06b231842b587c90abe15a478884e51e1115ae02f83a305821fec09481c707d20c341ac8a9d05c20eac3e0819c87571d543ab81c707460b043fd83e926be230c2b58b908253017c1b9837106b20ca416083a30ff60dac09483ab0be63b1c6cf8d0f1e520bc40d180e310e222044448825020a01743f28e9f10f63c7c35886e104ce02ca3f2c2c125cd17ce1d582c107461fec02f835906d60c349b381df0be61f9437f86f10e321c5cbd687c70d4623ec46c8ec109d63afa46cc2c1061a4d9c0ef805f06b20ca446c891d12be220447c923f03fa3a5c2758e9492bf0bc4167491d8ff6185494f48d985e23a6416781fd11b123ee38c8d9909d6365a3f2c7fb0e530c3439c45f3861a1fec1d187390de21c643e386b11e1a13ac78043ab8ff6017c1ac82c1074608340948c612482315a144c30d274504a616083a30ff6083402f837306e20d64194836b02525eb43e386a30d620eac0ef87291892303c6318c4518be316c17987dd03fa315c47b8c370512186c2f9472986520bfc3f288f711f50eae1d187fb0582083409487c70d625eb43e4805f06e60dc41ac832906d60fa417583090e521f945bc93270756139c54747e58fca378c6c38ec91d1a3b0c76080e30e0207e41cb861b0fba225ea81872e8fcb1c1c16788810fca37c46b58ddb10f707f403947e58e0e0b3c44087e51b3a3a6c0fc80728fcb1c1c16788810e56225c0fd807309de3a5a394c6b10d4631244d08c0f18c6267c6228c5f186e07e430d83ab18b60a243ee85f38dd64cb4b5c85f287571abcb9c809b016908360ec926c8253017c1ac82c107461fec1b5812905e60bfc624412980be0d6416083a30ff604a40ef9327041a26842d985b107561f04370420d89ce16cc2d885570f822a3c1d586e082531d543ab873f0dee017c1b9837106b20ca416083a30ff60dac43d820d07d20b7c1848b9302520a243f28d0a851313bc1448c5e82530b041d187fb00be0d6443d87550dee1d5c10683e905be2e4c1848d9902523c32106c05f06b20dc41b9887b05820e8c3fd836b041a1ca477c88f780f257e2394c3290e521cfc2778c4918c61c1c63b487b952213bc4cf420d8eaa1d5c37b805f06e60dc41ac832905820e8c3fd836b0fca21ec7868ec11b32316c5c9870703ee08341678e9711b301cc440487b8e5213bc62f8c630d623d843ee85230dc2594488547e58e7e1cac02f837306e20d6419482c107461fec1b5889702520a24394c4ef181d0a262778c371892318c30d87070fba148cb0b872e82531d543ab805f06e60d6419482c107461fec1b58ec11bde2a4c62d8f1303f621c427388811e0e01cc74b86b91186)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a479940afa52e3dca04dc7171ece1c6c76a87151eea0bb41a1897702360514947809b1c1a190c7b9409b910223e404d8da90236051494787151eea1c6c76a82ed0e2e3d9c37a8f730c523db42fa81fb082a14d431980e71ead026e08d8145251e185438d8ed505da0c4c38b8f6701d606ac08a805d015e026c70640af815e08820d5c1c117a905163e787151eea1c6c76a834305da1bfc1678883115609046d48e0903560512120c6ff0e2a3dd438d8ed506860bb416788271276222446a888710da1f3c08d83130e2e3d9c38c8f510dea03ac12086e72ad61dd477f86ed1ee60e9c25b880b0b963d7c26e8f57249218cc2b38059085649645ba8e0d14023a9a120c7191ea21c547ba851f028b3d7c4058f7282371c6c76a87191ea21c547ba86f518da046c3e78241028a3cca120c11b18da1c647a8880f05f505161a192a9110622ac270976f1eae09046d4411b82363ccc636830f1b5206a40a2430f8e323d4437a84e11eae090612082fb89d63d7a120c0f50f0d051638d8ed50e323d4438a8f752552220c4558889104a0d0c17880e3071a04141dd8f73252e383410a853482371c6c76a8c6d0e321c547ba830d253e046c2b58887104e23d449d82411ea231b42758f5f01b20dc40a242418c2a1c5c7b387191ea21c547ba86ff1cca19d42e785d10dd612cc3bc411b86520cdc1a78eff1a4e0e7408d83e483070bb421f41818a6e060204dc30f01362f520c0c80525e105160a281df17a90516b008bd480b70384075805b111904a64068f728237074c5ea40af83ee07e42368ea6813703ac0e08cc680bf4b6434c405b872e36a2026d0cb0125005616083a30ff6017c1b8820d075601c40ef805b0a42158400a809b00be0dc43fd805b0a4215841d187570f8e1ac400a82c1041a0dacbd6854700e2077c0d0812906e60ca41c9804d183e30346058c191826154c0fe80e7012d01360268b770ad622040c0869319cd01366a484e51a79005616083a30ff608341b5805f06e2036402d85210a8e0dcc03883d103be06841d581290652005402683930232038c0c18857109e051404680ae809b1fec2908561009a36ec2728db0809b0e8c3fd85210eae1f1c35897ad0a8e0dac026853f0d6e4e8c6c8404d8e8e14842b082f10d5e15ac1c88881009a36d46d781fd01ca2232026c56b104e24ec44488510e1a148c0a58779011a566200ac2c107461fec106836b00be0dc406c805b0eae5eb429085470ac201c40ef81a1075604a41b9832904960bec2b2858f185626646118c330a460e44388811b0ea221c44408889009a21440a58241007200549b6475185e60bbc618936b18411c4644c96228d8b214444f458f8ff6016c29085470ac201c40d0812905820e8c106805f06e60ca41c98119015e02340a2884d26422154481818301ce31e22b2c3a300be01c41e8805b08be1fec29085610eae1f1c358858f0a2213dc09486c5023202bc13380a71fca15947f146c58746017c038805b0ff614841d5837106e6115c48581df058208346158c330a4602bc0538fec815f0b041d187fb041a0eac02d85210ac21d5c3e386b100be01c41e897ad06e2077c1b595c9016603549ec80f9005e0ba410888f7046202ba17dcc4b184a039c17d453f9b163b8408c80e30a7d1abe6c184e51b01154e16083a30ff6083402f837106d63034179855305e60bbc60e864318111a4e2728ce48b1f0164217456589020fbca7b93988aa74a7c60e40afa53e319a04dcc9f193a1394603405b85821fec02f83a306d60dc42a9809b00b602ca04dc26701361b8202dc2c107461fec1b5805f06e201c42a9820d00b63b9c37286930fca2a6a02dc071014e0e8c02f83d1015e016c16087fb06d60dc41b981290756154c0ef820d0d5e15943aa8739065206842c7805d0d8a046438885231132240a388cc931f6a0bc438887508eab1a3c13647518eaa1d4464947558232148cbbb46c58652163c6e48c310e8e148c38682f1059e209c49d95990ef1163e30a82f30e0e13bc2c78c330a461f7436296150e5d163e3aa8b090e7e163a3aac70705e6589a2b2c3a30ff61abc2b246b789de30922b2c37107a20dcc1d187fb06d61ce413686850d261b24a46854111861f1c94889150aca11bc53e84ef13391abe378858f8f8e1b2413642fb984a0bec62a453f8e8e285217dc74705a7046450a40af80b60b041d187fb06d6017c194837106e604a41d580710aa6077c10683b105a61ac435c86af0d6e026c05786f50dfe1bc43e4856f05f6163c4ca8c1f1816306454d839103fa02cc34997950c2a14fcac58c1d09ae0bcc3ee80e1112d163e37f82f10eaa1abc35c86b12f2a19bc3498a9b13ce271c4df89df0e8e21ec49987790b1e1dca3aac2f10d721ac435186150a7e13bc6ac8ced194a07f45cd88ff09d648fc69787231aa114fe364809b0e3218d4320853f0eaa2a6c23e8ed701650bee35786b90d621a8c64a8c0d19ba272467d81fd15361a4cbca861505f62e6c27788ff19fe48fc31a8cf885f70bfc17d8cff252e32ba057c2c107461fec1b5805f06520dc41b980710aa60b4c04d81df103e4ac439f80af058209b2057c6b10ff619bc34786930d922a6c2b889c913ce277c4f192d5015e185ca6e481f85820e8c3fd836b00be0dc41d580710aa60b4c04d86b70d62077c3e0856f103e) (ReplayFast.packedGroup 6 0xab451a82a712e10b5e1fa83f90a662e4a156c06f012e2e6c0ea897082370fec1fb8ad12626284a04bd0c90fbe0ec44f28883133e278c04b8a0902362a743ac8a0707525eb42ab87c702522c1435880e711aa07f44f187df128e0d8453f82ed0a69046e86483b10fbe046c4ce90c905b60b5c86483b11106262c156828485af267c0e883b105ae220a16dc99f03a2278c1d888830d720b5e094898b054e08fc52642a7857206a604c80b4834b069435886b911aa07f409441a583ee432444183fb07ee184c46a81fd03f604a446c83ad054d046e86487df012e28240d4899f131607548504097a192278c4cf83b111060ebc4ef855f1ec21ae446a812903fa43243ef8a91153a0cc44ef86b9248a0fdc03d8b05037e025c08d90c90fbe1adc57840978196034c4db8a1914fe039404b406fa1921f7c1d8801f006204bc1a4838b1106267c4f18bb300de03544db948701ae0b5c0d68a9d0712069450483af0abe3d8416d41a587ea0fe408c87110a32131a037c12f21920e2c4cf89e317660d243ef83f7177e28240d284ab071a0344b258a7f17822c141768871153a039c4408a0710aa01ba255c1a5069204bc00f803101ba2bc416b8525153a0e2408c8710871704bc00f803107160f84a3680dc871704bc00f80312f610b6e46a838b025e43244cf89e317660ec444184af06921f7c44483fb07f214642618b4d153a0e245e080d1136e0bdc0d68711023228244ef84ab0d722c1409480e503fa0b6c428814b047e3dda5e0c349025e007c0188a7f01aa0bb443888812642240c5048bbf875e07147d5438ba192278c4cf83b111061f7c1fa83f9098e4a443938f652f5a29fc582812905da21c41c581fd110222340738a09164b0ebc5924bbd89c22b225d1cba315712eee06e83e101a92ede5a187e1162d2e965d293be85af0fec1fc925505ae2d325d9c465006204ac548812693c7278c3ef87d916a52ec60ed896c975b1c7c1fa83f9098d2eae99f8a0697532c5c3f18b3e974b2e9459187d916352e963f187db169d2e8e5a387db162d2e765678b9b87ea0fdc3208438973313b44d1497787f20fdc4bb4b978e4a17aa5c9c719098d27a6864846508aa007c01889e90a861f7c4f283e12f612e462708b0097132cfc5a387d116852df63eb8b3e96f7432400f803101aa03740ee83e110f92de69e6864a96ef007c01897b496eb0f8406e4b5b9482286c52f8a75015e2c7a581c11903464482559c455003e027c05082b707cd285622a801f14292a6e06a830b26cd2a462af8a068c170fec1fb860a951f29245958675168529f618080d494cb299453e8b230fa22c7a53ec7d70fba2d4a532cb4b169e1f4c58d4a5b8a462d8a0d3c9ff13b62a4c0d389aa94675b644684a2d936a13b45764a15814a074c05046b587f60fdc35a924e942328445a987db163d28463f087d51645267e4cf8b4b0fc62c7a506c01f0062036a4f3c4df15f5091e38f824693c72d3c3ea8b4a93bf43244cf87df0faa57b45a749d3a1922b0455e87d10fba2b14af68aac939343cc13d90cc938f0c4493949bf83a603524d8c07d0875268626f8aa6933f1f7c3f08b1a933b26dc3ef89a29333137c554460b8d62182a4cac2df254525de2ab84d292bf1864512493f8e9a481a363c46708ba0af4184821d0d8d24ee03b80da9267186c56d492b847e2a7248ec3f507ee01e421e491595b62b7c3e88ae0825304a452d48d991b228aa485c3fb07ea1c5c2f448fb959e185c56d48f7847e29a246ac8d51675236650887df1451235659c87df156522665528adb0fbe2b7a44bcb47167e1f6455c488987ea42ea441cb43167e1f7c55c487d962e2d0c3ee8b3e90db2d1c3ea8b4290b32b6c42bc4e3159121364d284ef15b5211e1fc83f7131613bc271894d0c6625e241fc033003e009c018897a86cb11941b2482594de0cdc543481f903e28cc1998a6e903f0cb41958a2c86771fac5168a81067629b23f5c7eb14620d3455047eb86660cdc52847c9819225923c3c4e71551027e22a801f01420dc404f4779849e54823bac039266d1d561fa83f7087625c23a8c3f707ea10e2394cac115020cac55046ed9592505c4d246eb95ce2bc4373c3f907ee13bc27189a70c662b8a35bc4e1136d1abe26f84ed13511a4e1fa801f07f200c40868f348ba32734543833d158101b6239806c8b1f010405497ca80a7015c02984d68b0b0b849a5456780ae59822b2c4592f2d1586045850b1055154e2d193e086cb00c40938365025914fe2c9975c823f161408f45218a76034c2a0451f81b25bdc06a44b7828207ba236c4d52612135a21fc6c325ae1af2213c8030ae10f468dc825923550eee7428e890fae39da1d5ca4f08e6103a076c0572e76212402180ed079a4cc213fc27f269d0e9e2188426861f252c46e85930ece5ccca1242fb8e9a1c543f5879e857b0c2415e936685a31f443a0957c848319d4384861d050e24ac49288f511e6173c375883e844307648aa41ab8ea61e920a2c2dd05be0b84ad4412994d61f7c534411b81d60ebc2af8199140e52f42d7411581da03ac2bb40af8e1a0b3cab18a0c813713ac7bb405b82521ca437f871b0e2e3b547b3811b0626026c79980af1c1a051494786151ee618a47b681fb0356087475382ef05a20884440805d00b604520d5c1d917a902be05781458136)) (q (ReplayFast.packedGroup 6 0x119401881cb03be0774093895513262534102811512d1081607183a3130e1d1c19e839316120b4c44e8547019e230c7b086b9130607f44b041f983f2075c0ef895083f300cc00f80270062276c0e9897a80e701a40378abd169e0e8c039830103f20dac1f18a4d142a262c1b689e508ca11540ef8b1b0a82296a0fcc06f157a43241d481f910f901ce53f806f157a01cc1a782ce80e701bc55e8a7f03f201cc102856b136d0b3e4f281d31315081658d806f157a01a45a781a108ca00c40e181cf1412049c4f28523022a2b7454e411587464bda039c06f157a01a45a783a308ca00c4440932100e626dc0e181cf1412049c4f2890325ee2a72039c0fb00de2af400f8031137e262a034c06f21921ea41028a65171204543e88abd00d201cc0fcc1df131501ce86487d1075201cc1ce801f00620f9c1f4835b278901ce86487d114fe1d0423283fb00620fdc54e839507520f9c167837113ca04ac0398a2906124c4c363821d07d22ce453483a10d4e282408c909c80e7161419b870d05de0c7c53481f900e60fa41d08a0901cb589c584407385ba0c2c4db8871110201cc072888c863f0bbc19b839f0d6a087459c830b03f626dc43888812642223458480e581ca2824582855903310b3e86487d1153a0ea42c28a7f066e0e54386874107f20fdc18f8a69073e1ad410e8b3905be0bac184830b059e0a0c51489b711021a8c0fd93570f6a22342a380e509b62c1218fd0c90fa224ac52642cf85d60b3a034c20500de432408a87d1157a1ea45c48a65063e0e2c54e806906da55ec9a4838d056e0b043928a4d15661ddcbf9406986020c7c1c590c90fa22a744f283a907d216141d08069141226dc07181a306c10ea6160898a87170c041ce835707c90c7e86487d108ca00c40d081cb03ba075c5048127136e27940718361153a0e741ab831e86c31d041fc83f7067a0b4c2a3854f09a62c1208ad0c9040a1ea4532806f15822d2c1b0838b15ea04541cdc4ed13750456232845d03ba01a408a85b0871708140378ac121921ea45c4838b0582263a1c5c7a9219208140378ac106c21c9c1c68a6506020e2c1f4438d88ce11941ce82028717077c4c74361840a43243d48b8906c20e2c32289148717432410287a907150d8610290c90f520d841c5c75112290d86515820516962a0438382f300de2b0486487a917120fd41fb861506c22ccc48a862b167610ec2da805d2b2a219c43488f911da28bc5a485cf14d61a8c33782ab0dc10d8610290c90f522e2431b8914868f0b8c16f82c1055b077c1f44205a192025c10282ad054e2bb4a36836115021c4c94f97730c2a0d1c56f4361a192081415682a715da1c2c04b929f2ee6185456b8347a66618bc8648b430e8229ec5958a25166e0bbc2da8347282e2c042508829110223c416787690b9d0d1e2578a0c855b2d0c3e98b16840b025c9208adf05b62e7404b924121921f4c102821f95960a9c5634205a1921f4c04b83f907ee2b2c94f86150c52190c5688a1303f651b453882ef040a2b2426b9417299603844d289f9296e0e6c933420585de07ec86487d315961c243a084a1040a209c43784e1059e087c4d28329051a2ee2102c5b50ddd025e0378ab917362a92037d0c900de1ea43ea89e310da2e6c56f406f876243240378b53040a220c5a582ad1666025c30a86170c16235204bc06f16a6432410283b116960be41568b331132220c1fa83f7012e1ae41a3812911fe21bc21c86451402236204bc06f16a64324102899f07622d2c17c82ad166622644bb8b0711060fd41fb94e11542139c26f843b087226ec57a805d0c56191406888d511b2025c540434791061a8c35c86b1025223540fe923e855b43241d88205055a2262176c6210c150ab610290c90762220c1fa83f716e10816037820515be18ec3a8420580de08145a142a7803e00c41f093a305ae25aa102c06f040a190456f420580de2d4c1538b3b15be4ccc599820514550a9e314860a8523190459a40978c3207ec19585f280df43243f0806f012e0a441568a11176e5eb43789369054d0ab6148806f012e0d8415682ed17361ad457089772f5a1bc439f875926324da45098ac7159e26945648a8915a20bd40fd870b01ca12841c48eca85db0ab486483fb07ee21b45768b2b12ee1aec3858ad716022cdc99984a112be16d4a368a7b03062204443882911ea1d8c2e742ada1921c5c98c82db10da2bb44da897717210a46037809721920a44156836105da0d1c4368b9b15c10d1e233845d07ee25dcaf68b250e7e0e2c1a3929505b61b021c5c45d0ea22e6c3178b26868f1a8c56b8a13158e2b3c56486b10e1612844888ad085db4ccc5708b250de24da456b42ada1921f8417642a7855a0a9a148c06f012e43243f0829105db28445db929705da0a9e15382db161d0bb68648bb7055b190456542a79436182c1028b10852301bc04b82ad252e01bc04b82ad054e0b6c1a38b9b05da1854314829114c6287c17a80af28da29e2148c7090cea0a421b0c3f507f21c6416b89e9098d0a465098a5d15a20a4417a81f90b6a557a176c06f055a0a9c04b82db1736245c567834715c2284c52e8a710c160bd4057861915a10b6e31a890a855b025c864886d14ce28144bb8b0101ce2b5c9998a2528da0bd40fc853514f50a9e03780971736274403780971736) (ReplayFast.packedGroup 6 0xc041f3832905d60b7c1d197e701c21ac40678a29149a29a458d828f0b3e459a070d0c900b60054532887d00f60e8c039936705be5f9c1f3832906020bac03882bd07f60fdca7086130252033e3ee8a1b16b6186c588409f8066007c013803113161f744bd407180f6432402d801514ca0e8c43e8073003e00c415b93a706d62a6a00ac09f00f601cc038830b043a00541fb8e3d004e00cc1fa84390c56084421d80770b620fe4319806913260e8c2af80f905d101c6034807300f6033c03889bd013e0054073811507ce05d49d3835906ca27b45818aa280e3033c0ba8015013e01ec03980e107ce051c9d3807106b20d944a68969160625420a3c07b013e045400a4129953a23dc526411587ea007c01383f7087610e4af2935081c30af41fa801f004e0fdc09440cf802a027c03d807307ea007c01383f701c2045415e80cf02530b044d840cf97660f9c06793a706b605741008128822b027c02d807b00e601a45a789bd141e039c1d083e9022a2a32070c09f00b601ec039806901c22d3c4de8a0f0742039c2c28199022b15642738b0a81cf0b044c940e1802a027c03d807307ea007c01383f7057a039c07083a3022a161406793a71c4e04a64f789f1047e27ca073c07b013e01cc00a801f0062039c53e936681cf0af41fa801f004e0fdc070c2c100fa10f44aa86d12bd9027e00a83f507ee10ec04f89b5002a01dc4c3409f813e01a45a389772d6102be27389b4813f016c59f409784ce02e200acad700b601ec03990c9002a0af448a401580b601ec0398097013e284c1768adb15a20bf44998971058200549b383e7019e28d4180832914ba02bc53840cfa6ce0b7c1d197e6813f016c48a90c8812f01a4570805b00f601cc1fd83f7012e0b7c307809f003e009c03d8073012e0c2c04180b712e1027e03d830105d60adc16082ab079e251c4ac895d12c225943f580ae80b701ec0398069061a016c5cd8ae1012f4d9c160897080b701ec186807300d2016c1f283a3168d016e02d807b061a01cc03488892192119c232845508ba00c456b8751266618bc31d946d0e721a5c3788b47074608e459289390d8208cc14f931b013e4264193838320921d9c0b7904280b7016c56b807300f60c34034805b168e08e41d1846708ca0fe422e83f7012e4a7c31987390c5e1bc495887c70ade1b04075827c812f01ec18693a300e601a402d8b4707460f9400f8031012e29ec1b680d6812f0b34506405b80f601cc03480972482016a04bc30d26ce0b04920897080f7025c864806f00e62af43ee8aad0b6201bc8648abd0fba2ab403d8a6f05e601a456285570abe2aa44fb80e1150e1d1c19b80cf09ce268a070c0e700de2af4864888300d22b141fd83f90eb22d34a7097ad0d461ac409488d5072e07f444888fd2b1e137c5588723154d033e0378069158a432455e87dd155a155c554855f019e032c4d040cf80de27dc55e807b14de0bcc38680e5139901ee034806f158a43241fd83f928da2af43ee8aad01c227340a38b4d00f62aa40d2855f13ee033c0d189a301a226820d2c06f00d22b14039946d157a43243ee8aad01c22ecc0d2819713ed06961fc83fb00d201bc5628147169a01cca368abd21921f7455680e1139a119422a8175019e068c4d180d10a8616ba03dc3f907f601a40378ac5028e2d34a368abd21921f7455680e1139a0fdc2ab807b249227dc06781a31345051e037807328da2af486487dd155a038423284550e4e2fca070c06f00d22b140698aa7157a25dc4cc407380de01cc0708147155a2ae40d2831318e62a920d2cab9134606942758aa6834b0a44552414781c201bc03982a700d22b144bb8aa917622a9c27089a281c301cc07081d7054e00c400f81dd01ad0386039806908ca0fe422e83f701c20b941d183a1073a0e341e28b231546283c2b9871b09b62a0c58583372f9903860708073061a0f8c00f8031028e06941b8836b177506960b0806900e6038416d8777034a51b41c141a5942a00c45908a55175604520a3c0e1028e2854524846708aa1a74590414781c201cc18683e306e20dac5bd40e187a601cc186958d01c2073c5bb40e187a60384039958d16f503861e98073061a007c018958d2f6a01cc1e9958d0582070c0e78073003e00c45ba81e280e743240d280e1028e01cc3ee8069039620fa0a3c2c103be21f2070c1a5219201cc3ee806900de0fec1fa8883158a2ab40d389a305fe0714543814713a606fc1d7855f164a1a8c35c86b10da21b345d9819f0de204a446a85e301c20e440fe8ab1112223f4ac7414780de01cc86487dd155a069c4d18147038b01a40378ac5140e155c3c341a7a19201cc3ee806f155a01a456281a1038a07445d99257019d069686480730fba01a403781a7158a2ab40d28a070aae2aa42738bb11345069686480730fba01bc0d38aad034a07244b641a580de069c86480730fba2ab40a3c1a1019e07544b640cf80de27dc5438747139a17445848119113a227c4428851028e149455380cf1346034453782f310e1033e1c9806900de2b148648883034a033a0d3d0c900e61f740d0806908ca00cc00f8027006207e409781cb14ca21f44bd83a3002a071c1068a4113fe049c4d58351022a2a4c3a383931206069c44e8547019e230c7b086b9162207f452f41cba1921f740fc812f0342))) (q (q (ReplayFast.packedGroup 6 0xc620fbc92710d60d8417a822303ee0b3414586a3043e0a1c175436194521abc50b4309861214dc01382ef003e00c45d680da868f2a9c5cc8abc867f1c54903432d86e65802019c03300b50c7e40f8a87067e29b2185c2c1268d0c26013801f00620b4e17780d4857f0b4c15f42fd87ee405a177c05b05cb0fd41fb82d0857f009c02d83f507ee0afc168c07708750afe3a680cf14190ab63a8802685570fec1fc8a45267609c20c1c70d03063e443b942a382b25532119ca3d1336138451c421f969e2af45268a9d06d60cb43d8935912c508761858b46837f0d8440d90c883630bbc2f941a5855615b208dc05b055a01ba067c3fb07f20e0a064c70105f2176c397403383aa58ca013cad70236033c01380330fe60c240374033819e00cc5654027954a2b2c570802700672b6c4268acb07ee13a4563964b10ad009e3ed90c90066007c01380310ffe2b7c0d283490686108c53880c9134a034c2758ac6834b1f6c86487ff15be06944a292df128223cc3a08033003e009c018925d158e06fc7b581b10366108c06589a4837f0bd417b8a13134a190c9f741a5ac3e06fc2a3854913f20a9c564411b819e016c08d81a5043a0e8c3f8820d068e24fa10ec11b019e2b2c5708ad7100e43243eb963515b5069608d805b05520ad452e8a352e0e08fc544411b95be005408d87fb15ad046e56f8015019e2b2c1558859101a2b5a067cad7019e284c08d82bf15b608743e78811100a1fe45528adf15c21d041518639043e08cc0d28a5c843b033c50982bf15b6432400a8adf043a2a943ec8ae1127e1c7c17242bf90164a5a10fc0150f9e1c041fd83f507f22504479821f158e1c8c26392b50a3219bc3b841a5871e1d0400a87cf00b60fe41fb961f034a1ec2151c38f0e820be400a87cf0e56016c1fc83f7159e23ec18f892311f24d5c517961f0f6229740d2c5470d46134c0d28ac90a9e27e210ec80507f60fdc989805b057e077c1f385b30d8e1e6c37040cf80b6007c10e8adb05460a3416882fd15be20148648365154a077c1f38373019d0d963ec829315c21fb452e42fd843a2b6c56783f907ee00543e788110ff20a1c5528ae112460a4c47c935714ba587c35a854715a2134cb6b85f485a30d9456f801510222a94149829514ba28d435a868f15a20b3430d96af14e10a8e10e8adb05fa00cc00f802700620dec1b28adf002a20443fc8aa515c20b4421182e507ea0fe439182a285a30e3c3a080150f9e1c041fd83f506920ef445688ab124e23cc39782d10ee61854563866f25690d9638e836486f7087456d8acf06f60e2c1238ade87170bf4019801f004e00c400a87cf10221fe41438aa515c224b457c838f25be29c41de80d30692108a1bdc21d15b60b96563821f89be13b4376421d8af20fe41fb880b043e005456f964d24e6269417084d71779016e4c3821d00b60dec4b8405b85ca016a1bdc98707ea0fdc21c801f004e10ec9a8941706f50e0e39086fc867f0cfc518421185562eb411c405b930e25f4864805b0ffe08421bdc98b1a7e25d21b6caa3065a29521b5c38f07122a8a1b2c3fb07ea1a2c2f5436197522ae21acc1fd0dd6505c27489e6868f1c7c38a81fc863f1c0c30b872e86172df458b43098e2a24fa172c05b048f0fd41fc824685a71c7c49f421d973625c2040d67b209501f6129919c80b7263c02d821d003e009c3aa807d010201744c3941706120b94405880d05a61904b06928d0dfe0c7cbfa8a1b161e29d455681fb0c320c2a18fc21d003e009c3aa807d0102261c172864127de25d2185c3431ea90b96172898a8613261c10e801f004e1d54040898307ea0fdc315843885cb0b9410e8755006600c400f802712f601f4a0b84e312f10b9610e801f004e1d5403e941700b602044c383f507ee20445b884390c2a0b944b6805b131e0bf410e801f004e1d5403e898712f226041848af90f922542184c3490f9e1c04397892511e61fe44c982d109ce25d44a68a6101a22592176c3f507f21c9c26342eb965e2bfc16384df01a22baa172c21d12b10b6e01e94c4840b081439442d38e2e007c013808100fa18ec94642cf94920d3453d42cd87f60fd45cb4205840a209212fc25f209102be0578b00858f2cbc4d784e715fd087610e898683fb1bac0fe84ed09d62c6a0fec9ab03fa26da11cc2c7135208e44d342c7858e08e42728ae6858f2bec2758ae2857b20343fd82b785560a7e15b829f15f613bc58242b7935626dc27189a8855711941fc845d07ee134c26b80f50ae50a9e1fc83f701ea136a152c70d0e0229fa14fc4e709ca2c6a11cc4e109ba26aa10ec21d2ebd08ce3538398842300cc00f80270062084210ec64512e10846423897a80df01bc00a8ac080d300540348b52840b0d0c1988a6c84030e8c1c641fd89d21b9a0fcc6670ba5077612696f483af05a45ac41d18da60b1a0e7c263297d072e24396a0838b20441a341c3807a10120dfc7d30a9906061bd8180834f0114b4541a5854a5ea20d1c4732a89066638a842682bb123c30440158ec200520a3c089164104a623d9478822b123cb9f40f98cae1732073c4592f21038622b9506819f2044af2409f88b2538a03dc26524e101ce238979a80e30fbcb6e405b931e005603d90c900b6005443e80710582027a038c07100f601cc864805b002a21f453282bd26ce) (ReplayFast.packedGroup 6 0xc606780db006207ec05782ad003e037c59b40db803e005455c4031819e00cc00a806f055a02bc398801f01b600c2067c01f144900c600f89b500660ab400a806f015e119c22e8031051a033c58084e5004e2c5c31787f50d7a0a12018c0af055a185400f8033002a01bc3e783c1160206cc0d684e1162e00c416b8aec81bf18bc01340db87f60fe41c78389168e2d3454c40af803e00cc00a806f015e2052067c01f0526299a018c9e1003f0ab400f8641004d007e1fa83f7004e10e402d8027022e035c019801500de1f3c232845507f20fdc36d801f0062033c17784d301b602d42d58543013208cc06f82c701e62bd45538af10482285a079c6af09c22c1206dc033002a01bc02d81d50b4e036a06fc9a7136e137c4d440db87ea009c1fb86930875033e00f812c8063007c0968547003e00cc00a806f0c2a1fe42d0971f01ae00cc00a806f0f9e2bd45538aeb15e22bdc38482f90e5e24f4b0f401f80b6009c17784af0066005403786d50db60fd400f83f900620fdc21d80db098e0bb49489487025e4cd406780b502d6054c19281f6819f005402d814d014e058419280ce81b7009c1fb82ef0066005403783f901b6205c2bc85a70a66168426984c3030200c400f805b05de0354019801500de1b5436d84af0d9e0fdc4598455016a029412580db092e598c46588c9000a000443988bb01be119401883f7214203cc099811b02560c540d48a1d22220f1c86941a9ab4643f208dd097143a424a079d19d24ea439a06fc46708ca0d7c10140db80b600cc00a806f0db6119422a87f90a82058c0b680b481af0ab406b8637004d035e15680d701e602be019801500de009c40e8b3f05de25dc05740d7855a00cc00a806f01e62052069c01500660812034ceef2fb2232200ac0d301b60054013806905de0af2069c03300d2009c06b801f0062034c169845508ce00cc06b81a90e461a5c03480d301b6005408d8813074612bc02d812f266a06ac54780df05760aa4ba491b5128e0cea06fc05b03a6037c0b5904881bf016c1fb822101be4cbc14f41ab80b60ad41b8924a835300cc06b806901b6005408d881308ca11541fa83f907ee131c2a080cb240e1ee4269829e8237036c00a806901ae00cc233846508aa0fd41fc87190fee0804263854102de055c45c920681b700cc06d8b4b1686035c186880d2745036e0198069163e0fe41fb811b160e18cc06d411b80d200cc2718b1e81b713bc4dd40d388ca1154069854105d901a606b803307f20fdc2ad802705de046c17680db169626ec2738b0712ee134c2d0806881b7035c2ad802700660fd41fb805b087210ec02e807901b62cfc06b802707f20fdc08d82ed002a1684269803307ea016c21c843b00ba01e406d82ef015d046e019802707ea0fdc02d84390876017403c80db14f600cc06b855b004e0fd41fb805b087210ec02e807901b6046c0d581a9056a0b3a0d5cb3f002a1f3c1fa83f70872185453041a98066035c2ad802707ea0fdc02d8439023600543e782a50c2a077c1a7834d03520bccb0441a980b627940d48a4c82370fd41fb805b087210ec02e80791686036e30a805b03be0b0440881c50c5618dc2c283e7002a01a459d8b3316320ca451581fb03622a0206bc0d701b600cc06e81ab03fa005206ec2ef004d035e06d803300b6007c01887f7002a046c15482b514d6294406b946d01ba0d6c11f8aa081af035c108411b8fee005457a830d0746016c08d820d037d06ae0d58b4a84230e8c18687f707c907f63fe81fc837f26ec2758b1e81b7036c0198069101e009c1778811145a2cfa0d5c39b15e9069617e802681b7009c02d82e501b607f206fc2e123c5036e019801f0062036c23384650e36481c3af8357003e00c406f40d780b6007c01881d903a6035a096c3f907ee0d6437581fd163613743198b0481e718ec01340cf84de0c7c81e403380b60fd400f803107ee009c15f803301e6033c8648ba517461904148843d122e24ea067c033057e009c02d82fd00ee033c3c78210819f00cc15f80f3025a06fc0d581a5019e56340fbc05b21720c7c04c827083571d4c19f41a587f60fe499d412d804e0fd41fb843b004e00cc02d80770ffe07da079c0cf00b60dd40798807061503ce02d80cf03a60dd4079828d07ce200c01982bf004e02dc02d8077056d03ce85b8033057e03cc8649635043903ce02d802707ea0fdc079845d057e00cc23281a51006016cb8380cf03a600cc0138465006202c403b81ab025a0a9c14f41ab80b60dd40e981730efe1e2c90340cf804e007c01881ab05de087c06a80cf0efe51b210fc033004e0bbc0fbc2bf056d06ae013805b07ea0fdc1688033057e08420c0c99713ca139c4eb4033804e007c01882ef048e035c0c0803300b60264155419389662bb20c0c309004e5d2c019824705de0afc02d801f0062432406b81d503020cb444b4117822e016a019c0310066009c177801f048e035a08bc645123900ce184802705de034c019880910020d1c0198801101220143e783090e42034c29b805b03aa0de401382ef057e0fd41fc83f7148a06ac3d2873f087210ec2d5861500f2045c05a819309ae0b8416c419388ca11742bb83792c6e054c9aa41178a8e01741b5805b03aa11941fb828d01520b140b98a95022e064ca6581f7128622743d98aa306da)) (q (ReplayFast.packedGroup 6 0x3e4b2788cd105a232445d88cb116a165414681930d463f44028803b1ce24f8c03180ff0809064eb2788cb116a16540c940f982d61654b2788cb1192233445d882d116a12041f790b71fa24314028803b1ce2393c9f18063080a03ec25784b1042a03e40d382edaa3e422a0c9c3ef218e3f448629533007639c4727908b01f60bf20b5d4771fd9008e0c9821302d5006e00d80228427536c800416b832605ac80090c304ca120485086d7042642ec02385dd1576214c34c812f095e0c22109c6d7090242841fe964f03f310ec7e888cd105a014401d946f03f105ae0c9816b29b6402a0fcc8cb119222d445d840527b6106a0b5c193208644140fc86d704ca46ec02385dd288205ac42941f9a1425ad47eb41b389220ab41854193a14207e40d9821305da064c17a903e832740fc86180b90b2a198c3649643064a1e440c9432584d2068a17ec4af034d0bb686180892142165433184810d9254d446588dd2176011c2ee81a32c8604a442982670ec213dc27c84af27f254ac0a091b2842706cc0fc904304264414a4690ea842702248508213242e08dcbeb8441008e0eac2cd85ab1c01084e23d86630d9246ecb2185dd03461d842c1824b04ce42847f691a3236204042cd83b3042644e416085ab239a29dc2668be11e6e484c63a421382660d540dd88a510c506ce0fc90a105da40040d982f5217506ce86190a1090254d446588dd0b2a06cc8cf80470bba214c257957f148644c20d9d0a1090254d44698865119623742ca82fd008e177442984af2afe084c7f081b305463fa20d9d57f1fc2050477b81b30a51084e2409535119623742ca957f119a235c41688c9117604049f1806509ea17bc109872b0c961b546bd8a43226645040a0859685db0bb482142f5a91a430a176cd7b23a2468c8d89395076628ca0fcc1f9217e40046bd90c308f64284b2788c91176232c45a88dd0b2a198c24086c92b3e12cc00084012afe287417a814123660b0489941f9a18607e46bd900083f3428417690012c9e232c45a88dd05e646740a0847b0b2a12cc97e94d3080255fc29f91a509ee171489891ab2aa652ec0fc94fc85db42848d195ff11a24b2417691d0863f2f242d986d5179d0c661d997b88617124493d829086131d84a9542fda142234496491c11af60be6b5e91ac85eb17141ff94a71e290bce6bd964f11a24b2486382efad7a42e2176d6bd23610b9636682e485d753dc962851d00990b9613187852aed0b5e2c089ca85a7095c9d642d18aaa158c40d42cfa7e617140bf4015802a14ba077c01501dd0b3600a88e081ef005407b42c7802a1092160c01529410afe00a96a6857b0054aa442bb802a51d2063c015018d0ade00a8450855b00543a742ab802a55ca153c01529710a9600a88b6853f005493c4291802a11ba01ac01500690a2e5e786cf2f010a1e439894b27360474a7b94eb2b46147413c8710848f1e6c1234271a32e4642123cb6104965482120d5710473232c119d3c310e61942111c4b3080101be49088d111ce232c45a876b0b260ed40a487e90c3a186c202800100dd0886b84959e843f1954463421d825a42920fbcb5103ee1102108c27b000a53b2107c499120a5b1a106c4811242232c42281230006567a104c5cb2dc212620adc26b02b50816a7b95b480231d74192400f8022003a101c251091107de0fb955884030984aeb41fd84c2578a0fbc6d104c214e423c816d238e4fcc5a884c10542177c2eb86250d7e07dc8be85430e9a1fbc3cf41f78a7a55749f395cb22f907168568587216906fe3dd843e836705d427b9552836302dc8e341ab876a5aea0d4c3b5053501ce0448b51098205b49f98e7d00e50696b22959d0e1e51820ced4f709f6252ca7b939b24d213f43b68910832716cc5f5418382864f2a0c0c76f0cf64e3cb79416b8ce61a620abc6f50a2d05269c283b526c104b624c88cb129620ba093c3772c6d046e2bc878f0bb2178423b917d10fd04663c78477088e092c994854508d2210a08bd42b2645042639193ae81e705b4aac850b01bd03ae2578ed681bf02fc02294bb024e537c0ce8a8d01d6521c4fa80d481bb00540ab850b017e53a4a6f87a7238e11e402294b90a8215740e494fa81b711dcb0c949c81af54b49c140d38606543a067c11902921b1458440af802a0824107803480df1204b01405b96262072019c343030500c61eb881c805b0dc4134402784b646b200ac0151111007e4e496b2802b005402d81a500f2009a00ac0dd002a00cc00f806f019e206415680af0e620fe41fb92070f72134c11c83fb0066005403782ad015e1cc41fc801f019e20645a6803108aa119c06b869708ca0fd4016845d098e148432c80d32369033e01882ad0066005403780af0e621cac22a846701ae007c34b83f507f211741fb85790fea033c25784c70b42009c31786bd1166125c46688d709e243f4266910e819f037400f89b5003e2bb42708033002a01bc018845508ce035c00f869707f20fdc25980cf09a6168488340cf803e2c02018c0dd003e00cc156801500de02bc398805b07ea0fe422e83f70062134c26b80f5240e1ee49c484c7004e0bf406792e30152064c82140cf80b6035c00f8033151e0fe41fb82ad002a01bc057803109ae1cc490384d30f72117440c802705fa0fd407a9389098e169405a80990211) (q (ReplayFast.packedGroup 6 0x5fc8624299a1e257ac93441b3a16e1204094806f034a42ec0d9977b214254d42ca8d7b053204bc0a990b911a6219446488bb119623741d981bb0112422c41d957f218212bc27085832906293c8634299834a1204094806f217606ccbbd90a12a6a234496485951af6011452b824b21725af40a083b3218e0a6413a85e51a8a539c68a41b39af611ec0448481082a08dc5868371214254d44658845036604bc0a98373233a3f9c898956f2352293ca3191a486e71204a9a88d12592232c4228fd1043255bcae880031cba46dc8998a4f296646ca1b8cd7b008a057c52b824b0d1e1a5485b892111a24b2485c8fd1043232f414d83491c610daeb389298841311d40228089082603e425786690a5213dc14841f591ba252c1aa406fa17e07d4094806f041202a41fe841507d657ac179c439179508260d281f500de04a410490a107fa120486290b72bd6577a104c15f014e2e7c125848107fa0fac86295eb124208245b588cb0a4a5baa0d2c129218501be0fa808d082a11eca1782fd06d611eca1790a105e611eca1790a1090254d446892c91af6069433190b921820ecc126806f0532432413a85bc86d7536c85b43479dde4752111c5cb044506fe24881be83eb04a40fc81f5220907e67498fd083eb12048928fda836701144e180b72b4d04a604684150c2a0bf4094942f08f65dec1b891bf011a105430a82fd025250bc23d837109020fbc88381a5221e2bf484d84ff0b1a125c46588c911ba22d4a8f88bb0c2a1204259959f0802149c0008419099616da0d2ceef119222ec24083468253023420a861505fa0dc409480ab2872057ca4891bf011a105430a82fd06e204a40af94910902069401d959f220d069604684150c2a0bf41b8812902be52447ee4129890206cc094837103ea1a8c0d286c907fa120420a81f8834b18540d28fdc825304a424081b3ab5642fa094d0bb03ea0dc485f88cb011a105430a82fd02be12041f790c51af62aec23a88dd011209ac33186c90bba590cbea81b30b1a04a422784f712fe0daa0d9c491069e06cc3d085f929e50dc685f808d082a185417e848107de196c24c88cb2b5a0dc457e90c086e312041f782ec86d756b4a8f909686c3252ca199427061d0d5e3b797332d290d3e24883568443143c14841f5811a105430a82fd03ea08841b5942f08f6477a110c1f5011a105430a82fd02be0884a4890c48443023420a861505fa0daca17847b06c20d3c0fa848121e2057c0538b9f049650bc23d90d52ae2232c439822086c307d404684150c2a0bf41b5942f08f6441a1a7c08d082a185417e815f2ef20daa0fad0c7011a105430a82fd02be01141a780ab0a02027412590bf03ea195c33d876f21710d3e1b090bf06e242dcab888cb069e42ea1b8c08d082a185417e815f2ef23f421b6c4f728290dae7e88361811a105430a82fd06c2431a1b2d0d315fa42321b0c48107de42fc330858d241a54e486084ff2e4106960d2956c86b70f9c1458bc4851f0a3c7504359875e54421abc50f0cd60a421aac19d077e1efa1a7c873129612041f7806329ee4e6c002851b2b390d36b5e908e868f4e2cacf433f807658f20d2c03b090211340fd81a486775af48d9419d8ede19dc0ce42fd80464002038cbc9179e1b542d8402380460bf4038432d83fa5f8a192c0b707490c6632a816d2ab213049f98901049650da17ec2fd0632428407981f086371244282847901120aac335816d0dd2557218cd0a108f20224155866b0caa124428295ff0617232c4a586e925f10bf617e90a08397072c84d43098cc6515a17ec089218a0afc860925b119203cc46281cb21150846054960a83e312041f790c121164c0c92d41ed84ca4312038c02303da431c8508071217655649f9824b2a2501c68639571119622d443996b51fa2471c05490b700e212bc108840280e35564125816d0cae11e424083ef03e215e424d88cb129601c427b92f883db07b401142f5a1864704a468ff2859b0f9c1458f2a83db07b486241218b120482145c31923560edc8ce41eda1425564863826704ca037485b90b910f2422a028c689114d008e01180512001064614680b5051503fe32d825501fd01460c890c5217e014423a90a10b2a120486184371c8e17140f695df216e02a451f92992172092c32d80fe83db10dc1a084af0b2a422c09a95968323430c86290a1217e01440c885952176593c85b88cb0152237428090b909661efa0c8c5950902126c0c883ef0902165424d92c71195064646588730902502c17a908b05fa115c86081912172431cbc988a0832300fc04490b902b222849fb80bf29be0c540c895a504a2568c11882cd05d24f640f6894885fb00fc04490b92182056445080bf014a0c5418d835f2b4a092cad180d527524f640f680c685eb232c24083ef2aa90a9e06f8aba81ff1dbc02384750682103c25785c511c61efa028d0a1217e014407f8fd0842b19b4148419d8ede4e0207fd0c52c9e232c46e859507de03fc85d819d2a66422c51f9421217212bc3df419dac9e11d446488bb119612041f790c715e64304248865b29ee547c27b908b147e064e0a980bf02d7537c15340ffac9e233441680ff0202019485b964f119222ec9f1848111960fbc0ce40ffaa96001485b964f119621cc03140f98b065f54a06406384f653b2028d0a102d6) (ReplayFast.packedGroup 6 0x4304240858d092e232c9e193fb000255a4b8e8314859f02ec12390c10902163424b88cb27864314327972106ca4282123c4810176008c2c684971192231446593c32a5e1334afd800102ea023cab4812f028642847e890b9015a0f64bd941cb815a0c6205dc0230096120485f81cb2182047486284770176431c3668663058259cc84590b904a604dc026411d89020fbc49082570cb6232c4649143117e252c08e88bb00024b1433c84190e8a17242e385028397008c02595c72a5e49844658001218e4f0c16b93dd0496094c8628477039642e205dc04b090217c4ab893fb1196232400093c31176023c20b812f09920b3c850813d0176091c85c42cf825e11dc28285a31b1202ea011d0b7059e248446593c310e6008c2408877049e51a432890a12cce013400081392a5e064423990c721820b048454023859e008c24083ef06f6469c49088cb12962c84175437b859e12041f7892111964f0c43b824f28d201340028143050e43121bcc13723650b3e16790b70902248412791432a4201344648001025e22ec20c952f099242fc05dd0bb218213049f985050bb202ea167c02309022c84b3382cf1fce468c8d3919f1242232c08e94cd22610b3e85f802316421204b3390c5059e42ea1b9d1b315fa423a17ac4730db2073ca9f8a8a844f12e4a6b87b7102620641ee873a832344d457e91bc810f050c026404b85da064404a804b188e42ec11390c3010e3f42113c04b218642ec7e8859b0902125c46593c3086e2d441b290be810f5234862404ba176064485090c30096021c01c822705e9021e0438fd08097012c9c883730072548c113824b27ea04bc12b84712182431428285a3288254fc29e4373a6ee3fba025c04b241a3f42025d587009654ba18cc16307b2154a187cafd2121090e26095da8323064485b41f9ab3e43420c8c19105d9068eacf8b6283231de41218191004640ea0c8c243032246a412181f9061e3f9c8d18039044e068a187c1f90632090c24083ef2186468ca4691a70cae497c8ce858d0c9e125c89888cb02aa4e7a0fcc31904860c3c1b991a51fce311c0fc4373861e090c9068fe6861f0c3c18cd19f04870bb40c8824304824702121c2ed0322090412142f5a41a42fc18c90c08487430c12191df0eea0bd2121c48104ba090c5778ff3000210dca9791d716a247444c8864f21422bf489f43719f8a5234808436584ae4e320d1cc47241a5dfc1b290a0832342dc85d82ed0322068c187d3912185068e8618fd10072090c11390c503464db216bc48105ad06460118481218642fc2c6849711964f0c18790c106323f44a468437218a064432797208633311cbbf8315ae424282187d20d2a5e3f44000948d1b42431217ec7890d2d0bb60119000853300e42fe42438902080e01c8aee83f34ddc85041a38496068a0f7c14303dd07c633185bc81d7126c4658b67061e171407541dd84ba01320e5c79b152d06ce27c857d1e923bba0d2d067295d05fe2ca90a082530594aa64123814e01be94c80cd04d5008e0378045004605fc0fe80dc804701bcaac824b02da471c022808d082a008c02e81a5025242840d9817f03fa0ac417e86152ada196ca9385c50c324fcc091412982520114037936f216d06ce04684151d260bf2011c06f238e008c054817f825242da011c1b302fe008c7e9806f27e61714aac824b2a51008e011806f2ab2471c046841507fa02dc15c82fd0c2a172c21e83eb1ec506ce094802300de471c0d980a921a906ce0118fdc82ff01bc02293d326de3f9c094c06f2ab2092c0b6808d090204a40bf849911a2232446692c9117620b40d981cb2f422bf457990ec836701bc0bf84810932232c43991e70976130ca5e83152f4204a4aac824b08f206cc07982a524ee43ca0d9d3d31fa505fe0379559049605b4046817f1242234446692c9105a06cc0e5c4152142017414682fd0c2a086411b8065053606b42208cb2836705fc094806f21764ddc90690c082ff12040d284991196252c20a83ef00de008c094817f2142556412584790112023417e861505324fcc18c85c5294a431c15581f0834b008c862417fa7a63f347ee8fd326ee12649818fd8825351dc7e8841500de4f4c011808d09020bf424c88cb12964a048624123887a44d48d681331965008e037802300e642ea011c06f02da008c8508045138642dc03784810932232c4228873008a5e3c06e8089211642e4a3190c103ba0afc8634023804601bc9e981f92185008e0379473217651dc0378415011a185401193d31fa101be094806f217e12041f7812329b602a4280817f2ef64a64a0d93392142092c0979535119623240d281b323690696462894b11ba165424083ef034a426c0e584ff2a3e38fc18b910f0a56195488d82430ed609d49a7911c82ff02a428094db090205fc8784123a1760804091848108ea54dc85095351196252c46e90c5034a42e20d9c65b05d9048e23a9537214201146bd89c304ca04bc0a990b9090254d446588cd105a23242ca83ef0366048c84541b39f9a13fc71f89fb0d9a3f7a094c129217d06962ca835482472114a77812282ff04b486d4129a16e0694240812900de06cc85d817f2ef64284a9a88cb129611d4022848107de4314101865b24d2431cad8951f0b8a430484584132faa12f4152417f88ea105458685c5216e))))) (q (q (q (ReplayFast.packedGroup 6 0x198c011823705b602cc14f86cb07c6092c0c490c1057e00644ab9775233e46aca22872d0e6a26220c4c24b0906126446593c327ea04bc1f490b9031242dcbba89571716519c85d43e984b204dc89843e3a6da4f0c9be90c885b700bc0e78023046e1584059829f0d960b6c12588750f3629641f490c9119642845af965121810b6e01c9143216e120cbba90c112ae0afa14fd0b72eea2e52011c48f08ee00bc33186cd0d020b6c011824b2e6e2a5ca2387950f0623a414f85d929ae0fdc8be84b9005200645bf84ad083e4bacab04023805e4db49e188cb07c60a7c2b0908b218200245af90a1004643221f1d0bb05b71a042b0847705b6092ca2385c52932422c09b90b885b700bc34086cd0ac24db441a93c3211642e495288cb026e070c16d85c521920f8c5af90c087ef123c23b86632926517c2f0917c853f1a043668663057e14141f183f7005200842f085d92c4a0a7c3c196c08047091c2f085d9004645f400c882a856f198c23b8291056e54ec12343f9a6f2444a1fbc3e3057e00840148505091e198c23b95110d821f04302829f0f2a178439184430a76155c94d43e3857e00ac01080290cc611dc34b87950f065f1c14fc5050dfa133c94d84ad0972110a0e7c02f1fa242fc8008001217a00e401783e3039e02cc14f84830afa272c12790b6853f0fdc11b90c1216e5dd45ca86cb053d073e1f1848f0072073c241857d1dde272c465824b27865dfc33190bb211611cc1c49446839f0f8c86081cf053f198c85d90c908e64e1414f88cb2ba6422a0e7c03903e209d433190bb08e60a7c0e7908b07b642e21fbd7c321750f8e01c95a087670c441d943c1899e4c321d9c26318810eaebc29394873712bc0b9cae922dd0516ac583c0805f0f1c01781730112536c01f81450ac25e3c15f90a1024342dc860908b024242e20a2c02f078e05cc1cd90a10cc611ec044861109ee05142cd849f217e422c465813529f1051601f94db08f6051416090b72182162492d88cb11a642e485f88dd10ca0ecc0a09375272606ea1cdc3c702e642ec044803f073610cc1d5439b8cc611ec044861129b6562c02b8aaf0866129c1f1929a82e70f1c0178173073640042b090a107d3422c0988df905b64f0c465938321910e6e0b990bb044b533c1e3417382e60894172d001125e42fa112c02f214105ce1e3802f044a05cc1cd90eb05ca0fa21cdc39b05ca42ea1cdc1730b2a0f1c112802f073642ea0b9c3c7044a123c0178663214e3ffc85581af008610cc1728fb702e6273c1d54225a1760f1c01782e504490fd6020808a87d3166c1cd43ad80820eb21cdc0570cc611cc0218aaf2a8e10cc98485d92536222c0b981090756253c4ec80b50b6617943be82a1152d08961cd88a904490b961e3958b00ae00bc2398aaf2a8e10cc2ec929b02ba042417280b5287649bca0043ada9a2022a1cdc48f00ae198c2398043155e551c21994712536129ca6c8a85249213540b982a385c24ffa112c48f00ae010c2199325253653441638433091e198c0d78173139d06be23983892a8d051601f82a281df410412991ae805f5a8c1e3958b00ae0eb41f4802f2ca203bc80090bb007a4324860859909065c2c5a293df049612bc2e29496805f0fa41d69001005e0e6c18a9731217503be3cd81692ca2158412386cb0b4e0f5c6358819103a17a494687bd1eb606bc0f2402f878e0fa424780ad00ae01040868163276e051411293ff005200bc05e80ee87d30eb41f2d001217e2d9485d43d982861aca113c2690d31008e12386cb0046169c3c785e1044e2db21d6c3ad07b20f1a1f1c15d07c34b041eed79f046a0b8426a43d988e6551c557843300ae4a6c2ec848f021212940ae8043291a04347ea979f046a0b8418184d5075654143e095f50fc90f1e00090bc878b000482043c1886650eca00815d24dd0eb6000945521790ea6b74970f11b50b6e12397370b8a092c16d43599196237408e40e18cc61244070829082a305441c240ef821a010436683d903c203bc1ac945a81a704349f984c102c64f5406980d8874b1f646b043a38ef603621d0c58b2d050e769e980f2873709a4b9b4399947609a20a6c0bf029a4ffa1cac18f0f850e4e1ec81e0872315ec42e4129825202dc98f438facaa0e36be885170dea17a21b9c3731f8d030606080bf0a2d022e04580bf00690e2ebdf86c082af0ab40ab87a08713022ca6c8290870716440808c6486f711ec2c18f150e3e0ab43d04373aeea40ea1b2d003063309348024315849e01f2143c13f27ad001612e93c301220014439894b2736568c19e82868613050c8ce42ed849e5c4a175c31d2aad0b5e86f813906e5018e12796668017002c03142cf850a2ed2123c4770d960c22011c6cb004508862e584b32b8504762be9734817713fcb77404b8cce0882000c00105d9008e23b878f0612169c2f085d908123652000c0011252008caa7813921424834b9090c08047000401c804b2ba2548cab790c70046198c85b86cd217e59cc43a40238002012c906811d2189000605d802309020fbc2c6849711964f0c45a94112176091c86082cf08e6000486386cd05ae5c8409c84ff0126092c4fd42d780460004863824721820b3c36680bb0902163424b88cb116a504485d847305824f0c1f790a10c024e34125971513f5000605d804b048e) (ReplayFast.packedGroup 6 0x1e6cb39816904c60f4c1c297db28da3d120f7c7ad015a0a746004127824e00440f7832286734c1c7d34323853a4114056907f209507be093801103de0a7419191b3222212148de803d239a164c1ec4323815a41fc8e091d1059300f4b2f429d815a1f3c46187c5260e5884a0986f102924d3416441ef824e1f3c1918338824f049c30a801121760fb40f78485012a3f1c8229043007656ccace829d2c8907be04a904a824f1f3c0938011067207bc24f88cb11924f0c1b1904b208a5f64821436390ea57720f7c1271dca126c46588dd235a46f48dd81ef207d0ce619c837b07a60044983836286f70f4c131833900220dea19ccd7b00220ce4461929f0382077c8f281a68673004419c8151073e0b8e239801102923d145a080b30f965f6c3e282e305ba1a5c37c8757251208d4a38849308665e7c924973a82a311cc13183d30d320f2c34e85e11e8a199c39b891705ba054219cc01106720e940a488c303810ce61d280110672230c0ef8127034d0ce600883391e8a1f2c3e282e305ba1bdcb2a860d17190e9694f839f80220d0c09385a903510ce6008826307a61a64b2a87c5250e3d1219acfa71b6e153c7c743338666335472183351ca50cce199834b06723b12199cd0d066633f21ccce850fb2396a1c7c38d156a00521c6c02f071a1f8c3ed8fc0871b00bc7a387d71e850e2e1a283391de50e267978f6f0fb23dca1bec23f1e1d0dee98584b5259d0d8e8f285a9005d0d666ae83a51a2d00d61be803525b61d7a1a1c7cb0f8a0b743788736867b114c230433797d62ff43eb8c0086635dd47f940c98fbe03220f8c7cf03e10c861b19316861314643a5430182de136217ec66f17410b6e2429692859710244b940e78866039a160c6f30dee1e82147d69f051e37ea15fc5370b5d0af605a8bea856f414418491ee855b0ab48ce824f20b10ab6126825320a10a8e0598bce853f074c0ef8540806700cc5554295abba024c09b9152804307c40104281a1da05ee853817b212109c602b815d0226020a0d3cfa3034e3e92123cf3b1cee0a5470d41f18b3e465c2c3918880d701ac2c496ac83832ff460087d117fd06a67d38fa50faa3cea0a8c3d302a1069e3e88fa682932ffc5fe87df178d008e0ae8022824f164c2c39102824b345c65e829319d500ce53980331639048605f94650255041e1da8f3a81eb03d479f8f1281eb03d41a183371dd903d676083311d9903866698bea804b46e4070802520ed03860a1813722bd01663dd85a5103500be7d38fa30fb23cea012c13b2051008eb29805925350086844827080230f1c010808900460afc23d848f2926141c0088281057a091a008c0211af600bc7e88021011211eca498663004659040178025002208dc15f90b72182120c24c90b9049a049a060d25b2baa518a012c08908f6524c24782bf0cc61b341328a972e6e4f0430297bc804700846bd8001217a008423d802305820384012802f1fa242fc010802301c200bc0ab824b020e42dcbba90b902924322011c02f1fa20084044847b292613dc24780230d9217fc1408b690182099407a9447152e24dc09787610fe218fc16580ab024242fa060c1250049008e85f80c10042008c017815700422aec097808908f6524c27b8a9728a21d84090c1210a5649f485088cf24b64302011d0bf00420994017823704960304044847b2926008c00890b72d96049ebba88d1259242e40d486cb024d04862be859522dd0306060802f00420a7c0ab40c1a17e0084125802f053e022423d9493091e011409090a102be069c1c780c129ca07020d3c47b255e092c04494930cc6069c36581c183823bbc9c291d88383234496481a9a16e42e40d490c8834f02fc289851502be011424781f12d0e0704af781a682430684521812083535dd40d4429f811211eca498265288e073c1c74281891e198c36485ff2f79082e257820681c311ec331808909220a441a786cd04ca0382103c3591ddd041e3658106824f2e546ea8df3013232f419a832f067a379c6fe8e310602049a012c08908f6524c247866326861b241034023804a008a092c08908f6524c2898515091e198c36485ff2f7a4c340928f1483e702dc2d58cd3179107c64a38953064104963c4812528c9055e022847b14ae5cb405040e181c207ca083c48f0cc6022423d94930a1a0d3c0f887bb0d7a1b0c30282810dfa0e7c3c488150e2e3c52060c2ad02ae145c0608789094e041a103c5ff040e082c1c54207891e17fc5b4842f0eae259a0f9c69b25da59fa012c08908f6524c33181532842073c262868f28ca07cc30280252ecd07ce02385130a2a144407c80c11eb64924151846c839f01140a98a568047123c331808908f6524c1c4837b0046049624786050b8607cc1c540f58112123c33186cd08f60994a49967f055a1a6c38e87a101c252444e18abb2292005c07a8517071a12a4b6440f58e3a123ca3285b91eb64bac9a28ed901ea04920c4c7cf0b51008e239838905fa5192010c001217a40040e78477005e198c01186150d925f0c01081891fd602541cc4189839e008c24785ff16d21b2433192eb056e00bc01c8189040d00862ff848f16d21b2433192eb056e008421784772e6e498c5698783078255d20c4d34304ea5f0c30a85610d0202548d683db2269008e0178fd12186073c2b0848f005e)) (q (ReplayFast.packedGroup 6 0x161c23987cf00220f2c07781ad03721e540db85370e6a4fa40e487cf0796077c0988359236e0e2c1a2834b06423b3a0dbd451036d06e6008808f0b0e030ca2887cf0b5206de0408e76835b020473b8ba703be5e8a0bdd7db260e590a083c00128a2161c0838175a91a3fcc24197f881df023c0778175031103be04784730f9e00441e580c301de05d6a3990c281df0004a2887cf02ea51042ee86670d32510c3d0940f0e2a03bc1dd4175800251442c39211210248ac919876b28aa13e40a188a300723fe2061c5870f9e004413180c302ea1eb42d8805e82eb030c04784730f9e004413183cb0b0e05d42d8828882eb0004061808f08e61f3c00882630796161c2d78b1502ea510432a95b3244610c47ac41758b0e2fac1318e770f9e05441e782a91d5a05540d3835d06f905562b892cf0bc21a620a8c5871f4e1f3c79d81a9005e1f543cb8737062631fc8b991d1026706b40d941318f9e0e641cf40c38b0e04c4008829d011e11cc3e78263079616a413185dd01861a62098c08f00220a7423987cf04c60f2c2c381510b52030e1e987cf018600ba083d7bb20d5030e93980c30765023e083808f0f9e049c06b81310b3e0ffa098c10701ae023c09387cf0b5e167c3e783f6820f035c0478131024e1f3c008919522ee041c0bd91b307ce0ed406e91b3225209ec77994ab1d45041e0478127026245dc3e780210b5e04cc8d983e7020d04ce6bd80d6821f09ec12782332739035e098808f01ae0044888810f236604cc9c188d125920554b5e905482ab04f4775410f802204c404780d72222043c3cd81552706232c46893c3116a4b241d0905504f60f64b1841558262023c0088132821f049c047810f01ad04ce83183c123d5043e3e785af0b3e0af206bc127011e04c40089033232a45dc8c2824f0cbd023e06b868d01ae04c409387cf002204cc0aa859f075e46cc1db8301011e06dc097813d017e043c3d381750b8a12148d983b70b3e4e0c4698865037203ec5258fc900822a349ff41b78262055406b81330f9e049c1d791b30b3e0edc9c188d310ca11140db408fa36641ec01e813d06f6023a180c3b70b3e418c9c188d310ca0d8a0aac13301ae04c40938011206646548c2803d090a1bec087413381ae04c4093801102aa0c048d98379074a04f40999020874b3bac8064379876e167c831938311a62194140968486030c0406b428984c61e6cb3f84770f9e14ec0d3828903510c06131830082ab40cc8ca9185224212142cc803d07b60de435940d78262004406b8265039e35ec02291b3138604bc888910320be13fc84b40d78802049c3e785af004204c406b91b3076e3cec0aa906f20c605049c188cb11ba12cc29f415597d60ad41298e7681af004409881270f9e00842d783a508020fec131805f01ae05546a2906f0f521f3c2d780211cee2c54242938317d6232420382a91d5a1a9411f88931e1e14741ae8fa481af04c409387cf004216bc1d28401080a00f406b813f2399101e3e78f3b03520e340d6937318fd10168319215027e05546a24401824e04c40089033232a4624b2c9184874b00440938131074a43b4806803d01ae04fc4ea43fba43241ec497922e874b1f3c0109033232a46248c29121007a12141d2417b8f9e05ea1bdc83710c20d8e222968480bf1f3c1bd8fa707624c1cb108b5d00be0b12133d7d9106104c6098826706c60a342c381270f9e0fec1ffc5b1070f0e1c14543fb8262099c1b1828d0b0e049c3e785af07ef35ec145426787ee1eb409383630262161c3e780110b6211ec3e7837b1f4e0ed41e5826721490fde09383e9802242ca1f1c10723050e8623b803d2bba566c125812f0d3259fcb094363824e04c414685870f9e16c415e4131824e1f3c008813106c600448d4417b8b620e1a098c17b0d1a04c409387cf0022404c1b1c7ad0b62161c3e78362870f11dc1c3417b8262049c3e780110b5e05ea145c3e705163cea0bdc5870f9e05ec3d6836282f745cc0bd84830b0e125c46588dd221212dc873417b9af6404a098c17b024e04c41d087ad08ee120c2c387cf0022126c46593c32bba092c1f143db84c600f424d86b3119604bc45a83da8743049c0bd8131219a120c2c3812707d245ac24d88d310ca436c09e83a102ea1e9c14043e98f5a11dc2c381270f9e004413183e3879623aa098c01121e6435c01e84830b0e0044859849b0d66232c097813d02624f0c45a95dd04960f6c8a89727021d0f6eb3c840715150f661258300875f16c4854417b8b0e049c3e780110b5e0f643d68fa70f96513446187c5260e2d741a186150b0e1eb47d383af1b6e023415e83db012a05ea1edc6f70de202fcb9143d9824e0044879801122e624bc8e843c19dca0bb490c43a582721aca1cfc3cb1d110d461a883450fcd0d8e1bd8fa707624c1c3508b5c8357050c0d94127a1820d8c2c38483070a35ec0d58127216d06ae24d88d1259206ac85c43858022431a1b1c36321810dee7d388c31e750d8e0088127218e42dc80084830b0e0c8e11c849a824f5b7c09341ef9a4e39941a2834b1e6658e476a4127a002049c30a80952175049e0088127053a42ec19181ef236600f48eb8485108107be0f790c6864700443e78127217611dc191829d2182120c00883630f5a110c7b94363acf6599a191d7db0f8a4c1cbc6429d8f9e) (q (ReplayFast.packedGroup 6 0x53dc0e4836d2129038633e83bf06ad0016241858103f5000e8608005000604c48508589090607ec850925b119600042c4848320ca13e4a7b85ab1629000e00280e12182120c12e8001026242842c4925b132226e446591c500062114b8194cd226d04c600280e100ae10cc05a943b028a06ac16592c10262551a002d0c1000a40020a4d789029104c62298428815f10cc02b8043015d038686081310b0202e4070848303f7413c9f94131826207ec826411580ea04520fdc005218104c686081fb00024104098823706e602cc5ca41fb83f608142c085a704ba39dc1218272840b120c2c0849b13723fb44658007258d080e9cd9269040a04b4384876507e60fc455b89b314065014bb741fb8906080a002c4830932232c0d0825d009a450c003800483b3054ca3282a6838f08dc5c241c188a62aba0c1c143030506a605381ac815f59dc2298429264a2a1405781c1094a06a476b41c1a4920f720c1cef1030500c62d38793006106e66ea8e3b0526396a0dbc26d148d06b623a8aaf2a8e051416541ab955e114c021843308220514bc441a98dea5f02010c02117d5069e21b81992f3e069c96085672e76114c3118e46834f010c557841108a6501c992419980ae10dc31e86311c56391a0c4d5c5021a5e7a0bdc03910665b2a0bac29700ca09e413b80fd28110556af48bf482a322cc176922682934b0476b4133886217fc2478a27074d04c621882a2820f02dc070c5ab01c10416723958b05962aba077c435179d039623a80b72f0d034e05a809784da2e9a047c5e7058d017e0b3943e805f096c3b793b8802f023c00b814901a5005e00887cf002e4c1c2c38fa70f5a023c06985dd291a1d84017800117d6017c05c97c90b0642842578387040e488a02fc0110f9e005c983808f01a600bca3980010b0e3e9c3d685dd0ec2004402f97c90b06082c911405f8022161c7d387ad00be2fac00087ab0ec2025cbdd906b241206ac91140978f9e025cb1a92731e760b7c16e83111c360a4c1418eac81c711ccaa382cb2575034e00b808f0f9e034c07180e50d2a4a6455d81d5057d039602388530a6216a2071c0d30f9e16c406980110f9e005c98380e30f5a30040ed8c91026216a2071c0d3000200443e78017011e038c07281890f2a14c439a92bb27d248aa072c0e301a600443e78017005e06243ca873527d208dc90083311729038e07180d3000200443e78017260e00bc04781df01ca03bc3ca85310e6a57dc95d868723ea482424983b5071d03be3e785a901a5039601780b281c7034c3e780170f3616a2069c0110f9e005c983802f0b0e023c0838beb0f5a034c07180e5008e1e6caa6837502a1038e00880a7046e386c19891a881a700442c381070f5a1f3c00b9307005e034c07180e585160f9c1f1917a81c71f3c3cd87970e6a0e341ba8d4522e6474409f904a81a700442c38beb0f9e005c983808f01a61e5439a838d038e58e419a8a852bc1034e0088587005e005c3e7930700022fac08387ab0f5a034c0d087af0582039402e96291f460e340e381d9132a58bc6db8c7f0c1a3ab407182ff1f3a21ec41e810481cb1f3cb148fa3071a071c0ec8995047636dc63f860d1c36038c17f8f9d0c3607eca2485f681a71f3c3cb8735012f0ca47d1838d06ea0dbc1ae81c703b2351476e8f0f1b6e31fc178870701c9005e04780172c8600443e7817b0bba00bc04b85b10b5254fc2c1890102d2089a04bc0012c8619542ee8699291a161c3e78011162a2fac0d481a71f4e56cc3d680d3012e0f9a069c30d2c8611a4239829f24464e8ca0740c380024682040d467081215d200bc5870f9e004404085b10022023c2c38081002e01cc0c440178022023c2c3802f01021f3c0c480170186230c17140c39e8a077c0e040818f9e3e9408380ef0fa24a7c7d1405f80025eec8fa402f8b0e023c3e78011018600bc02f85dd02f616c47d387ad0102034c34c4081a8e6177423987cf21ca04cc1c68337056a0eeca3d80810e3e160a099c7cf21ca1774a46858708e61c54b1a937328f6092c13281752142418483a8fcb076e0e0a02fc02f0b0e1f3c008805f0f5a16c4083405f805e030c3e7801100be4c1c2d88587026605547d1872d218505563ca87cf0e6904ce2c38beb0ec21f3c099838d056a39dcb1c8edd236e47441a581b282670b048728761122e1c5496781990dfa3b741898f3b0ea631fc787832b230604cc907405f8022023c01785870f9e16c43e7810701de1ea40d3830d03720552017c587011e1f3c008802f0f5a017c0bd8fa7029351cc0c4405f805e1eb42c3805e802f023c23987cf00222cd494397e10e7a1cd457295f7067a102c17082df0dea005c22084d52a8210ba083c7cf1f4e230c98381ac80bf1f3c008805f020e4c1c60081db19220624098c7950a621cd47c484ed1f81041e008805f011e11cc3e78131036e041c46187c502921d5c0ea84c10a8506de1a18b352fc230040ea8900826300440c4805e820f30040ef8f4480bf1f3c02f8339037103be3e781b6805f023c008802f0c2a03bc125810681a72fac15a81a8805f023c2c384730f9e004409880d317d606e415a93070d125f8401740d38262092c04794510186120c2c380110312412c24d88cb27864db40698ff283731f3c5f582b5036f06a40d6c34316b904c604794510186) (ReplayFast.packedGroup 6 0x1643c685690a3e10a4217837700f24fb40dc409b80d21694012816100022bf4017d093027216346a2402580d22bf4086809b2372000401793770f4600948858137287641b40c8922c826f44743b78d5f03aa16347d2402f81364474017809b000246e412d8137035a41b209bc09b2372096c0348afd021a0a5441a92a52216058c87a909f007a019c09b840309d6306a017c09b005e421c90f83d12cc900be28c87a3005e46e204dc1d700d2026c9bb90be83b704345ab8beb09de13942758bcf17fa2f8c5ed864708424eda0c8c25b0286497c224804c813701a42d2810d0322401486d91b504ba026a0c8c0690322412487882590b4a043404dc26f1cee026c621419183ae01a412d81db032206b61398e61086a06b4af4903e8323064412d85a5021a04dc1378e771886335427581631eee43aa0c8cafd2032096c2d2810d0a8e09cc73b8c4309d63ddc0c841db800240240348afd0002424c1a9813703b9075e03485a504e6076c12f81d683b756fc0ebc58d1ced06de2d280a7021a057c0f583d7014e00fcb7c4189891a4c940c4954683671234020810d03ca063448d960d01b21c6428f419987ae05420adc1992b090546086844a80d3000cb518003002201a408c815107890466086811882a3000c0348011021a0464061815b00020044086811902a1056e2418011021a04642c0849b119608cc0fd411988e652342198aaf2a8e5e7c02b84bd0bb24934216951501a70b9c1f0406981a6401c069800300223a0c8268069208a160424b88cb116a1e3c2d381632e0a545caa1406981a6403400180d30022404c034900a81a7034c85d80030022056c8ec85a72ec604620d5c5a70231056e00184830b025c2c24b824b119629643cd878f07a1034e0ad80030022034c8ff91eb2cb247da069c0d302b7000c008815b048244420add70d2175052611c849e826300048f94107ab8e232c9e1865b03564f72001c003216d0416a1d80570866010cac5810508a6052421440d3a19a0b248d140af815e116caa38433008602bc08b80cf88c616e4992406f800246748f782b7004f1dbc0d94003800601bc8df81070262034c0d8810701a601bc00181b7004e43d41948167034211e404685190b4e075caed879307ae00c4284850710321c6437e815b13920a143e6944d1d7233ac74e8d850e8e033a0add5db0e3211e40eb850907ae1e4c2d381670f7a0c9c1bf80d1060e079439d819f2b9a0b9c98e4027800601bc8608107004e09ac2c0815a836f041c069847900de000c28581b703ae470a0dbc00300de43d408381b701a5056e73b85a721e904c6069810727a601bc00190c102b62dcc125839d032e0a0409889c9050a3612098c1db09ee000424190e92b1604c20edc4790112120c2c08001093643a4465958b0c22252c32a95eb0cf1056e08380d327a601bc001802702b6065c140826b1af9056e069803f02b6041a069c06f020e000c860820301a6076c101c25d207d076e8e185a704da076a037d0c5040601bc08390c90362041c0378167040611e4860848307da169c7e8803b2b3a196c12894c8840701bc08393d32182120c1f682030b12496c4648205078e562c8638657041759bc079908a840b57a472c4203a7a642820fdc001239501be860806f200107ce88c958b223d076e2c08e76836f059c23c85a70a16523a0d6c3eb04e63a02083c107218904c61f595eb165253c2083c107000642ea08ed58b21e5041e85f96c3218101be241803d1679000e0378003019300048e440b980024882037c003218201bc05c81ad014e533c21981b72d2d02e60378003218202e40648431068204c421885811eb2169c88e40c980de02e400190c1036216040648ffb0b4e041a064c49f119a20b44688823098208dcae0810700ca169c0a5923c817301bc00190c1017210c40f984310682473c2c084af15d23bbc09788cb119a506c46e88d7095e04742188615223a2b547ac95b30392077c3a18da71e5e0e440648f6f09e21fd4b7240b98006430405c85ab0b02041e11b95c11c3502e600190c100de160405c82372b82041c70d81db0392077c61e8d731bfa430c5118581093e2344411814b095e10247118581093e232c46e91072b66081c1c887430e1222c4bb7414b8b0638442e284ed0c3d02e6ae0888e80df01bca67806f2742052c00180b9020d052e03793a1000601bc8608581046e57040a591e0836f15f42c4918c828f5714992406f80de051c00190c12092562c8e78eef119608cc8ef414780de02bc0a381b680df4304001806f0906412414c8ff0820f08dcae08b9480df16048604003878e01bca67806f000606b40838433014e5a5a083c1ad014e334a037d0c1000a041c00190c100de00048e290a10b12120c8278583095e16ac0fd406fa182000c08380010b0243dc0378483209e13e4241849b1196252c2c184af03f6076c0e481df040507ee58a8f97040e19c4ad941ab800e56ca098c0b7283614ccb7341078006041c19281072742000c08390c1046e059c55d824b27a21464046848304d60ca42c0849b11a24b240988fd08297169c70d413183425dd470d8cbd0536076c0e48c3d1ae60bdc2d688ab109e052a083c1070006430424181310862494c2e285811cb104c686082370b02196c241849b119623247e897751446386c5ca966d2b66)))) (q (q (ReplayFast.packedGroup 6 0x92015c0110052015400d802b0d9e028cbbd8029026200048f7919d000200bc828402b80aa5dec014801b004a00448ce813100562464050805d20a6406cad5876f1706163427f8f4880bb095c000919d23de0adc06c402b805204c40148001005500be12b8086805701bc8f8402980aa017402b8433005e0174014805500360044ac5848f004a4c94358848f264a1814ac584330352015c7ea802b0a8e16947a98273285200d45c0900505ae06f4665402b80ae10cc0ae958b2bce06a47a980c5236a4014847802b2365031606280d5201640440078ffc818b03148839095220600ae2418194805301542198057003611c42358931005200ac5578013004a12e416594850bb2073499e924d264a5cec1e6848d01a500be075801380aa10cc021801b0dbe1b84034979f0216048c310802f2a8e104422984570ace004c96041238866015c992973b079a070201ac43300ae043499e811302ba562caf38fd5091e4c9430281a9015e09cca149489046a16945c0805b060606f48938cc4805711c455784b9086624c402b80690c425e7cb9d810b2a2900a602a8471155e12e425f846b00ae010c00d958b091e009499285a70d5a181435889090dfa00a4015877f0ebe00d4b1f881681d752342399547021a04642ec933d01931234926932480d318b431c932508a6551a02ec05500d24e4402a806901d652341a98123026e523402e80c92016404c107837081d7006c03486cf00aa52341a9977b272204dca46843700ba0324805901506e2163412d80ea8193000406490fc810f497c227818280d3015400d8025010e1b7c0778068826f000486e4069810e0154bbd800121ee163403440ef8f1e169c2609704810f0154bbd8087078903663b7858d0061021e00d801106a6009402a807700024374000824f01b2021c91040d9800203260c890f680ef169c08692b926ee4fcc2608b5102c631acb8280d9100e01dc50582d8818b06449b893c311960d1a050c481219d015602a90b680ef079403b81e6810b120cbb1408384f6445a02ad0bb00aa4f4c8008083007a51a49e188cb2ae2431a041c3c700aa4f4c0088b212b1600444104079800243a202ac3e52d460f941e380a7007e006c02a8435230e18b403c884880ab01541f2407f8002471203cc453292a0314050405580361b7c01280a7007e4abc086815f08a6115c22c809d04d601e41eb80832f66054450587f900aa10e402b93b72dc653fc11a405580fe021402a8234804b1b9400886e28037051c077801b0022009409380c927a611dc28296510b46467409b900302aa056a09bc285026d056e8f682532e5d05566c4974081df03bc0a3c3c7003611ccaa38011021a0464bcf848d028d03be00d8011004a049c06493d30b460a1407781379392166475640ef8b4603bc2cc827b1d5903be2ce90128193006cb5183e480d3000424f9009047243fa00dd0c50192048c00d403183024e3c2278f490929006e064801b299e01a200dc01b2076006c01280c900d210cc8d187670062562c16991a880d3030c00dc01b200100c63e790c30e5a3dbcb148f708037032411290bf019200c4219802504ba1f3c3b380ef021a058400d4031804a032412e800100861f3c8e2876701de04340188069226d0356241900c8037010c3e78e611ee23aec1bb80d501b2006c262879d0e9a271c1c441138086056a077c2730225032607791bf01de009409b93d3014e1f3c064971b239e12cc5ed90c3166a4fa2077c1372176029c0aa80ef078d04de09b90d5026e467c09b903b004a0bf4b974137a18a42ec800802504ba5cba089c7a31d0d026e2cc872d296a4de203cd75b06be52ea034c1391de25f92018c16115fa02fc18e91e50b52521c3ce8fa4804b432401296a300d206dc012d0c900d200940088079013600c40614079806200940088069207601e424e90cc80f3435c24290cd007a07e2018c069004a00440188079013711cc0c44079800240240128059802209040fd4031a00201a40128011048243cc01e849d2b424422017c6030462044cbcf4025a16e01a4012803126ee00bc8858059086640540b08afd25a6427a02cc001220100be0178001021a16940b083d703ca063c0c6937700b243da017c10d0b4a05841eb81e5031e063457e802f00b3015c24684332f3e246c21485692b0500be0009009000200ba018c02500d200c4041805900f248e42d181da80b301a401280310106447402c80838b4a0662018c03123c201e680a80012202097487a803d123e1e640f94059a02a0974b3290f480630094034805900f240442d283d7019204340b081e5031e0634246891b220e576c01884af2c1a3bd41258f77237d01e6800810d0b4a05841eb81e5031e0634020807900ae123448d809b0f26576c01894031032130c95f873b0ad2020c16f842f13fa57ac7cb8f9309ca321a04dd0eb123e441203cc25d000243dc87492652bb50166034802500b2146408685a502c20f5c0f2818f0082032402b848d0366207440d878d0ad2147c214837700f2163412340598a3211f4034810d0b4a00940b083d703ca063c0c6804101360f1402b848d0366207440d805905a21e043c685690a3e10a421782d506ee01e49f682e91442181c10a409b8a3201a408685a5004a05841eb81e5031e010412e809b00ae12340d9881d1036) (ReplayFast.packedGroup 6 0x1eb40f7402f8db206aa015c011201a1b5c06b901515b21e3c0b485810056401200ac017001a00ec800931b012a004424e802f01620054859911f0b3e4e0cb3188cb095e4f0c06d8df92139005630a849d08ee0044282803b07fa1214b0795712cce232c1258d8914b258a4221972517a225bc341861d0c2e00545c58bcd091a08f2017c49d08ee004428285a31b12232cab89746802f005c85f4025890a442200bd6d3001b42dc7e8800d002e0094017807903ee01fa017c00d002e009401790ba80ef17fc3688479091e02248e3804502da55640fe82b105424e1c35f84690cd61ba4480955d05f61fbc5bc402fa17e123c02381fd256e00bcbf190b92142422c06090c0804b005c0068025217601fc03b8001008e05b44e191c880ef00048e593f32ab217141258550804b005c0068025217500e602280ab2831009601290bf03da5562012c025217e00e402381fd27e65564bd085c504961544873909d0182444201cc04726de4fccaac85c5049615448b94025808e123419690be802f01dc00b801121e20094800807700724e5c8534025802e400403b8039002243c4012825727ba1d84adb93c30906232c876937903a243d203bc017001a40040088077218a095c9b693c31196127c2cd90a080ef004486280870072196c03b4087810e00448e74087810e095c42f95b6810f00e432d825727ba4c049e18761119607449bc910a802f005c85d4081890a48ea03bd3dd04ae20e200bc3c7002e00348008077217e431c01c8485218a450c24688750f362d449f9816f010101de8008039010e01dc9bb9397216501de28286572ae2232c9e1894b27ea04bc0454017878e003403b8016811711c426093f31b46150a03bc0772001021e01c8b31221101de01c8085165900ae1ef85a710322074a26958d01e9005e00b8087016201dc883901127420214051849b11964f0c9b6824b00721acc097847114a61304050879307aa0e042a18509064e586c015408780ee404401c80852286092c0454077a17e01dc0b7879b04c60bd42d8808680ef05a43cd8b5109824fcc2a58080802f005c80891b5007202144204017a00201dc0528039010a005c05388411389029e2bc86d902365164a9f948a802f0214adb824b010a00e4359812f08e6005c260878f0db24f1a052c4c101b5005e125812f08e613049f985e10bb20294961868b002e0e2cb1c833280ef4004042803900ee450a052d17d0a85028e2c0859b2325028636e85b117d5022e88393a102d213049f995db250e277436e911b221e44749f59114810f11cc55f854080ef094c8d8407588ea4a64bc3826a80c3050409d9120801b42dc0068fd0809b0a1c561402f891e011c23a8153267250840c980a5098a11a428882b905421b0430281d8801b42ec017800d04020f1c006804d090a5a3c10e85952a6a232c46e894b06aa42e2026c04d2d1e146485090c500ea0184860407584ca11d4044848d0096189c26284bd28fa535c34f869b0db2510a030c595090a125c46988652656422a026d68f08ea290c0a980bf284242c48da84af02822ba4887848d0a2205aa015d2bd05850036800800d090a00ac85c400da002003424280392ad24282006c00d117a4002006d0010cc2121486282630932232c46693c3105a5dfc239803921162bf418e8049218256cc006806101f631bc2579557040e19942ec9508802f46e400b91b2806b0134368849108620e9c2ff84d1099e01d435e92eb0f82491c9f2864c805f42ec017803502f64002026c6d108625f1408a402f88ea54dc017400fa17a120400790b8805f00bc01ad0c700224312017c02f006a42cc2ca800121fe01dc100911721ce10c407f4035809a0804852813b0069013600080870402013486e4087826a165427f805b00ee080487180bb11ca49f446795ab08920c5c12a884a80ef04d42ca8ac3009a232c46688d311ba20b4432890f02024f2403281b50436085c0bc81770bda0ef2017c02f00ee44fc008913c80ef28fc043801100ee42c2043ca43223501de23a8011236a0504a1084af098a12f41528ae9221d01be87f801121f901761f490b080b710c492985d7068211d404483a702660d3c084404d8b2a2b0c0fa88ca805f0134890859500b61dbc12a802e80b7080485c404d947e0174241805b009a11d485990ad284212f426282a480bb04b402dca3f2171016641791ac809b050401ac25501b100be0a080308057050c56640298bce022a012c03921e2095c1824021804a16bc01040238f9e1b3c001401b891a10d442480570759004e00d8013078d006e0148161021a006c01283d700aa00bc2d281e50056015c219848d2f3e10a40898569102e1e4401186de805f015401580af002200ba015c055005200ac1e28055003600d436f802f0186006c01a86df00aa00bc00d803500b21b7a01ac0550052006c0128011078e008e24793250c0a1ac4219805725360f5c02180af28521694267845717024cec1ca802300b60c44138402b814e0332014c02b0052004e02a948d2b16004a014c0550056006c01486df005f11ccaa385d9021a5e7c0648118805300a48ce80550056004400d848f264a1ac401a802480570154017939100aa00bc015801b004a03bc36f402f80aa5dec01480a10002414415b82ad009900ae02a802b27220154015801b00ee)) (q (ReplayFast.packedGroup 6 0xa3433782372eea0facaf58e22804b0024006805b2eea0a3411b805d008e006433786df00ca00940288002804b017402d8009001a0064337828d0dbe00949bb80b680cb016c861405d8012019403390eb0012003402d80190cae0a3433786df2e4a02dc2218ad52a6656cc187805c80cf00248794065a17e0024006828d00b6006433786df004a02dcbba8237218e0064511858d2d965a4470d88cb03aa252c55d8cbd04961474b6240638012344c006405d801243b202dc05b0012003414680b3078e00ec00c84310cde0bf4b7d405b878e017402d803a80bb00ec02e8047078e10c423a840f0b8a057c55d824b218e154400c405d8012003400c828d0cde02dc14680748033000485e80191fa1008e04481a48033431401d801900e6008a00ec27b00b90066004800d051a02cc011803b00325dd411b89572a1a09a45c2831506c9006623984312cd21774a078019003a28dc25f85fb0dfa51f415d878308fe1a7c125828d00220a145d795b704f6404a011c03b00465f24004800d051a08dcbba808900220a14031941b25320dac5ca8b87171604bc2c186e30d0a020c25790bf0b1a5b2c5c788cb101623740be8529083a54f2031c009001a0a3405b80110076008cbe482372eea011c0948063010642fc2c696cb1196234446688dd104620b4032806700ee075455d824b26c6025425784ed2756160a04ac27b22220e44873407780220a3414290b900ee092c14781d3157501de70d8dcf26c602643488cb70692387a033c03b00465f24246808908e6012c0088009001a020c14680b7046e5dd40238129050a42fc2c696cb11a22334411882d00ca03f4081807700ce380203bc54703420a342d281d50392077c37181251ae637f41cb818510b622bc0a58b35288638bc718872d069216ea033c0fb00ce1714204861f09da383a033ce1b0012003414680b70342011c0948089011a028470b8dcf26c602643428691076232dca388e1f03ca1c241a48563135a3882031c009001a0a3405b80110076008cbe482372eea0a1485f8067010a5aa41258abb03aa018a033c009001a0a3411b82852eea377c37185a500c716346ee4023802200240069001049e008a028c7cf15ca226a022c28d164209b4bba81c68077002485d4025851a5dd480e4023a6da4f0c46595b7093e1634012400b8442127a004cfd100a20024146800b016e01148e390012142166c12e80668017002c0048077008a01440318023012a00ec04d959c812b12bc8f380950137120c860409587da4304b76908a8047431c800828d00764c54577891f2786120c88688cb00460fe2031c051008a002403185a30a0a11e40b394af0a8212bc3b092a71c9d018e004804500a200ec8008aef04ba34a47bb87612e210146b6990be808b01dc862400b9fa20144004828d00ee018c05b809b238e00ec242959d2ae2232c4a5800b217e12bcb63804502a6005c05f93a9013a1444095835f2171002eab884850076232c43980952156002caa8409587da025204dd57111965b448e3910680c700ec242959d095e55c4465894b1192018c04d96d509ee0fb4b48409b8e0a42fa04ad5332115018e25796d1220e52bc887806323ce426a031c3ed22b90146031809500a1018e242800900c6400204acfc7007a01dc2428aef1fb9021e028828d036101de03b8fd080f31e6c01e9571153e1e6203bc3850012121452585c5013600ecace84af00f219bc03b824b292d01deab888d112264b24465803b090a567403b8a4a80f3002404d80792d9a021a03cc00900f20c6404a407787da01da050c24b051a055c18c409b80f2004405180a12da6026a050c0a31af61c1400480a1051a2d8a051c0a301420024008824d236d028e00480a10e0a09348d840a180220254b699108813735ec83a40958012021e01d866f07da1214ab88a4b2b3a232c46892c9122601de387866100ee128c45f407784f65a2414b861900ed01e60048079049e0904008866f26da4f0c465808700ba496c888849d2706447a043cf77095e090423b80112e160924888407980120904008824f2cca442203bc65d117e1aac35487490b6a2302017c02f052101467e88009801242da017c16d00a2556200bc04502a649fc04e845701bd0056af4867e8013005c004868d005e002400b800d07fa021c00a826121820cfcaf590c1000242f40d080f300ee431c03c91b50182426a043c9c1214101e61f686572ae22324a63908a805f005c004868d001a005c0048015049609844e090a10a0a01e40448479218e0d3c000802f0a0a471c18d85a10dd25afc3cf80e9217a4a0c03b90c280f300ec24295fd1196252c45a8403095e5afc3b096c5218900be248848d21fd00560049559002d002600b800d002a400498d8011010a00bc03c80092166496c2c488cb13d64f0c125959b14b204f43cd90e680134c6c03c8011010a11dc01d960f2ae2171446588d12cce56749e188e7049612bcacd945d14b21e6c0438095001204f4a4e908e812b42d485287ad06a1022e850813d2171021e2c481c480f3004404290ad222255c446596672786092cacd8a59027a1e6c8d9402fa636004404296670932092c46593c314b2566c860931b0f361d8404a86150022021401783fd088601e488f90e7068a026a03cc12f26360044042802f260e1e6c12590c92172) (q (ReplayFast.packedGroup 6 0x43140048005078e51540038257244a4282004c3c7000a000cac58011001242fa003c005003a001c800401d80420074011800501524a64001801100f642849568025236a02e40bf800501524a6403d800300221a8c0379115090200cc8878029223a1dacab3872d076e52d2019c0030022047c99c909a8053000c36980050d4601bc24083ef002202a494c824b08ea08440979339213613fc18b8029043e06fa014c08908ea0d3c24880f9041219a41d44025800a02a494c807b00fe05fc85c876f000a02a494c824b08ea084409780308047000c00890490006008c01a83c4804740f4002801d0042008c821800300220f1402b84332536010c247932529a21814a14845b058e03dc2b2876f004a4d3c13f827d126a0444bcf40258f4616cc7ae4021800a02b4a2980052ef60f1200ec0030022001400e958b001100760028001293e4102001c0010005006605a82ce800742f400294cf0005002623895472cee033ca144007815252a2001c3c7217e0014001803301c6009400380b5086611cc9918021001200640978abb0d1e1a5414290a3003a17047564019800600cc0028025257600641cd40038006165400292bb095e00640428025000e126c46588dd2afe10cc23993230086038c05a8029004200ec3478abb025e2ba40e7913a807700ec09781412a9a42e201dc52d1a8a1d8404c96488043006401285aa8007006401280090102165400380050866008424d80b511960d0402488dd095e000cabf87cf0b5e0a2c014845f007604bc55d80df213500ee5748d4502b24582014c4330682494c02b9325085257140234019800e00940048005003200ec014923720e646348fd84850b360c8a014c03b004a001c0048029008a45e48cd858d029101160128009000e00ec01480450756480a022c007000a006401d8029090a2c844c84029805200ee00280250032001c05a80e28053009400280190046123499285ef000e00248429057001b121401d4007a17e431c014800d004a001c0228005257612bc0b98139048a448418e8648808b001c019c025001242c2003c029000a003400392bb095e04fc57490c0800f00a40068085004a002488795352ad22324003848a8053001402e80251ffe0034002805d004a00242199011257611cc25793230bb24034574813502823ff41759004801b00a48e88029004a45cc014805b000a10cc02b848d0852133c992813f006611cc5b793230096571499e800d139d00ce012800923be00a685f8045005200142198057091a10a42679325004a00248b880e7257611cc5b781af2646012c89095c502724cf406589ce805301142428595027e00142198057091a10a42679325004a002424d89911196234c12588dd10ca00a4ae285b9267a03ec0dd83b1009a4a2c1628efb218a4aec5b7806d289603449f7873f033600ca026c5dd218900a6246843300ae010c9918ed708e612bcabf913d003600a2022c00500ba00947ff8025000a0174011848d00121214002849b1196237480880e7257606bc257957f1ff90096002843300ae004c0568fd48013014404280250cde0024035849b119623744a58021016a43443378049000600142198341095e01142bf91fe8043008400240458cde00142199253009217144868002801342fc028800900b60114026805b800a0174809400980b60134004405d886602a492982cb0681016e028805b00c619bc002805f00ba15f48b7405f8496017c4774063800a0414054902a80b70144042953511a2244c465894b11ba1654002805b00ba092c800805f81524a6202ec00500ae10cc0218e750b8a4c8c229845b264a023c214405b8b2a19bc00280570866041411780a9267a016c125805d0b8a24340ce904d2f9e5d3c13a96b30bde03b202ec0570866508a02dc005020a02a4117866f08664eb473a904d0b8a1b6c0d3865280a301448e8805122e6013402880050032404a028d0bf00b60144004c66f2c56002444a88cb11924f0c4a5809301225b1428e918080b7014424295ae80a301442428657000a123499285ef0032008c44a88d112261aa402b94d107ea195c242889511920c247fe823f27f9014600280191ffe001424693250032008c44a88cb086639d42e28ed7095e237402b957f29a20fd480c4025804a0a34337800500a202d4010c1050dbe00843e7800280a30094042828d0cde001421992530b8a012400181f11cb1012600284330682494c02b86df00d2188499e92c12e75011e960933c808b041c8ca403bad362252011c58d004500960028019091a4c94146866f04a202d4a0096fd012d008e2cd9030803310cc02b848d264a022492983412b8a4cf4a7a80c6801b0124065840c800b00147e840098b3616348554005800a0024006828d0166016c00c866f0089001601d8047000a0024006828d003219bc02f8086800b0024006828d02e2506c05b8009001a009400c8023000a4302023d0bf00a201740328475008e0064004800d051a19bc128826b00ce2aec09780d880a30174032806300a245b202ec06508ea011c194805d02ca2aec1258067834242fc004800d043200642c696cb26c6232c46888cd06c24b24416817480bb0024006828d01c90146004800d00321634b6588cb11ba252c0709168804b0064337805b0012003414686df004a016c00c8009001a) (ReplayFast.packedGroup 6 0x90022431c0018001000e008c13390bf0046001c0098003090a0bb400740018046001c0008013000600f4046848503465c02000d0c1000a000c04680070342004c05a800d000210d402b8023091a10a421584d1099e180c00580030342002403c835a8017002423b800d0daa1e3c2d085d50e6600b4a8c4001800600040d0808d001a002400890cf021e00641dc86d52201001e01180030016000c24282ed000d004e0118003001708a400640038006002c009801f002a06842d5859b001a002400283c7086a3d6436a8d7b0599004e0058013000a166c242800d092e234448990b7078e015c21a848d2d4a10aa00ac0030016166c0d0800d000a02d40008017086a4022009c0030016166c0098485001a002400294db045e402c00095352de240244668037091a261446b856701f6132400e400b803e00c2001c0030016007c00a8009000a00fcbc781a1090a00342cd849711a2234c9648865003610d4010833b01e60d3441d90b880430684869919d01e605b484681971931006e0048005007e5e3c0008029219d0056001800b003e00040d0800d000a02d42cd80152011002e00181a1001211dc00680050a0a007c000801b004210d4246800b0012004414280b503fd0086001801f0002006c004800520124e5401f978f005e234200dc505001211dc80183690036433a001c005004200340048003000a536c7ff802b00120014a6d81cb1ffd004e242800900060014803802529b6004c853803321d654d446892c9004e0be2019c0050012000ca6d8013214e00fcbc790db10f20374848400d801a0e14004402fa59200a6b5e90dc804f35ec00440258012000c00290cd29b6401a006c023004a00f4979800c804b003401284850012166c800849511a24b246bd82ee804b00341468030801f00242cd9701092e092c4658a590f3601f2006d0b7001a002400294db001e0b94011400f801a008c002800929b60684242859b112a232c45a9001007a5c045a281c30d66092c25785c5292e022a006c00700460034002800929b612148009311217d0036850801f007a00140568009021a058c00682630f360094116400d800a010408680ad001a000c004801f007a08ac0b190e10e7a009c21c802f27fe053405e8029006615e444a88cb116a4f3c5aa84af001d00ce0b1810d015a4f840f183c9033d00be05685a30a0a0122014c009000a04340b180ad21c2000c15982af0aa6049c8644027800a04340208163203e02b40048fd52862014c9ff8c6704c61e6c012c579131a2d5200fc0050426002200dc48d005d005e18f8008802b10d40388008801f000c0028055015a04341d1800c801702240174009a18a002497180228013002400780050026002c00b801f0002008c00a925b1192006c1f6848b217d007e00190a721565b0c8564017800a002c000801700375d448634017801240040078031000a004c32b802307da005492d820b1191005600490c0801f002c8008005015200fc1e183c68017002401190012182120caf4800b0062162472c90b680170014054803b002a003c00280a90016005c85f8061004d005600280a9002a14048d94015801e001405491c7002a4732007d0c30b96001401f81870152000c1f5815f0072003485c810d04560abc0f082b3029a3d044ad8d4f065e3c5a006c00321b20012005d49f0009002600780090016003400f8025078e0014ac583ed218e0b6c00d908a804b00a4004800b000a01fc02b848d2b1610d421585ef004a4422014c01f001e0024005800d21a2030c002958b07da46a416d8005003644c200fc00f0061003601980050b1a000c00f802900ae123421a842b0bde003408e401f800a1634001800123d2015c246958b086a10ac8f685ef112a2344489801e8017003c0118009217e430c0188595001500c6002802180264282007c005200202a401f8021078600d4004800f2142010c0bf8005015200ec002876f028201142c7824b0061011685e820d2115010e00280a9007e0f0c03f400fa00200840218005007e061c05483c3008a00e4125800f21150116054803f0316011407893f080870014800803f015200841e1800900fd008601a90010012008485f8043002b0014054803f002a0274097876f2bd2011c85040158ede092c8618015120e4a9411140478b2a237a010d001008e00840024049891a015c1b381e90ade0f2426889348043015c054803f0041011e01a800307d657a4002900101520bca022c03f030e053a01ad001001200cc01a8043800a02a401dc501217100d62c693530652252c00180588067000c8dd4021821a057c1b38392803b12cc2794009800a002400e8021200200ccb678b7304960f1cac590c32142022423c82ab0caa166c9144033811211e415586550a0a12441a7803308f2022418593948067000c85340298002000c874401d80120084800801d218d009613d9744803b11e400280890a0a5b3c5b981710496008c1e38057091a0a4400e8849085216fc267804f0cda027ca8c86f10eb65adc370812118e2422a00ec005086a0072011c00321750086002949f20010076af485508013001400181cb00a9001e002801322cd000e1e38003000a123c99286052b1610cc00380130022010c0a2811708ea02d2003c0030022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36102 : (runProg 6 (evenMask 217) (s36102,get4 s36102 0) p36102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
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
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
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
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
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
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h7 h8 h18 h21 h36 h38 h44 h56 h71 h74 h82 h85 h104 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6113 u7 7) u18 18) u71 71) u82 82)
  have u89 := (R (R (R (R Z6114 u7 7) u18 18) u71 71) u82 82)
  have u59 := (R (R (R (R Z6115 u7 7) u18 18) u71 71) u82 82)
  have u123 := (R (R (R (R Z6116 u7 7) u18 18) u71 71) u82 82)
  have u40 := (R (R (R (R (R Z7087 u7 7) u18 18) u71 71) u82 82) u104 104)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s36102 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3302,(R (R (R (R Z6887 u7 7) u18 18) u71 71) u82 82),(R u1 Z3 1)⟩,⟨(R u91 Z967 91),Z4230,Z7683,(R u91 Z967 91)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z4900 u8 8) u56 56),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2627,(R Z5375 u36 36),Z2627,Z2627⟩⟩,⟨⟨Z190,Z3563,Z7032,Z190⟩,⟨(R (R Z1195 u71 71) u85 85),Z4464,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u40 (R u37 Z1959 37) 40),Z5039,(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,⟨Z2780,(R Z5495 u56 56),Z2780,Z2780⟩⟩,⟨⟨(R u44 Z583 44),Z3799,(R (R Z7144 u7 7) u71 71),(R u44 Z583 44)⟩,⟨(R u91 Z1421 91),(R Z4636 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2291 37),Z5127,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2947 57),Z5675,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z745 u7 7),(R Z4028 u8 8),Z7441,(R Z745 u7 7)⟩,⟨Z1550,(R Z4781 u8 8),Z1550,Z1550⟩,⟨(R u44 (R u40 Z2440 40) 44),Z5227,(R u44 (R u40 Z2440 40) 44),(R u44 (R u40 Z2440 40) 44)⟩,⟨Z3188,Z5805,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3322,Z6927,(R u65 Z24 65)⟩,⟨(R Z1013 u18 18),(R Z4298 u56 56),Z7784,(R Z1013 u18 18)⟩,⟨Z1800,Z4921,Z1800,Z1800⟩,⟨Z2674,Z5402,Z2674,Z2674⟩⟩,⟨⟨Z296,Z3596,(R (R (R (R Z7068 u7 7) u18 18) u71 71) u82 82),Z296⟩,⟨Z1230,Z4508,Z1230,Z1230⟩,⟨(R u57 Z2067 57),Z5067,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2805,Z5535,Z2805,Z2805⟩⟩,⟨⟨(R Z642 u5 5),Z3854,(R (R Z7293 u18 18) u82 82),(R Z642 u5 5)⟩,⟨(R (R Z1495 u85 85) u89 89),Z4670,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2342,(R (R Z5153 u36 36) u56 56),Z2342,Z2342⟩,⟨(R u121 Z2979 121),Z5700,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z777,Z4076,(R (R Z7503 u18 18) u82 82),Z777⟩,⟨(R u91 Z1585 91),(R Z4804 u8 8),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2464,Z5265,Z2464,Z2464⟩,⟨Z3207,Z5845,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3437,(R (R Z6950 u18 18) u82 82),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u21 Z1053 21),Z4344,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R (R Z1869 u104 104) u108 108),Z4959,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2690,Z5436,Z2690,Z2690⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3663,(R (R (R (R Z7090 u7 7) u18 18) u71 71) u82 82),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1247,Z4548,Z1247,Z1247⟩,⟨(R u74 Z2161 74),Z5086,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2855,Z5591,Z2855,Z2855⟩⟩,⟨⟨Z687,Z3882,(R (R Z7319 u18 18) u82 82),Z687⟩,⟨Z1512,(R Z4714 u56 56),Z1512,Z1512⟩,⟨Z2379,Z5172,Z2379,Z2379⟩,⟨(R u57 Z3106 57),(R Z5739 u56 56),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z808,Z4126,(R (R Z7529 u18 18) u82 82),Z808⟩,⟨Z1631,(R Z4846 u8 8),Z1631,Z1631⟩,⟨(R u121 Z2529 121),Z5304,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3251,(R Z5870 u56 56),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3472,Z6990,(R (R Z163 u8 8) u36 36)⟩,⟨Z1135,Z4398,Z1135,Z1135⟩,⟨(R u101 Z1896 101),Z4999,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z5469 u36 36) u56 56),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z512,Z3746,(R (R Z7123 u7 7) u71 71),Z512⟩,⟨(R u91 Z1381 91),(R Z4588 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2227 44),(R Z5105 u36 36),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z2909 u104 104),Z5636,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u74 Z709 74),(R Z3996 u8 8),Z7389,(R u74 Z709 74)⟩,⟨Z1532,(R Z4756 u8 8),Z1532,Z1532⟩,⟨Z2420,(R Z5189 u56 56),Z2420,Z2420⟩,⟨Z3158,(R Z5774 u36 36),Z3158,Z3158⟩⟩,⟨⟨Z824,(R Z4176 u56 56),(R (R Z7565 u18 18) u82 82),Z824⟩,⟨Z1653,(R Z4876 u8 8),Z1653,Z1653⟩,⟨Z2584,Z5337,Z2584,Z2584⟩,⟨Z3280,(R (R Z6765 u18 18) u82 82),Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3306,(R (R Z6892 u7 7) u71 71),(R u1 Z9 1)⟩,⟨(R u91 Z977 91),Z4244,Z7703,(R u91 Z977 91)⟩,⟨Z1752,Z4905,Z1752,Z1752⟩,⟨Z2639,(R Z5379 u36 36),Z2639,Z2639⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3569,(R (R Z7053 u7 7) u71 71),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1199 u71 71),(R Z4476 u36 36),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u37 Z1970 37),Z5044,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2788,(R Z5505 u56 56),Z2788,Z2788⟩⟩,⟨⟨(R u74 Z593 74),Z3814,(R (R Z7161 u7 7) u71 71),(R u74 Z593 74)⟩,⟨(R u91 Z1425 91),Z4646,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2310 101),Z5132,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2951 57),Z5684,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z753,(R Z4038 u8 8),Z7474,Z753⟩,⟨(R u27 Z1554 27),(R Z4787 u8 8),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u40 Z2444 40),Z5236,(R u40 Z2444 40),(R u40 Z2444 40)⟩,⟨Z3195,(R Z5813 u56 56),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3341,Z6931,(R u65 Z28 65)⟩,⟨Z1025,Z4304,Z7790,Z1025⟩,⟨Z1813,Z4929,Z1813,Z1813⟩,⟨Z2678,Z5409,Z2678,Z2678⟩⟩,⟨⟨Z391,Z3614,(R (R Z7073 u7 7) u71 71),Z391⟩,⟨Z1235,Z4524,Z1235,Z1235⟩,⟨(R u121 Z2102 121),Z5072,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2829 u56 56),(R Z5562 u56 56),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z668,Z3861,Z7302,Z668⟩,⟨Z1500,(R Z4679 u56 56),Z1500,Z1500⟩,⟨(R Z2351 u38 38),Z5158,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z2998,Z5705,Z2998,Z2998⟩⟩,⟨⟨Z783,Z4092,(R (R Z7510 u18 18) u82 82),Z783⟩,⟨(R u91 Z1592 91),(R Z4810 u8 8),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z5276 u36 36),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3211,Z5850,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3447,(R (R Z6956 u18 18) u82 82),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z4356 u56 56),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1880 37),Z4979,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2694,(R Z5444 u36 36),Z2694,Z2694⟩⟩,⟨⟨(R u74 Z497 74),Z3689,(R (R (R (R Z7094 u7 7) u18 18) u71 71) u82 82),(R u74 Z497 74)⟩,⟨Z1252,(R Z4560 u36 36),Z1252,Z1252⟩,⟨Z2170,Z5091,Z2170,Z2170⟩,⟨Z2886,Z5596,Z2886,Z2886⟩⟩,⟨⟨Z695,Z3891,Z7338,Z695⟩,⟨Z1516,Z4722,Z1516,Z1516⟩,⟨Z2388,Z5176,Z2388,Z2388⟩,⟨(R u57 Z3117 57),Z5751,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z812,Z4138,(R (R Z7536 u18 18) u82 82),Z812⟩,⟨Z1640,(R (R Z4861 u8 8) u36 36),Z1640,Z1640⟩,⟨Z2552,Z5310,Z2552,Z2552⟩,⟨(R Z3260 u123 123),Z6726,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨Z172,Z3509,Z7006,Z172⟩,⟨(R (R Z1142 u82 82) u85 85),Z4412,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1901 101),(R Z5014 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2738 101),Z5474,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3752,(R (R Z7128 u7 7) u71 71),(R u91 Z541 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4598,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u44 Z2235 44),Z5109,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2916 57),Z5650,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z713,(R Z4004 u8 8),(R (R Z7400 u18 18) u82 82),Z713⟩,⟨Z1536,(R Z4761 u8 8),Z1536,Z1536⟩,⟨Z2427,Z5193,Z2427,Z2427⟩,⟨Z3173,(R (R Z5779 u36 36) u56 56),Z3173,Z3173⟩⟩,⟨⟨Z828,Z4184,Z7643,Z828⟩,⟨Z1657,(R Z4884 u8 8),Z1657,Z1657⟩,⟨(R Z2591 u82 82),Z5349,(R Z2591 u82 82),(R Z2591 u82 82)⟩,⟨(R Z3290 u56 56),(R (R Z6795 u18 18) u82 82),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3310,(R (R Z6898 u7 7) u71 71),(R u1 Z16 1)⟩,⟨Z985,Z4272,Z7728,Z985⟩,⟨Z1762,Z4912,Z1762,Z1762⟩,⟨(R Z2645 u123 123),(R Z5386 u56 56),(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3575,(R (R Z7058 u7 7) u71 71),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1203,Z4486,Z1203,Z1203⟩,⟨(R u101 Z1998 101),(R Z5053 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2794,Z5516,Z2794,Z2794⟩⟩,⟨⟨(R u74 Z605 74),Z3823,(R (R Z7165 u7 7) u71 71),(R u74 Z605 74)⟩,⟨(R u91 Z1429 91),Z4656,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2317 101),Z5136,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2955 57),Z5690,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z763,(R Z4046 u8 8),Z7478,Z763⟩,⟨(R u27 Z1564 27),(R Z4793 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u44 Z2448 44),Z5244,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3199,Z5820,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3372,Z6940,(R u65 Z32 65)⟩,⟨Z1035,Z4324,Z7836,Z1035⟩,⟨Z1847,Z4934,Z1847,Z1847⟩,⟨Z2682,(R Z5413 u56 56),Z2682,Z2682⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3619,(R (R Z7079 u7 7) u71 71),(R (R Z401 u71 71) u104 104)⟩,⟨Z1239,Z4532,Z1239,Z1239⟩,⟨Z2122,Z5076,Z2122,Z2122⟩,⟨Z2837,(R Z5577 u56 56),Z2837,Z2837⟩⟩,⟨⟨Z673,Z3868,(R (R Z7308 u18 18) u82 82),Z673⟩,⟨Z1504,Z4686,Z1504,Z1504⟩,⟨Z2367,Z5163,Z2367,Z2367⟩,⟨Z3089,(R Z5714 u36 36),Z3089,Z3089⟩⟩,⟨⟨Z793,Z4104,(R (R Z7516 u18 18) u82 82),Z793⟩,⟨Z1606,(R Z4819 u8 8),Z1606,Z1606⟩,⟨(R (R Z2486 u104 104) u108 108),Z5290,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R Z3233 u59 59),Z5856,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3456,Z6973,(R u1 Z92 1)⟩,⟨(R u21 Z1099 21),Z4364,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z4986,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2698,Z5449,Z2698,Z2698⟩⟩,⟨⟨(R u74 Z501 74),Z3694,(R (R Z7112 u7 7) u71 71),(R u74 Z501 74)⟩,⟨(R (R (R Z1331 u10 10) u18 18) u25 25),(R Z4572 u36 36),(R (R (R Z1331 u10 10) u18 18) u25 25),(R (R (R Z1331 u10 10) u18 18) u25 25)⟩,⟨Z2214,Z5096,Z2214,Z2214⟩,⟨Z2892,Z5605,Z2892,Z2892⟩⟩,⟨⟨Z700,(R Z3980 u8 8),Z7351,Z700⟩,⟨Z1520,Z4730,Z1520,Z1520⟩,⟨Z2404,Z5180,Z2404,Z2404⟩,⟨(R u121 Z3137 121),(R Z5760 u36 36),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z816,(R Z4152 u36 36),(R (R Z7555 u18 18) u82 82),Z816⟩,⟨Z1644,(R (R Z4865 u8 8) u36 36),Z1644,Z1644⟩,⟨(R Z2564 u18 18),Z5321,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3265,(R (R (R (R Z6734 u7 7) u18 18) u71 71) u82 82),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z181,Z3517,Z7023,Z181⟩,⟨(R (R Z1146 u82 82) u85 85),(R Z4432 u36 36),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u101 Z1936 101),Z5022,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2758,Z5481,Z2758,Z2758⟩⟩,⟨⟨(R u91 Z554 91),Z3775,(R (R Z7134 u7 7) u71 71),(R u91 Z554 91)⟩,⟨(R u27 Z1397 27),Z4612,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z5115,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2931 121),Z5658,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z717,(R (R Z4012 u8 8) u36 36),(R (R Z7408 u18 18) u82 82),Z717⟩,⟨Z1540,(R Z4766 u8 8),Z1540,Z1540⟩,⟨Z2431,Z5201,Z2431,Z2431⟩,⟨Z3179,(R (R Z5784 u36 36) u56 56),Z3179,Z3179⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4200,Z7655,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z4888 u8 8),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2600,Z5358,Z2600,Z2600⟩,⟨Z3294,(R (R Z6803 u18 18) u82 82),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3314,(R (R Z6918 u18 18) u82 82),(R u65 Z20 65)⟩,⟨Z1008,Z4286,Z7761,Z1008⟩,⟨(R Z1787 u36 36),Z4916,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2651,Z5398,Z2651,Z2651⟩⟩,⟨⟨Z287,Z3589,(R (R Z7064 u7 7) u71 71),Z287⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4500 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),(R Z5063 u36 36),(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56)⟩,⟨Z2801,Z5526,Z2801,Z2801⟩⟩,⟨⟨Z621,Z3835,(R (R Z7169 u7 7) u71 71),Z621⟩,⟨(R Z1470 u25 25),Z4662,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2329,(R Z5148 u36 36),Z2329,Z2329⟩,⟨(R u121 Z2975 121),Z5695,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z773,Z4055,Z7483,Z773⟩,⟨(R u27 Z1571 27),(R Z4797 u8 8),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u44 (R u40 Z2452 40) 44),Z5251,(R u44 (R u40 Z2452 40) 44),(R u44 (R u40 Z2452 40) 44)⟩,⟨Z3203,Z5840,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3378,Z6944,(R u1 Z36 1)⟩,⟨(R Z1039 u82 82),Z4336,Z7841,(R Z1039 u82 82)⟩,⟨(R (R Z1865 u104 104) u108 108),Z4945,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2686,(R Z5421 u36 36),Z2686,Z2686⟩⟩,⟨⟨(R Z405 u104 104),Z3641,(R (R (R (R Z7084 u7 7) u18 18) u71 71) u82 82),(R Z405 u104 104)⟩,⟨Z1243,(R Z4540 u56 56),Z1243,Z1243⟩,⟨Z2148,Z5082,Z2148,Z2148⟩,⟨Z2841,(R Z5582 u56 56),Z2841,Z2841⟩⟩,⟨⟨Z680,Z3876,(R (R Z7314 u18 18) u82 82),Z680⟩,⟨Z1508,Z4700,Z1508,Z1508⟩,⟨Z2374,(R Z5168 u56 56),Z2374,Z2374⟩,⟨(R (R Z3101 u108 108) u123 123),Z5731,(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨(R Z802 u8 8),Z4114,(R (R Z7521 u18 18) u82 82),(R Z802 u8 8)⟩,⟨Z1626,(R (R Z4839 u8 8) u36 36),Z1626,Z1626⟩,⟨(R u121 Z2516 121),Z5295,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3240,(R Z5863 u56 56),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3463,Z6983,(R u65 Z129 65)⟩,⟨Z1109,Z4378,Z1109,Z1109⟩,⟨(R u101 Z1892 101),Z4994,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2708 37),(R Z5454 u36 36),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u74 Z508 74),Z3739,(R (R Z7117 u7 7) u71 71),(R u74 Z508 74)⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z4578 u36 36),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R (R Z2221 u108 108) u123 123),Z5100,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨Z2900,Z5625,Z2900,Z2900⟩⟩,⟨⟨Z705,(R Z3988 u8 8),Z7384,Z705⟩,⟨Z1528,(R Z4751 u8 8),Z1528,Z1528⟩,⟨Z2415,Z5184,Z2415,Z2415⟩,⟨(R u121 Z3144 121),(R (R Z5770 u36 36) u56 56),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z820,Z4162,(R (R Z7560 u18 18) u82 82),Z820⟩,⟨Z1649,(R Z4870 u8 8),Z1649,Z1649⟩,⟨Z2573,Z5327,Z2573,Z2573⟩,⟨Z3271,(R (R Z6743 u7 7) u71 71),Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z186,Z3545,Z7027,Z186⟩,⟨(R u21 Z1150 21),Z4448,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1940 101),Z5034,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z5491,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z560,Z3784,(R (R Z7140 u7 7) u71 71),Z560⟩,⟨(R u27 Z1401 27),Z4622,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2278 37),Z5121,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2940 121),(R Z5665 u36 36),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z727,(R Z4020 u8 8),Z7431,Z727⟩,⟨Z1545,(R Z4775 u8 8),Z1545,Z1545⟩,⟨Z2435,Z5214,Z2435,Z2435⟩,⟨Z3183,Z5793,Z3183,Z3183⟩⟩,⟨⟨(R u27 Z941 27),(R Z4216 u36 36),Z7674,(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4895 u8 8),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2621,(R Z5363 u36 36),Z2621,Z2621⟩,⟨Z3298,Z6879,Z3298,Z3298⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3303,(R (R Z6889 u7 7) u71 71),(R u1 Z5 1)⟩,⟨(R u91 Z970 91),(R Z4239 u56 56),Z7685,(R u91 Z970 91)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z4901 u8 8),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2630,(R Z5376 u36 36),Z2630,Z2630⟩⟩,⟨⟨Z191,Z3564,Z7033,Z191⟩,⟨(R Z1196 u85 85),Z4468,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u40 (R u37 Z1960 37) 40),Z5040,(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,⟨Z2781,Z5496,Z2781,Z2781⟩⟩,⟨⟨(R u44 Z585 44),Z3810,(R (R Z7158 u7 7) u71 71),(R u44 Z585 44)⟩,⟨(R u91 Z1422 91),Z4638,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2299,(R Z5128 u36 36),Z2299,Z2299⟩,⟨(R u57 Z2948 57),(R Z5676 u56 56),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z747,(R Z4032 u8 8),Z7442,Z747⟩,⟨Z1551,(R Z4783 u8 8),Z1551,Z1551⟩,⟨(R u44 Z2441 44),Z5228,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3192,(R Z5807 u56 56),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3326,Z6928,(R u65 Z25 65)⟩,⟨Z1014,(R Z4299 u56 56),Z7785,Z1014⟩,⟨Z1801,Z4923,Z1801,Z1801⟩,⟨Z2675,(R Z5404 u56 56),Z2675,Z2675⟩⟩,⟨⟨Z297,Z3602,(R (R Z7070 u7 7) u71 71),Z297⟩,⟨Z1232,Z4512,Z1232,Z1232⟩,⟨(R u57 Z2070 57),(R Z5069 u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2806,(R Z5538 u56 56),Z2806,Z2806⟩⟩,⟨⟨(R Z643 u5 5),Z3858,Z7295,(R Z643 u5 5)⟩,⟨(R Z1496 u89 89),Z4672,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2345,(R Z5154 u36 36),Z2345,Z2345⟩,⟨(R u121 Z2980 121),(R Z5702 u56 56),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z778,Z4080,(R (R Z7506 u18 18) u82 82),Z778⟩,⟨(R u91 Z1586 91),(R Z4806 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2465,Z5267,Z2465,Z2465⟩,⟨Z3208,(R Z5847 u56 56),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3441,(R (R Z6953 u18 18) u82 82),(R u65 Z65 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4346,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z4962 u56 56),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2691,(R Z5439 u56 56),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z443 65),Z3666,(R (R (R (R Z7091 u7 7) u18 18) u71 71) u82 82),(R u65 Z443 65)⟩,⟨Z1248,Z4550,Z1248,Z1248⟩,⟨(R u74 Z2162 74),Z5088,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2856,Z5593,Z2856,Z2856⟩⟩,⟨⟨Z691,Z3883,Z7332,Z691⟩,⟨Z1513,(R Z4716 u56 56),Z1513,Z1513⟩,⟨Z2380,Z5173,Z2380,Z2380⟩,⟨(R u57 Z3110 57),(R Z5747 u56 56),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z809,Z4128,(R (R Z7530 u18 18) u82 82),Z809⟩,⟨Z1634,(R Z4847 u8 8),Z1634,Z1634⟩,⟨Z2537,Z5305,Z2537,Z2537⟩,⟨Z3257,(R Z5871 u56 56),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3473,Z6996,(R (R Z164 u8 8) u36 36)⟩,⟨Z1136,Z4400,Z1136,Z1136⟩,⟨(R u101 Z1897 101),Z5000,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2729 101),(R Z5471 u36 36),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3747,(R (R Z7124 u7 7) u71 71),(R u27 Z518 27)⟩,⟨(R u91 Z1387 91),Z4592,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2229 44),Z5106,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z2910 u104 104),Z5644,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u74 Z710 74),(R Z3998 u8 8),Z7392,(R u74 Z710 74)⟩,⟨Z1533,(R (R Z4758 u8 8) u36 36),Z1533,Z1533⟩,⟨Z2424,Z5190,Z2424,Z2424⟩,⟨Z3160,(R (R Z5775 u36 36) u56 56),Z3160,Z3160⟩⟩,⟨⟨Z825,Z4178,Z7637,Z825⟩,⟨Z1654,(R (R Z4879 u8 8) u56 56),Z1654,Z1654⟩,⟨Z2588,Z5340,Z2588,Z2588⟩,⟨Z3283,Z6770,Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3307,(R (R Z6895 u7 7) u71 71),(R u1 Z10 1)⟩,⟨(R u91 Z979 91),Z4246,Z7719,(R u91 Z979 91)⟩,⟨Z1759,Z4907,Z1759,Z1759⟩,⟨(R Z2641 u123 123),(R Z5380 u36 36),(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3570,(R (R (R (R Z7054 u7 7) u18 18) u71 71) u82 82),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1200 u71 71) u85 85),Z4478,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u37 Z1972 37),Z5045,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2790,Z5506,Z2790,Z2790⟩⟩,⟨⟨Z596,Z3816,(R (R Z7162 u7 7) u71 71),Z596⟩,⟨(R u91 Z1426 91),Z4648,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2311 101),Z5133,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2952 57),Z5687,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z754,(R Z4040 u8 8),Z7475,Z754⟩,⟨(R u27 Z1558 27),(R (R Z4789 u8 8) u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2445,Z5240,Z2445,Z2445⟩,⟨Z3196,Z5814,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3352,(R (R Z6932 u18 18) u82 82),(R u65 Z29 65)⟩,⟨Z1032,Z4308,Z7792,Z1032⟩,⟨Z1814,Z4930,Z1814,Z1814⟩,⟨Z2679,Z5410,Z2679,Z2679⟩⟩,⟨⟨Z393,Z3615,(R (R Z7076 u7 7) u71 71),Z393⟩,⟨Z1236,Z4526,Z1236,Z1236⟩,⟨(R u121 Z2106 121),Z5073,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2830 u56 56),Z5567,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z669,Z3862,Z7303,Z669⟩,⟨Z1501,(R Z4680 u56 56),Z1501,Z1501⟩,⟨(R Z2353 u38 38),Z5159,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3052,(R Z5710 u36 36),Z3052,Z3052⟩⟩,⟨⟨Z787,Z4096,(R (R Z7511 u18 18) u82 82),Z787⟩,⟨(R u91 Z1596 91),(R Z4811 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z5281 u56 56),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3214,(R Z5853 u56 56),Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z88,Z3449,(R (R Z6957 u18 18) u82 82),Z88⟩,⟨Z1095,Z4358,Z1095,Z1095⟩,⟨(R u37 Z1882 37),Z4983,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2695,Z5445,Z2695,Z2695⟩⟩,⟨⟨(R u74 Z498 74),Z3690,(R (R Z7107 u7 7) u71 71),(R u74 Z498 74)⟩,⟨Z1253,(R Z4564 u36 36),Z1253,Z1253⟩,⟨(R u44 Z2172 44),(R Z5092 u36 36),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2887,(R Z5598 u36 36),Z2887,Z2887⟩⟩,⟨⟨(R Z697 u10 10),(R Z3974 u8 8),Z7347,(R Z697 u10 10)⟩,⟨Z1517,Z4724,Z1517,Z1517⟩,⟨Z2389,Z5177,Z2389,Z2389⟩,⟨(R u57 Z3118 57),(R Z5754 u36 36),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z813,Z4142,(R (R Z7537 u18 18) u82 82),Z813⟩,⟨Z1641,(R (R Z4862 u8 8) u36 36),Z1641,Z1641⟩,⟨Z2553,Z5315,Z2553,Z2553⟩,⟨(R Z3262 u123 123),Z6729,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨Z175,Z3510,Z7007,Z175⟩,⟨(R (R Z1143 u82 82) u85 85),Z4416,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u101 Z1902 101),(R Z5018 u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2740 101),Z5478,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3753,(R (R Z7131 u7 7) u71 71),(R u91 Z544 91)⟩,⟨Z1394,Z4600,Z1394,Z1394⟩,⟨(R u44 Z2236 44),(R Z5111 u56 56),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2923 57),(R Z5653 u36 36),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u74 Z714 74),(R Z4006 u8 8),(R (R Z7401 u18 18) u82 82),(R u74 Z714 74)⟩,⟨Z1537,(R Z4762 u8 8),Z1537,Z1537⟩,⟨Z2428,Z5196,Z2428,Z2428⟩,⟨Z3174,(R Z5780 u36 36),Z3174,Z3174⟩⟩,⟨⟨Z829,Z4186,Z7647,Z829⟩,⟨Z1658,(R (R Z4885 u8 8) u56 56),Z1658,Z1658⟩,⟨(R Z2592 u82 82),(R Z5353 u36 36),(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3291,(R (R Z6796 u18 18) u82 82),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3311,(R (R Z6899 u7 7) u71 71),(R u1 Z17 1)⟩,⟨Z989,(R Z4276 u36 36),Z7736,Z989⟩,⟨Z1763,Z4913,Z1763,Z1763⟩,⟨(R Z2646 u123 123),Z5388,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3577,(R (R Z7059 u7 7) u71 71),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1206,Z4488,Z1206,Z1206⟩,⟨(R (R Z2009 u71 71) u104 104),Z5054,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2795,Z5521,Z2795,Z2795⟩⟩,⟨⟨Z608,Z3824,(R (R Z7166 u7 7) u71 71),Z608⟩,⟨(R u91 Z1430 91),(R Z4658 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2320 101),(R Z5138 u36 36),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2956 57),Z5691,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z766,(R Z4048 u8 8),Z7480,Z766⟩,⟨(R u27 Z1565 27),(R Z4794 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u40 Z2449 40),Z5245,(R u40 Z2449 40),(R u40 Z2449 40)⟩,⟨Z3200,(R Z5824 u56 56),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3373,Z6941,(R u65 Z33 65)⟩,⟨(R Z1036 u82 82),Z4328,Z7838,(R Z1036 u82 82)⟩,⟨Z1848,Z4935,Z1848,Z1848⟩,⟨Z2683,Z5415,Z2683,Z2683⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3620,(R (R Z7080 u7 7) u71 71),(R (R Z402 u71 71) u104 104)⟩,⟨Z1240,Z4536,Z1240,Z1240⟩,⟨(R u44 Z2128 44),(R Z5078 u36 36),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2838,Z5578,Z2838,Z2838⟩⟩,⟨⟨Z674,Z3873,(R (R Z7309 u18 18) u82 82),Z674⟩,⟨Z1505,Z4688,Z1505,Z1505⟩,⟨Z2368,Z5164,Z2368,Z2368⟩,⟨Z3096,(R Z5716 u36 36),Z3096,Z3096⟩⟩,⟨⟨Z796,(R Z4107 u56 56),(R (R Z7517 u18 18) u82 82),Z796⟩,⟨Z1620,(R Z4820 u8 8),Z1620,Z1620⟩,⟨(R (R Z2487 u104 104) u108 108),Z5292,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨(R Z3234 u59 59),(R Z5857 u56 56),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3458,Z6976,(R u65 Z116 65)⟩,⟨(R u21 Z1103 21),Z4366,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1889 101),Z4988,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2699,(R Z5450 u56 56),Z2699,Z2699⟩⟩,⟨⟨(R u74 Z504 74),Z3696,(R (R Z7113 u7 7) u71 71),(R u74 Z504 74)⟩,⟨(R (R (R Z1332 u10 10) u18 18) u25 25),(R (R Z4574 u36 36) u56 56),(R (R (R Z1332 u10 10) u18 18) u25 25),(R (R (R Z1332 u10 10) u18 18) u25 25)⟩,⟨(R (R Z2217 u108 108) u123 123),Z5097,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨Z2894,Z5607,Z2894,Z2894⟩⟩,⟨⟨(R u74 Z702 74),(R Z3982 u8 8),Z7361,(R u74 Z702 74)⟩,⟨Z1522,Z4732,Z1522,Z1522⟩,⟨Z2411,Z5181,Z2411,Z2411⟩,⟨(R u121 Z3138 121),(R Z5761 u36 36),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z817,Z4154,(R (R Z7556 u18 18) u82 82),Z817⟩,⟨Z1646,(R (R Z4866 u8 8) u36 36),Z1646,Z1646⟩,⟨(R Z2567 u18 18),Z5322,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3267,(R (R Z6738 u7 7) u71 71),Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z182,Z3519,Z7024,Z182⟩,⟨(R Z1147 u82 82),Z4442,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1937 101),Z5026,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2762,(R Z5484 u56 56),Z2762,Z2762⟩⟩,⟨⟨(R u91 Z555 91),Z3776,(R (R Z7135 u7 7) u71 71),(R u91 Z555 91)⟩,⟨(R u27 Z1398 27),Z4614,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5116,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2932 121),(R Z5659 u56 56),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z721,(R Z4014 u8 8),(R (R Z7409 u18 18) u82 82),Z721⟩,⟨Z1541,(R Z4767 u8 8),Z1541,Z1541⟩,⟨Z2432,(R Z5204 u56 56),Z2432,Z2432⟩,⟨Z3180,(R (R Z5785 u36 36) u56 56),Z3180,Z3180⟩⟩,⟨⟨(R u65 Z872 65),Z4208,Z7657,(R u65 Z872 65)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z4889 u8 8),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2616 u59 59),(R Z5359 u56 56),(R Z2616 u59 59),(R Z2616 u59 59)⟩,⟨Z3295,(R (R Z6804 u18 18) u82 82),Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3315,Z6920,(R u65 Z21 65)⟩,⟨Z1009,Z4288,Z7762,Z1009⟩,⟨(R Z1788 u36 36),(R Z4917 u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2656,(R Z5399 u56 56),Z2656,Z2656⟩⟩,⟨⟨Z289,Z3591,(R (R Z7065 u7 7) u71 71),Z289⟩,⟨(R (R Z1227 u8 8) u56 56),Z4502,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),Z5064,(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56)⟩,⟨Z2802,Z5527,Z2802,Z2802⟩⟩,⟨⟨Z624,Z3839,(R (R Z7170 u7 7) u71 71),Z624⟩,⟨Z1476,Z4664,Z1476,Z1476⟩,⟨Z2335,(R Z5150 u36 36),Z2335,Z2335⟩,⟨(R u121 Z2976 121),Z5696,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z774 u71 71),Z4064,Z7486,(R Z774 u71 71)⟩,⟨(R u27 Z1572 27),(R Z4799 u8 8),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u44 (R u40 Z2453 40) 44),Z5252,(R u44 (R u40 Z2453 40) 44),(R u44 (R u40 Z2453 40) 44)⟩,⟨Z3204,Z5841,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3380,(R (R Z6947 u18 18) u82 82),(R u1 Z39 1)⟩,⟨Z1040,Z4338,Z7846,Z1040⟩,⟨(R (R Z1866 u104 104) u108 108),Z4947,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2687,(R Z5427 u56 56),Z2687,Z2687⟩⟩,⟨⟨Z406,Z3642,(R (R (R (R Z7085 u7 7) u18 18) u71 71) u82 82),Z406⟩,⟨Z1244,Z4542,Z1244,Z1244⟩,⟨(R u74 Z2150 74),Z5083,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2850,Z5587,Z2850,Z2850⟩⟩,⟨⟨Z681,Z3879,(R (R Z7315 u18 18) u82 82),Z681⟩,⟨Z1509,Z4704,Z1509,Z1509⟩,⟨Z2376,Z5169,Z2376,Z2376⟩,⟨(R (R Z3102 u108 108) u123 123),(R Z5734 u56 56),(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨(R Z803 u8 8),Z4116,(R (R Z7525 u18 18) u82 82),(R Z803 u8 8)⟩,⟨Z1627,(R Z4840 u8 8),Z1627,Z1627⟩,⟨(R u121 Z2519 121),Z5296,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3245,(R Z5864 u56 56),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3465,Z6986,(R u65 Z130 65)⟩,⟨Z1110,Z4380,Z1110,Z1110⟩,⟨(R u101 Z1893 101),Z4995,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z5460 u56 56),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u74 Z509 74),Z3742,(R (R Z7118 u7 7) u71 71),(R u74 Z509 74)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z4580 u36 36),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2222 u123 123),Z5101,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨Z2903,Z5633,Z2903,Z2903⟩⟩,⟨⟨Z706,(R Z3990 u8 8),Z7385,Z706⟩,⟨Z1529,(R Z4752 u8 8),Z1529,Z1529⟩,⟨Z2416,Z5185,Z2416,Z2416⟩,⟨(R u121 Z3149 121),(R Z5771 u36 36),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z821,Z4164,(R (R Z7561 u18 18) u82 82),Z821⟩,⟨Z1650,(R (R Z4872 u8 8) u56 56),Z1650,Z1650⟩,⟨Z2578,Z5328,Z2578,Z2578⟩,⟨Z3274,(R (R Z6744 u7 7) u71 71),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z187,Z3546,Z7029,Z187⟩,⟨(R u21 Z1152 21),(R Z4456 u56 56),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1941 101),Z5036,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z5492,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z565,Z3786,(R (R Z7141 u7 7) u71 71),Z565⟩,⟨(R u27 Z1402 27),Z4624,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2281 37),Z5122,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2942 121),(R (R Z5668 u36 36) u56 56),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z728,(R Z4022 u8 8),Z7432,Z728⟩,⟨Z1546,(R Z4776 u8 8),Z1546,Z1546⟩,⟨(R u44 Z2436 44),Z5215,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3184,Z5796,Z3184,Z3184⟩⟩,⟨⟨(R u27 Z945 27),Z4222,Z7675,(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z4896 u8 8),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2623,Z5366,Z2623,Z2623⟩,⟨Z3299,Z6882,Z3299,Z3299⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3304,(R (R Z6890 u7 7) u71 71),(R u1 Z6 1)⟩,⟨(R u91 Z971 91),(R Z4240 u56 56),Z7694,(R u91 Z971 91)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z4902 u8 8),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2632,(R Z5377 u36 36),Z2632,Z2632⟩⟩,⟨⟨Z192,Z3566,Z7034,Z192⟩,⟨(R (R Z1197 u71 71) u85 85),Z4470,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u40 (R u37 Z1961 37) 40),Z5042,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,⟨Z2783,(R Z5503 u56 56),Z2783,Z2783⟩⟩,⟨⟨(R Z586 u10 10),Z3811,(R (R Z7159 u7 7) u71 71),(R Z586 u10 10)⟩,⟨(R u91 Z1423 91),Z4640,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2304 101),Z5129,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2949 57),Z5677,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z749 u7 7),(R (R Z4034 u8 8) u56 56),Z7448,(R Z749 u7 7)⟩,⟨Z1552,(R Z4784 u8 8),Z1552,Z1552⟩,⟨(R u44 Z2442 44),(R Z5231 u56 56),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3193,(R Z5811 u56 56),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3337,Z6929,(R u65 Z26 65)⟩,⟨Z1021,(R Z4300 u56 56),Z7788,Z1021⟩,⟨Z1811,Z4924,Z1811,Z1811⟩,⟨Z2676,Z5406,Z2676,Z2676⟩⟩,⟨⟨Z298,Z3603,(R (R Z7071 u7 7) u71 71),Z298⟩,⟨Z1233,(R Z4516 u36 36),Z1233,Z1233⟩,⟨(R u121 Z2093 121),Z5070,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2821,(R (R Z5547 u36 36) u56 56),Z2821,Z2821⟩⟩,⟨⟨Z665,Z3859,Z7296,Z665⟩,⟨(R (R Z1498 u85 85) u89 89),Z4674,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2348,(R Z5155 u36 36),Z2348,Z2348⟩,⟨(R u121 Z2981 121),(R Z5703 u56 56),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z780,(R Z4084 u36 36),(R (R Z7507 u18 18) u82 82),Z780⟩,⟨(R u91 Z1590 91),(R Z4807 u8 8),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2471,(R Z5270 u36 36),Z2471,Z2471⟩,⟨Z3209,(R Z5848 u56 56),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3443,(R (R Z6954 u18 18) u82 82),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4348,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1878 37),Z4967,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2692,Z5440,Z2692,Z2692⟩⟩,⟨⟨(R u74 Z488 74),Z3668,(R (R (R (R Z7092 u7 7) u18 18) u71 71) u82 82),(R u74 Z488 74)⟩,⟨Z1249,Z4552,Z1249,Z1249⟩,⟨(R u74 Z2163 74),Z5089,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2857,(R Z5594 u56 56),Z2857,Z2857⟩⟩,⟨⟨(R Z692 u10 10),Z3886,Z7333,(R Z692 u10 10)⟩,⟨Z1514,(R Z4718 u56 56),Z1514,Z1514⟩,⟨Z2381,(R Z5174 u56 56),Z2381,Z2381⟩,⟨(R u57 Z3111 57),(R Z5748 u56 56),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z810,Z4130,(R (R Z7533 u18 18) u82 82),Z810⟩,⟨Z1635,(R (R Z4849 u8 8) u36 36),Z1635,Z1635⟩,⟨Z2541,(R Z5307 u56 56),Z2541,Z2541⟩,⟨(R Z3258 u123 123),(R (R Z6713 u7 7) u71 71),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3475,Z7003,(R (R Z166 u8 8) u36 36)⟩,⟨Z1137,(R Z4406 u56 56),Z1137,Z1137⟩,⟨(R u101 Z1898 101),Z5005,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2732 101),(R Z5472 u36 36),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3749,(R (R Z7125 u7 7) u71 71),(R u27 Z522 27)⟩,⟨(R u91 Z1388 91),Z4594,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2230 44),Z5107,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z2911 u104 104),(R Z5647 u56 56),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z711,(R Z4000 u8 8),Z7394,Z711⟩,⟨Z1534,(R Z4759 u8 8),Z1534,Z1534⟩,⟨Z2425,Z5191,Z2425,Z2425⟩,⟨Z3166,(R Z5776 u36 36),Z3166,Z3166⟩⟩,⟨⟨Z826,Z4180,Z7638,Z826⟩,⟨Z1655,(R Z4882 u8 8),Z1655,Z1655⟩,⟨(R Z2589 u82 82),Z5347,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨(R Z3286 u56 56),Z6776,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3308,(R (R Z6896 u7 7) u71 71),(R u1 Z11 1)⟩,⟨(R u91 Z980 91),Z4250,Z7720,(R u91 Z980 91)⟩,⟨Z1760,Z4908,Z1760,Z1760⟩,⟨(R Z2642 u123 123),(R Z5381 u36 36),(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨Z247,Z3572,(R (R Z7056 u7 7) u71 71),Z247⟩,⟨Z1201,Z4480,Z1201,Z1201⟩,⟨(R u101 Z1995 101),Z5048,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2791,Z5509,Z2791,Z2791⟩⟩,⟨⟨(R u74 Z602 74),Z3820,(R (R Z7163 u7 7) u71 71),(R u74 Z602 74)⟩,⟨(R u91 Z1427 91),Z4650,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2313 101),(R Z5134 u56 56),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2953 57),Z5688,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z757,(R Z4042 u8 8),Z7476,Z757⟩,⟨(R u27 Z1559 27),(R Z4790 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u44 (R u40 Z2446 40) 44),Z5241,(R u44 (R u40 Z2446 40) 44),(R u44 (R u40 Z2446 40) 44)⟩,⟨Z3197,Z5817,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3353,Z6934,(R u65 Z30 65)⟩,⟨Z1033,Z4320,Z7795,Z1033⟩,⟨Z1815,Z4931,Z1815,Z1815⟩,⟨Z2680,Z5411,Z2680,Z2680⟩⟩,⟨⟨Z396,Z3616,(R (R Z7077 u7 7) u71 71),Z396⟩,⟨Z1237,Z4528,Z1237,Z1237⟩,⟨Z2112,Z5074,Z2112,Z2112⟩,⟨Z2833,(R Z5568 u56 56),Z2833,Z2833⟩⟩,⟨⟨Z670,Z3864,Z7304,Z670⟩,⟨Z1502,Z4682,Z1502,Z1502⟩,⟨(R Z2355 u38 38),(R Z5161 u56 56),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u44 Z3069 44),(R Z5711 u36 36),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z789,Z4098,(R (R Z7512 u18 18) u82 82),Z789⟩,⟨(R u91 Z1597 91),(R Z4812 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2484 u108 108),Z5282,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3219,Z5854,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3451,(R (R Z6958 u18 18) u82 82),(R u1 Z90 1)⟩,⟨(R u21 Z1097 21),Z4360,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1883 37),Z4984,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2696,Z5446,Z2696,Z2696⟩⟩,⟨⟨(R u74 Z499 74),Z3691,(R (R Z7108 u7 7) u71 71),(R u74 Z499 74)⟩,⟨Z1307,(R Z4566 u36 36),Z1307,Z1307⟩,⟨(R u44 Z2175 44),Z5093,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2889,Z5601,Z2889,Z2889⟩⟩,⟨⟨(R u74 Z698 74),(R Z3976 u8 8),Z7349,(R u74 Z698 74)⟩,⟨Z1518,Z4726,Z1518,Z1518⟩,⟨Z2392,Z5178,Z2392,Z2392⟩,⟨(R u121 Z3132 121),(R (R Z5757 u36 36) u56 56),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z814,Z4148,(R (R Z7552 u18 18) u82 82),Z814⟩,⟨Z1642,(R (R Z4863 u8 8) u36 36),Z1642,Z1642⟩,⟨Z2558,Z5318,Z2558,Z2558⟩,⟨(R Z3263 u123 123),(R (R Z6732 u7 7) u71 71),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨Z176,Z3512,Z7008,Z176⟩,⟨(R (R Z1144 u82 82) u85 85),Z4424,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u101 Z1903 101),(R Z5020 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2748 u85 85),Z5479,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u91 Z548 91),Z3756,(R (R Z7132 u7 7) u71 71),(R u91 Z548 91)⟩,⟨(R u27 Z1395 27),(R Z4608 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2239 44),Z5112,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2924 57),Z5656,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u74 Z715 74),(R Z4008 u8 8),(R (R Z7405 u18 18) u82 82),(R u74 Z715 74)⟩,⟨Z1538,(R (R Z4764 u8 8) u56 56),Z1538,Z1538⟩,⟨Z2429,(R Z5198 u36 36),Z2429,Z2429⟩,⟨Z3175,(R Z5782 u36 36),Z3175,Z3175⟩⟩,⟨⟨Z830,Z4188,Z7650,Z830⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4886 u8 8),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2593 u82 82),Z5354,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3292,(R (R Z6800 u18 18) u82 82),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3312,(R (R Z6900 u7 7) u71 71),(R (R u1 Z18 1) u5 5)⟩,⟨Z995,Z4278,Z7754,Z995⟩,⟨Z1765,Z4914,Z1765,Z1765⟩,⟨Z2647,Z5390,Z2647,Z2647⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3578,(R (R Z7062 u7 7) u71 71),(R (R Z272 u5 5) u38 38)⟩,⟨Z1212,Z4490,Z1212,Z1212⟩,⟨(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),Z5060,(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56)⟩,⟨Z2797,Z5523,Z2797,Z2797⟩⟩,⟨⟨(R Z616 u108 108),Z3830,(R (R Z7167 u7 7) u71 71),(R Z616 u108 108)⟩,⟨Z1447,(R Z4659 u56 56),Z1447,Z1447⟩,⟨(R u101 Z2322 101),Z5141,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2973 121),Z5693,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z771 u71 71),Z4050,Z7481,(R Z771 u71 71)⟩,⟨(R u27 Z1566 27),(R (R Z4795 u8 8) u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u40 Z2450 40),Z5247,(R u40 Z2450 40),(R u40 Z2450 40)⟩,⟨Z3201,(R Z5828 u56 56),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3375,Z6942,(R u65 Z34 65)⟩,⟨(R Z1037 u82 82),(R Z4332 u36 36),Z7839,(R Z1037 u82 82)⟩,⟨Z1854,Z4939,Z1854,Z1854⟩,⟨Z2684,Z5416,Z2684,Z2684⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3633,(R (R Z7081 u7 7) u71 71),(R (R Z403 u71 71) u104 104)⟩,⟨Z1241,(R Z4538 u56 56),Z1241,Z1241⟩,⟨(R u44 Z2131 44),Z5079,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2839,Z5579,Z2839,Z2839⟩⟩,⟨⟨Z675,Z3874,(R (R Z7310 u18 18) u82 82),Z675⟩,⟨Z1506,Z4690,Z1506,Z1506⟩,⟨Z2369,Z5165,Z2369,Z2369⟩,⟨(R (R Z3099 u108 108) u123 123),Z5718,(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨(R Z799 u8 8),(R Z4108 u56 56),(R (R Z7519 u18 18) u82 82),(R Z799 u8 8)⟩,⟨Z1621,(R (R Z4822 u8 8) u56 56),Z1621,Z1621⟩,⟨(R u57 Z2490 57),Z5293,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3237 u59 59),Z5860,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3460,Z6977,(R u65 Z117 65)⟩,⟨(R u21 Z1104 21),Z4368,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1890 101),Z4989,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2700,Z5451,Z2700,Z2700⟩⟩,⟨⟨(R u74 Z506 74),Z3713,(R (R Z7115 u7 7) u71 71),(R u74 Z506 74)⟩,⟨(R u74 Z1345 74),(R (R Z4575 u36 36) u56 56),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R (R Z2219 u108 108) u123 123),(R Z5098 u56 56),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨Z2896,(R Z5616 u36 36),Z2896,Z2896⟩⟩,⟨⟨(R u74 Z703 74),(R Z3984 u8 8),Z7365,(R u74 Z703 74)⟩,⟨Z1524,(R (R Z4741 u8 8) u36 36),Z1524,Z1524⟩,⟨Z2412,Z5182,Z2412,Z2412⟩,⟨(R u121 Z3142 121),(R Z5765 u36 36),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z818,Z4156,(R (R Z7558 u18 18) u82 82),Z818⟩,⟨Z1647,(R (R Z4867 u8 8) u36 36),Z1647,Z1647⟩,⟨Z2568,(R Z5323 u56 56),Z2568,Z2568⟩,⟨Z3268,(R (R Z6739 u7 7) u71 71),Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z184,Z3524,Z7025,Z184⟩,⟨Z1148,Z4444,Z1148,Z1148⟩,⟨(R u101 Z1938 101),Z5029,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2771,Z5487,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z557 91),Z3780,(R (R Z7136 u7 7) u71 71),(R u91 Z557 91)⟩,⟨(R u27 Z1399 27),Z4616,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5119,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2933 121),Z5660,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z724,(R Z4016 u8 8),Z7428,Z724⟩,⟨Z1542,(R Z4768 u8 8),Z1542,Z1542⟩,⟨Z2433,Z5205,Z2433,Z2433⟩,⟨Z3181,(R Z5788 u36 36),Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),Z4210,Z7658,(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z4890 u8 8) u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2618 u59 59),Z5360,(R Z2618 u59 59),(R Z2618 u59 59)⟩,⟨Z3296,Z6833,Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3316,Z6921,(R u65 Z22 65)⟩,⟨(R Z1010 u18 18),Z4290,Z7765,(R Z1010 u18 18)⟩,⟨Z1797,Z4918,Z1797,Z1797⟩,⟨Z2662,Z5400,Z2662,Z2662⟩⟩,⟨⟨Z294,Z3593,(R (R Z7066 u7 7) u71 71),Z294⟩,⟨Z1228,Z4504,Z1228,Z1228⟩,⟨(R (R u40 (R (R Z2036 u8 8) u36 36) 40) u56 56),Z5065,(R (R u40 (R (R Z2036 u8 8) u36 36) 40) u56 56),(R (R u40 (R (R Z2036 u8 8) u36 36) 40) u56 56)⟩,⟨Z2803,(R Z5528 u56 56),Z2803,Z2803⟩⟩,⟨⟨Z628,Z3840,(R (R Z7171 u7 7) u71 71),Z628⟩,⟨Z1483,Z4666,Z1483,Z1483⟩,⟨Z2339,(R Z5151 u36 36),Z2339,Z2339⟩,⟨(R u121 Z2977 121),(R Z5698 u56 56),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z775 u71 71),Z4070,(R (R Z7501 u18 18) u82 82),(R Z775 u71 71)⟩,⟨(R u91 Z1580 91),(R Z4801 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u44 Z2454 44),Z5253,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3205,(R Z5843 u56 56),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3432,(R (R Z6948 u18 18) u82 82),(R u1 Z42 1)⟩,⟨(R Z1041 u82 82),Z4340,Z7850,(R Z1041 u82 82)⟩,⟨(R Z1867 u104 104),(R Z4948 u56 56),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2688,Z5431,Z2688,Z2688⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3645,(R (R (R (R Z7086 u7 7) u18 18) u71 71) u82 82),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1245,Z4544,Z1245,Z1245⟩,⟨(R u74 Z2152 74),(R Z5084 u56 56),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2853,(R Z5588 u36 36),Z2853,Z2853⟩⟩,⟨⟨Z685,Z3880,(R (R Z7317 u18 18) u82 82),Z685⟩,⟨Z1510,(R Z4710 u56 56),Z1510,Z1510⟩,⟨Z2377,Z5170,Z2377,Z2377⟩,⟨(R (R Z3103 u108 108) u123 123),Z5735,(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨Z805,Z4120,(R (R Z7526 u18 18) u82 82),Z805⟩,⟨Z1628,(R Z4842 u8 8),Z1628,Z1628⟩,⟨(R u121 Z2523 121),Z5300,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3246,Z5866,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z141,Z3469,Z6988,Z141⟩,⟨Z1111,(R Z4384 u36 36),Z1111,Z1111⟩,⟨(R u101 Z1894 101),Z4996,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2712 37),Z5463,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u74 Z510 74),Z3743,(R (R Z7119 u7 7) u71 71),(R u74 Z510 74)⟩,⟨(R u91 Z1379 91),(R Z4582 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2224 44),Z5102,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R Z2906 u104 104),(R Z5634 u56 56),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z707,(R Z3992 u8 8),Z7386,Z707⟩,⟨Z1530,(R Z4753 u8 8),Z1530,Z1530⟩,⟨Z2417,(R Z5187 u56 56),Z2417,Z2417⟩,⟨(R u121 Z3150 121),(R Z5772 u36 36),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z822,Z4166,(R (R Z7563 u18 18) u82 82),Z822⟩,⟨Z1651,(R Z4874 u8 8),Z1651,Z1651⟩,⟨Z2579,Z5333,Z2579,Z2579⟩,⟨Z3276,(R (R Z6745 u7 7) u71 71),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z188,Z3548,Z7030,Z188⟩,⟨Z1181,Z4458,Z1181,Z1181⟩,⟨(R Z1957 u104 104),Z5037,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R Z2778 u38 38),Z5493,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u44 Z574 44),Z3789,(R (R Z7142 u7 7) u71 71),(R u44 Z574 44)⟩,⟨(R u27 Z1403 27),Z4626,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2284 37),(R Z5123 u56 56),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R Z5669 u36 36),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z731,(R Z4024 u8 8),Z7438,Z731⟩,⟨Z1548,(R Z4777 u8 8),Z1548,Z1548⟩,⟨(R u40 Z2437 40),(R Z5218 u56 56),(R u40 Z2437 40),(R u40 Z2437 40)⟩,⟨Z3186,Z5797,Z3186,Z3186⟩⟩,⟨⟨(R u27 Z954 27),Z4226,Z7678,(R u27 Z954 27)⟩,⟨Z1712,(R (R Z4898 u8 8) u56 56),Z1712,Z1712⟩,⟨Z2624,(R Z5369 u56 56),Z2624,Z2624⟩,⟨Z3300,(R (R Z6885 u7 7) u71 71),Z3300,Z3300⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3305,(R (R Z6891 u7 7) u71 71),(R u1 Z7 1)⟩,⟨(R u91 Z973 91),Z4242,Z7702,(R u91 Z973 91)⟩,⟨(R Z1737 u38 38),Z4904,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2636,(R (R Z5378 u36 36) u56 56),Z2636,Z2636⟩⟩,⟨⟨Z193,Z3568,Z7035,Z193⟩,⟨(R (R Z1198 u71 71) u85 85),Z4472,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u37 Z1969 37),(R Z5043 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2784,(R Z5504 u56 56),Z2784,Z2784⟩⟩,⟨⟨(R u74 Z592 74),Z3813,(R (R Z7160 u7 7) u71 71),(R u74 Z592 74)⟩,⟨(R u91 Z1424 91),Z4644,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2307 101),Z5131,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2950 57),Z5680,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z751,(R (R Z4036 u8 8) u56 56),Z7450,Z751⟩,⟨Z1553,(R Z4785 u8 8),Z1553,Z1553⟩,⟨(R u40 Z2443 40),Z5235,(R u40 Z2443 40),(R u40 Z2443 40)⟩,⟨Z3194,(R Z5812 u56 56),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3339,Z6930,(R u65 Z27 65)⟩,⟨Z1022,Z4302,Z7789,Z1022⟩,⟨Z1812,Z4925,Z1812,Z1812⟩,⟨Z2677,(R Z5408 u56 56),Z2677,Z2677⟩⟩,⟨⟨Z390,Z3613,(R (R Z7072 u7 7) u71 71),Z390⟩,⟨Z1234,Z4520,Z1234,Z1234⟩,⟨(R u121 Z2096 121),Z5071,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2824,(R Z5550 u36 36),Z2824,Z2824⟩⟩,⟨⟨Z666,Z3860,Z7301,Z666⟩,⟨(R (R Z1499 u85 85) u89 89),(R Z4678 u56 56),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R Z2350 u38 38),(R Z5156 u36 36),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2982 121),(R Z5704 u56 56),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z781,Z4088,(R (R Z7509 u18 18) u82 82),Z781⟩,⟨(R u91 Z1591 91),(R (R Z4809 u8 8) u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2477,(R (R Z5273 u36 36) u56 56),Z2477,Z2477⟩,⟨Z3210,(R Z5849 u56 56),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3446,(R (R Z6955 u18 18) u82 82),(R u65 Z68 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z4354 u56 56),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1879 37),Z4972,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2693,Z5443,Z2693,Z2693⟩⟩,⟨⟨(R u74 Z489 74),Z3670,(R (R (R (R Z7093 u7 7) u18 18) u71 71) u82 82),(R u74 Z489 74)⟩,⟨Z1250,(R Z4556 u36 36),Z1250,Z1250⟩,⟨(R Z2164 u108 108),Z5090,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2858,Z5595,Z2858,Z2858⟩⟩,⟨⟨(R Z694 u10 10),Z3890,Z7337,(R Z694 u10 10)⟩,⟨Z1515,(R Z4720 u56 56),Z1515,Z1515⟩,⟨Z2382,Z5175,Z2382,Z2382⟩,⟨(R u57 Z3112 57),(R Z5749 u56 56),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z811,Z4134,(R (R Z7534 u18 18) u82 82),Z811⟩,⟨Z1636,(R (R Z4855 u8 8) u56 56),Z1636,Z1636⟩,⟨Z2542,(R Z5308 u56 56),Z2542,Z2542⟩,⟨(R Z3259 u123 123),(R (R Z6717 u18 18) u82 82),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3508,Z7004,(R (R Z167 u8 8) u36 36)⟩,⟨Z1141,(R Z4408 u56 56),Z1141,Z1141⟩,⟨(R u101 Z1899 101),(R Z5013 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2734 101),Z5473,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3750,(R (R Z7126 u7 7) u71 71),(R u27 Z531 27)⟩,⟨(R u91 Z1390 91),Z4596,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2233 44),Z5108,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2915 57),(R Z5649 u56 56),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z712,(R Z4002 u8 8),(R (R Z7399 u18 18) u82 82),Z712⟩,⟨Z1535,(R Z4760 u8 8),Z1535,Z1535⟩,⟨Z2426,Z5192,Z2426,Z2426⟩,⟨Z3172,(R Z5778 u36 36),Z3172,Z3172⟩⟩,⟨⟨Z827,Z4182,Z7640,Z827⟩,⟨Z1656,(R Z4883 u8 8),Z1656,Z1656⟩,⟨(R Z2590 u82 82),(R Z5348 u56 56),(R Z2590 u82 82),(R Z2590 u82 82)⟩,⟨(R Z3288 u56 56),(R (R Z6794 u18 18) u82 82),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3309,(R (R Z6897 u7 7) u71 71),(R u1 Z15 1)⟩,⟨(R u91 Z982 91),Z4252,Z7721,(R u91 Z982 91)⟩,⟨Z1761,Z4909,Z1761,Z1761⟩,⟨(R Z2644 u123 123),Z5383,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3574,(R (R Z7057 u7 7) u71 71),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1202,Z4484,Z1202,Z1202⟩,⟨(R u101 Z1996 101),Z5049,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2792,Z5514,Z2792,Z2792⟩⟩,⟨⟨(R u74 Z603 74),Z3821,(R (R Z7164 u7 7) u71 71),(R u74 Z603 74)⟩,⟨(R u91 Z1428 91),Z4652,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2316 101),Z5135,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2954 57),(R Z5689 u56 56),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z760,(R Z4044 u8 8),Z7477,Z760⟩,⟨(R u27 Z1560 27),(R Z4792 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u44 Z2447 44),Z5242,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3198,(R Z5819 u56 56),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3359,Z6935,(R u65 Z31 65)⟩,⟨Z1034,Z4322,Z7835,Z1034⟩,⟨Z1817,Z4932,Z1817,Z1817⟩,⟨Z2681,(R Z5412 u56 56),Z2681,Z2681⟩⟩,⟨⟨(R Z400 u71 71),Z3618,(R (R Z7078 u7 7) u71 71),(R Z400 u71 71)⟩,⟨Z1238,Z4530,Z1238,Z1238⟩,⟨Z2117,Z5075,Z2117,Z2117⟩,⟨Z2834,Z5572,Z2834,Z2834⟩⟩,⟨⟨Z671,Z3866,Z7305,Z671⟩,⟨Z1503,Z4684,Z1503,Z1503⟩,⟨Z2358,Z5162,Z2358,Z2358⟩,⟨(R Z3074 u59 59),(R (R Z5713 u36 36) u56 56),(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z790,Z4100,(R (R Z7513 u18 18) u82 82),Z790⟩,⟨(R u91 Z1598 91),(R (R Z4816 u8 8) u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2485 u104 104),Z5285,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3221,Z5855,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3452,Z6971,(R u1 Z91 1)⟩,⟨(R u21 Z1098 21),Z4362,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1885 37),Z4985,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2697,Z5447,Z2697,Z2697⟩⟩,⟨⟨(R u74 Z500 74),Z3692,(R (R Z7109 u7 7) u71 71),(R u74 Z500 74)⟩,⟨(R (R Z1330 u10 10) u25 25),(R Z4568 u36 36),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2207,Z5095,Z2207,Z2207⟩,⟨Z2890,(R Z5604 u56 56),Z2890,Z2890⟩⟩,⟨⟨Z699,(R Z3978 u8 8),Z7350,Z699⟩,⟨Z1519,Z4728,Z1519,Z1519⟩,⟨Z2401,(R Z5179 u56 56),Z2401,Z2401⟩,⟨(R u121 Z3136 121),(R Z5759 u36 36),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z815,(R Z4150 u36 36),(R (R Z7554 u18 18) u82 82),Z815⟩,⟨Z1643,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1643,Z1643⟩,⟨(R Z2563 u18 18),Z5320,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3264,(R (R Z6733 u7 7) u71 71),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z178,Z3515,Z7022,Z178⟩,⟨(R Z1145 u85 85),Z4428,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1904 101),Z5021,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2753,Z5480,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z550 91),Z3763,(R (R Z7133 u7 7) u71 71),(R u91 Z550 91)⟩,⟨(R u27 Z1396 27),Z4610,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2242 44),Z5113,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z5657,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R u74 Z716 74),(R (R Z4010 u8 8) u36 36),(R (R Z7406 u18 18) u82 82),(R u74 Z716 74)⟩,⟨Z1539,(R Z4765 u8 8),Z1539,Z1539⟩,⟨Z2430,Z5199,Z2430,Z2430⟩,⟨Z3178,(R (R Z5783 u36 36) u56 56),Z3178,Z3178⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4196,Z7654,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z4887 u8 8),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2594,Z5356,Z2594,Z2594⟩,⟨Z3293,(R (R Z6801 u18 18) u82 82),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3313,Z6917,(R u65 Z19 65)⟩,⟨Z999,Z4280,Z7755,Z999⟩,⟨(R Z1786 u36 36),Z4915,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2649,Z5397,Z2649,Z2649⟩⟩,⟨⟨Z285,Z3579,(R (R Z7063 u7 7) u71 71),Z285⟩,⟨(R (R Z1224 u8 8) u56 56),Z4492,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),Z5061,(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40)⟩,⟨Z2800,Z5525,Z2800,Z2800⟩⟩,⟨⟨Z618,Z3833,(R (R Z7168 u7 7) u71 71),Z618⟩,⟨(R u21 Z1455 21),(R Z4660 u56 56),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2325,(R Z5144 u56 56),Z2325,Z2325⟩,⟨(R u121 Z2974 121),(R Z5694 u56 56),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z772 u71 71),Z4052,Z7482,(R Z772 u71 71)⟩,⟨(R u27 Z1570 27),(R Z4796 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2451,Z5249,Z2451,Z2451⟩,⟨Z3202,(R Z5839 u56 56),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z35,Z3376,Z6943,Z35⟩,⟨(R Z1038 u82 82),Z4334,Z7840,(R Z1038 u82 82)⟩,⟨Z1860,Z4940,Z1860,Z1860⟩,⟨Z2685,Z5417,Z2685,Z2685⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3635,(R (R (R (R Z7083 u7 7) u18 18) u71 71) u82 82),(R (R Z404 u71 71) u104 104)⟩,⟨Z1242,(R Z4539 u56 56),Z1242,Z1242⟩,⟨(R Z2142 u10 10),Z5081,(R Z2142 u10 10),(R Z2142 u10 10)⟩,⟨Z2840,(R Z5581 u56 56),Z2840,Z2840⟩⟩,⟨⟨Z679,Z3875,(R (R Z7311 u18 18) u82 82),Z679⟩,⟨Z1507,(R Z4696 u56 56),Z1507,Z1507⟩,⟨Z2371,Z5166,Z2371,Z2371⟩,⟨(R Z3100 u123 123),Z5725,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨(R Z801 u8 8),Z4112,(R (R Z7520 u18 18) u82 82),(R Z801 u8 8)⟩,⟨Z1622,(R Z4824 u8 8),Z1622,Z1622⟩,⟨(R u57 Z2493 57),(R Z5294 u56 56),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3239,Z5861,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3462,Z6979,(R u65 Z118 65)⟩,⟨(R u21 Z1105 21),Z4374,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1891 101),(R Z4992 u36 36),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2703 37),Z5453,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u74 Z507 74),Z3727,(R (R Z7116 u7 7) u71 71),(R u74 Z507 74)⟩,⟨(R u74 Z1352 74),(R (R Z4576 u36 36) u56 56),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R Z2220 u108 108) u123 123),Z5099,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨Z2898,Z5618,Z2898,Z2898⟩⟩,⟨⟨(R u74 Z704 74),(R Z3986 u8 8),Z7383,(R u74 Z704 74)⟩,⟨Z1527,(R (R Z4747 u8 8) u56 56),Z1527,Z1527⟩,⟨Z2414,(R Z5183 u56 56),Z2414,Z2414⟩,⟨(R u121 Z3143 121),(R Z5767 u36 36),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z819,Z4160,(R (R Z7559 u18 18) u82 82),Z819⟩,⟨Z1648,(R Z4869 u8 8),Z1648,Z1648⟩,⟨Z2570,Z5326,Z2570,Z2570⟩,⟨Z3270,(R (R Z6742 u7 7) u71 71),Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z185,Z3525,Z7026,Z185⟩,⟨(R u21 Z1149 21),Z4446,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1939 101),Z5033,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z5490 u56 56),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3783,(R (R Z7139 u7 7) u71 71),(R u91 Z558 91)⟩,⟨(R u27 Z1400 27),Z4620,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2276,Z5120,Z2276,Z2276⟩,⟨(R u121 Z2939 121),Z5662,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z725,(R Z4018 u8 8),Z7429,Z725⟩,⟨Z1544,(R Z4769 u8 8),Z1544,Z1544⟩,⟨Z2434,Z5213,Z2434,Z2434⟩,⟨Z3182,Z5789,Z3182,Z3182⟩⟩,⟨⟨Z936,Z4212,Z7673,Z936⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z4891 u8 8),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2619 u59 59),Z5361,(R Z2619 u59 59),(R Z2619 u59 59)⟩,⟨Z3297,Z6836,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,Z6926,(R u65 Z23 65)⟩,⟨(R Z1011 u18 18),Z4292,Z7767,(R Z1011 u18 18)⟩,⟨Z1799,Z4919,Z1799,Z1799⟩,⟨(R (R Z2673 u36 36) u56 56),Z5401,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨Z295,Z3595,(R (R Z7067 u7 7) u71 71),Z295⟩,⟨Z1229,Z4506,Z1229,Z1229⟩,⟨(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),Z5066,(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56)⟩,⟨Z2804,Z5529,Z2804,Z2804⟩⟩,⟨⟨(R Z640 u5 5),Z3841,(R (R Z7172 u7 7) u71 71),(R Z640 u5 5)⟩,⟨(R (R Z1494 u85 85) u89 89),Z4668,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2341,(R Z5152 u36 36),Z2341,Z2341⟩,⟨(R u121 Z2978 121),Z5699,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z776 u71 71),Z4074,(R (R Z7502 u18 18) u82 82),(R Z776 u71 71)⟩,⟨(R u91 Z1584 91),(R (R Z4803 u8 8) u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u40 Z2455 40),Z5255,(R u40 Z2455 40),(R u40 Z2455 40)⟩,⟨Z3206,Z5844,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3433,(R (R Z6949 u18 18) u82 82),(R u65 Z62 65)⟩,⟨(R u21 Z1044 21),Z4342,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1868 u108 108),Z4949,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2689,Z5432,Z2689,Z2689⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3661,(R (R (R (R Z7089 u7 7) u18 18) u71 71) u82 82),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1246,Z4546,Z1246,Z1246⟩,⟨Z2160,Z5085,Z2160,Z2160⟩,⟨Z2854,Z5589,Z2854,Z2854⟩⟩,⟨⟨Z686,Z3881,(R (R Z7318 u18 18) u82 82),Z686⟩,⟨Z1511,(R Z4712 u56 56),Z1511,Z1511⟩,⟨Z2378,Z5171,Z2378,Z2378⟩,⟨Z3105,Z5736,Z3105,Z3105⟩⟩,⟨⟨Z807,Z4122,(R (R Z7528 u18 18) u82 82),Z807⟩,⟨Z1629,(R (R Z4845 u8 8) u56 56),Z1629,Z1629⟩,⟨(R u121 Z2525 121),(R Z5303 u56 56),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3247,(R Z5869 u56 56),Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z155,Z3470,Z6989,Z155⟩,⟨Z1115,Z4396,Z1115,Z1115⟩,⟨(R u101 Z1895 101),Z4997,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2714 37),(R Z5465 u36 36),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u74 Z511 74),Z3745,(R (R Z7122 u7 7) u71 71),(R u74 Z511 74)⟩,⟨(R u91 Z1380 91),(R Z4584 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2226 44),Z5103,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R Z2908 u104 104),Z5635,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u74 Z708 74),(R Z3994 u8 8),Z7387,(R u74 Z708 74)⟩,⟨Z1531,(R Z4754 u8 8),Z1531,Z1531⟩,⟨Z2418,(R Z5188 u56 56),Z2418,Z2418⟩,⟨Z3155,(R Z5773 u36 36),Z3155,Z3155⟩⟩,⟨⟨Z823,Z4170,(R (R Z7564 u18 18) u82 82),Z823⟩,⟨Z1652,(R Z4875 u8 8),Z1652,Z1652⟩,⟨Z2581,(R Z5336 u56 56),Z2581,Z2581⟩,⟨Z3277,(R (R Z6746 u7 7) u71 71),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z189,Z3550,Z7031,Z189⟩,⟨Z1183,Z4460,Z1183,Z1183⟩,⟨Z1958,(R Z5038 u56 56),Z1958,Z1958⟩,⟨(R (R Z2779 u38 38) u56 56),Z5494,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z582,Z3792,(R (R Z7143 u7 7) u71 71),Z582⟩,⟨(R u27 Z1404 27),Z4628,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2285 37),Z5124,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2946,(R Z5671 u36 36),Z2946,Z2946⟩⟩,⟨⟨Z737,(R Z4026 u8 8),Z7440,Z737⟩,⟨Z1549,(R (R Z4780 u8 8) u56 56),Z1549,Z1549⟩,⟨Z2438,Z5221,Z2438,Z2438⟩,⟨Z3187,Z5799,Z3187,Z3187⟩⟩,⟨⟨(R u91 Z964 91),Z4228,Z7680,(R u91 Z964 91)⟩,⟨Z1732,(R (R Z4899 u8 8) u56 56),Z1732,Z1732⟩,⟨Z2626,(R Z5374 u36 36),Z2626,Z2626⟩,⟨Z3301,(R (R Z6886 u7 7) u71 71),Z3301,Z3301⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36102 ok36102)
