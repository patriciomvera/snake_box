import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s41572 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 81369229721620) (lf 57349)) (node (lf 1368103) (lf 878307492936286266) (lf 1368103) (lf 1368103)) (node (lf 1925339) (lf 9150422822457658785832) (lf 1925339) (lf 1925339)) (node (lf 1007723) (lf 135801497583642) (lf 1007723) (lf 1007723))) (node (node (lf 1171471) (lf 3514795) (lf 140746078945306) (lf 1171471)) (node (lf 131404458745999) (lf 1035951072684589152) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510272537) (lf 1035953270164340836) (lf 6510272537) (lf 6510272537)) (node (lf 1085498367919587504) (lf 1112510066051481648) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10671546515) (lf 1144021517937393688) (lf 990882084149559332) (lf 10671546515)) (node (lf 1564839) (lf 7895918118056491204636) (lf 1564839) (lf 1564839)) (node (lf 140202833862871) (lf 1026937276695609428) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153058410315186360) (lf 5903624714399380570126) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8191210140627843072142) (lf 1026927928699289640) (lf 1062970465587003460) (lf 8191210140627843072142)) (node (lf 17114325179) (lf 7896161312436369653788) (lf 17114325179) (lf 17114325179)) (node (lf 130307766132901) (lf 135805658841139) (lf 130307766132901) (lf 130307766132901)) (node (lf 14167680482238152835136) (lf 8707754993589701623822) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 1204359) (lf 3522871) (lf 8191345242015231868948) (lf 1204359)) (node (lf 57727649128485) (lf 954870336271843392) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731087) (lf 1080981569588084776) (lf 7449731087) (lf 7449731087)) (node (lf 139104396091621) (lf 792721498770374688) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3288604687) (lf 3309933) (lf 792721499911225376) (lf 3288604687)) (node (lf 106114751783081) (lf 1135032463510175844) (lf 106114751783081) (lf 106114751783081)) (node (lf 104576584825608357357961242) (lf 9150539919346505515054) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023603) (lf 135804584968260) (lf 2023603) (lf 2023603))) (node (node (lf 828750302635278484) (lf 109964250284060) (lf 8781650068370359042084) (lf 828750302635278484)) (node (lf 12953526453) (lf 1080956280014962716) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051105) (lf 1117019164847833190) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889492573) (lf 891790796242763790) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 87046201075363972919820312) (lf 117659288035414) (lf 1153030364848586822) (lf 87046201075363972919820312)) (node (lf 141300197695649) (lf 9371954881531346681884) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608413863) (lf 1112485874513608718) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304224686273) (lf 8781650056275731136526) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 999887084514967578) (lf 4630814725)) (node (lf 128104984289445) (lf 117661167542358) (lf 128104984289445) (lf 128104984289445)) (node (lf 14430134419) (lf 109963243782196) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 1044923081459916832) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 3424633) (lf 1153009474127560736) (lf 46732801155093)) (node (lf 417827) (lf 1144050654123114616) (lf 417827) (lf 417827)) (node (lf 12839492374438441861148) (lf 1080980470881746996) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 7852564565) (lf 135804450734160) (lf 7852564565) (lf 7852564565))) (node (node (lf 270365) (lf 1135014318951071772) (lf 8781541988576371720240) (lf 270365)) (node (lf 16778748082) (lf 7822203199355556839452) (lf 16778748082) (lf 16778748082)) (node (lf 141302345490653) (lf 8486511197877514797142) (lf 141302345490653) (lf 141302345490653)) (node (lf 1153060609606910172) (lf 8781370833098833657870) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1335331) (lf 878307492130979886) (lf 1153051255569743952) (lf 1335331)) (node (lf 1459221259480481796) (lf 109962706796574) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621361843598311464) (lf 1071955127135223822) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3547567) (lf 1071938082556821524) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3211609) (lf 1062946276330831898) (lf 13355901063)) (node (lf 129754184655012) (lf 131955624009812) (lf 129754184655012) (lf 129754184655012)) (node (lf 134155184283796) (lf 125357748748388) (lf 134155184283796) (lf 134155184283796)) (node (lf 8855513644349823500462) (lf 999897534573559844) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117110136316053) (lf 711652313336627224) (lf 8707863089876363362336) (lf 117110136316053)) (node (lf 1098977826827436180) (lf 9298023787849274884120) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9298167940976811344028) (lf 1144046259230720058) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1040503) (lf 1112511168515915868) (lf 1040503) (lf 1040503))) (node (node (lf 52229017165847) (lf 1035935127282958366) (lf 8707908134668730171440) (lf 52229017165847)) (node (lf 4362592315) (lf 1080966175619760156) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 1080990369707769956) (lf 1876069) (lf 1876069)) (node (lf 9445881521099734106302) (lf 8191147080333092323342) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125906229436579) (lf 837768496066019380) (lf 125906229436579) (lf 125906229436579)) (node (lf 876623) (lf 109962706878504) (lf 876623) (lf 876623)) (node (lf 128108474212521) (lf 135799618797588) (lf 128108474212521) (lf 128108474212521)) (node (lf 3195163) (lf 8117306064141126238228) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286727) (lf 3309867) (lf 1062930883168206868) (lf 286727)) (node (lf 11342766243) (lf 1008908580441292858) (lf 11342766243) (lf 11342766243)) (node (lf 15906611405) (lf 1080969474959999016) (lf 15906611405) (lf 15906611405)) (node (lf 16040943843) (lf 12013142042) (lf 16040943843) (lf 16040943843))) (node (node (lf 5301985295) (lf 3539301) (lf 1062977062656868378) (lf 5301985295)) (node (lf 1071961176731410574) (lf 1117015865977405536) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8120868889) (lf 131956831780966) (lf 8120868889) (lf 8120868889)) (node (lf 958563) (lf 1062947930162167856) (lf 958563) (lf 958563))) (node (node (lf 14429642887) (lf 878294296783290396) (lf 891802891542118436) (lf 14429642887)) (node (lf 2023591) (lf 9150296715071022415900) (lf 2023591) (lf 2023591)) (node (lf 122610245099679) (lf 1026938376207237206) (lf 122610245099679) (lf 122610245099679)) (node (lf 8523833403) (lf 7305577264003856629774) (lf 8523833403) (lf 8523833403))) (node (node (lf 2214846489) (lf 1116999921246863400) (lf 1071978764487606340) (lf 2214846489)) (node (lf 9371810785588751483038) (lf 1080980469271134236) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1099005867797004452) (lf 666610818162524174) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 141304359002337) (lf 999877188910710798) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1335435) (lf 3309885) (lf 8707863083279293595668) (lf 1335435)) (node (lf 10920940892388331929636) (lf 1026926277485690944) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16040845519) (lf 1080990365681238056) (lf 16040845519) (lf 16040845519)) (node (lf 139104396091565) (lf 135800424005664) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 663585) (lf 3285391) (lf 8191147090228696973344) (lf 663585)) (node (lf 132503030833321) (lf 1117019164512288870) (lf 132503030833321) (lf 132503030833321)) (node (lf 14967070931) (lf 1080989266572247086) (lf 14967070931) (lf 14967070931)) (node (lf 1859795) (lf 135805524607044) (lf 1859795) (lf 1859795))) (node (node (lf 10404369013426501156891) (lf 963877533110681628) (lf 96762392510512) (lf 10404369013426501156891)) (node (lf 12953526441) (lf 783720903631814684) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329681) (lf 8265105231896812109908) (lf 70925010329681) (lf 70925010329681)) (node (lf 8389501021) (lf 1062927584632979470) (lf 8389501021) (lf 8389501021))) (node (node (lf 106113677910169) (lf 126456924831846) (lf 1044956066809086032) (lf 106113677910169)) (node (lf 1153027620231119008) (lf 9298185919634883772444) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9076870068535266394310) (lf 135799216046094) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141303956119745) (lf 9445777878926756741134) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1105927) (lf 3162443) (lf 792723697592205338) (lf 1105927)) (node (lf 12416589993) (lf 126457260564582) (lf 12416589993) (lf 12416589993)) (node (lf 5704933445) (lf 864793394579767354) (lf 5704933445) (lf 5704933445)) (node (lf 13503516619794991923246) (lf 1071944679626792992) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 83418980840616371454885892) (lf 3187075) (lf 8781541979780278698016) (lf 83418980840616371454885892)) (node (lf 1466531) (lf 7822122132363240767512) (lf 1466531) (lf 1466531)) (node (lf 139103322218715) (lf 1135039059573309492) (lf 139103322218715) (lf 139103322218715)) (node (lf 16712114405) (lf 127555362160720) (lf 16712114405) (lf 16712114405))) (node (node (lf 6241361941) (lf 94568604327966) (lf 1044931877553176624) (lf 6241361941)) (node (lf 3959857181) (lf 9150368772665060474908) (lf 3959857181) (lf 3959857181)) (node (lf 140752589668572) (lf 1080989269256601686) (lf 140752589668572) (lf 140752589668572)) (node (lf 70927023726687) (lf 7305649321597894688782) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1017911383462019235) (lf 963865987097739310) (lf 8781695135152958406748) (lf 1017911383462019235)) (node (lf 12027664488512300269574) (lf 1144008873956327454) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108608659657) (lf 81367283220500) (lf 128108608659657) (lf 128108608659657)) (node (lf 3195149) (lf 720657308803399700) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11342651525) (lf 3490139) (lf 5369266202) (lf 11342651525)) (node (lf 129754184655012) (lf 1135023667417153620) (lf 129754184655012) (lf 129754184655012)) (node (lf 122609976631495) (lf 138551888281724) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507192107241) (lf 1071946878650048548) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7822230220957885309074) (lf 837753102903230488) (lf 8781695102167609573408) (lf 7822230220957885309074)) (node (lf 417831) (lf 7896161310237346398232) (lf 417831) (lf 417831)) (node (lf 1826911) (lf 8265105220901695832128) (lf 1826911) (lf 1826911)) (node (lf 2089207) (lf 1112516666208354398) (lf 2089207) (lf 2089207))) (node (node (lf 86441664369572614550765582) (lf 107213927809064) (lf 9445804919216218685488) (lf 86441664369572614550765582)) (node (lf 4228341807) (lf 900825489059872796) (lf 4228341807) (lf 4228341807)) (node (lf 57731139018789) (lf 1117024664419237990) (lf 57731139018789) (lf 57731139018789)) (node (lf 2105473) (lf 9445525677347623534606) (lf 2105473) (lf 2105473))) (node (node (lf 125906229469349) (lf 109964250480692) (lf 125906229469349) (lf 125906229469349)) (node (lf 1486246157188972610) (lf 7084333443002902364200) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 136904835670185) (lf 1112516661242298388) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326235) (lf 8781388850795878055956) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 548899) (lf 3178801) (lf 8707754996888236507156) (lf 548899)) (node (lf 11745419427) (lf 131953878720570) (lf 11745419427) (lf 11745419427)) (node (lf 6376005711) (lf 1008916278968844328) (lf 6376005711) (lf 6376005711)) (node (lf 200119438647402) (lf 135804584968218) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 783713206178758790) (lf 3457383) (lf 738678304382681120) (lf 783713206178758790)) (node (lf 35737416622121) (lf 1144037463741677664) (lf 35737416622121) (lf 35737416622121)) (node (lf 1549304248956272664) (lf 1135043457082949752) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2023669) (lf 1153019922709741616) (lf 2023669) (lf 2023669))) (node (node (lf 2214797333) (lf 878297595318222876) (lf 1044925280483409956) (lf 2214797333)) (node (lf 3825639465) (lf 6641584557038233780252) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918371161194654) (lf 1144031966519083094) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16980598971) (lf 8559955861018387841038) (lf 16980598971) (lf 16980598971))) (node (node (lf 6509830175) (lf 107214464712756) (lf 1153049056546455620) (lf 6509830175)) (node (lf 8657575969) (lf 8265105201110486532124) (lf 8657575969) (lf 8657575969)) (node (lf 61029942616135) (lf 720654009127665678) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304358969537) (lf 1152999578523009038) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1597603) (lf 3547567) (lf 8781713109969049321492) (lf 1597603)) (node (lf 97318121824421) (lf 131954483134528) (lf 97318121824421) (lf 97318121824421)) (node (lf 184724396580942) (lf 9372062974519473537064) (lf 184724396580942) (lf 184724396580942)) (node (lf 130307497500845) (lf 98417028759584) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1204243) (lf 3359091) (lf 9445525687243228184608) (lf 1204243)) (node (lf 8855301943827497320616) (lf 136355549569144) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 53332555817045) (lf 1080966177230372916) (lf 53332555817045) (lf 53332555817045)) (node (lf 2007157) (lf 108857020432435) (lf 2007157) (lf 2007157))) (node (node (lf 2214830107) (lf 1026927927893983260) (lf 1062946276330995760) (lf 2214830107)) (node (lf 16711622825) (lf 109962706780188) (lf 16711622825) (lf 16711622825)) (node (lf 8657838173) (lf 9150593983432754987092) (lf 8657838173) (lf 8657838173)) (node (lf 139105067180253) (lf 6493974567954688507918) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 123705863938201) (lf 136352529481848) (lf 1044957166320730192) (lf 123705863938201)) (node (lf 1597507) (lf 1117024659453181980) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 135799216144398) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9482770506747171569856) (lf 738671705165348884) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 9666409167489918418951) (lf 3293515) (lf 999889283538255898) (lf 9666409167489918418951)) (node (lf 8560118009301034123428) (lf 136352865214584) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7852433429) (lf 1116994973712973882) (lf 7852433429) (lf 7852433429)) (node (lf 140203907735787) (lf 806241101328810020) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 99516339626131) (lf 3359103) (lf 1062937480238071840) (lf 99516339626131)) (node (lf 7852171301) (lf 6862945483724127797272) (lf 7852171301) (lf 7852171301)) (node (lf 123709890928845) (lf 1080969476167958586) (lf 123709890928845) (lf 123709890928845)) (node (lf 16980549845) (lf 130849266335795) (lf 16980549845) (lf 16980549845))) (node (node (lf 10738704532) (lf 837756401438113822) (lf 8191345257408394657840) (lf 10738704532)) (node (lf 8389140533) (lf 8264952078723155656732) (lf 8389140533) (lf 8389140533)) (node (lf 140752589668512) (lf 1080989269927690336) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358887647) (lf 8560027918612425900046) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10773348921001831055364) (lf 1035935128356700206) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127007083520135) (lf 9150593953745941037086) (lf 127007083520135) (lf 127007083520135)) (node (lf 132506789404841) (lf 806234503185203220) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326221) (lf 8191075026037589147668) (lf 3326221) (lf 3326221)))) (node (node (node (lf 92369178378372) (lf 3162463) (lf 129749620391962) (lf 92369178378372)) (node (lf 7449468943) (lf 1035945575126450262) (lf 7449468943) (lf 7449468943)) (node (lf 1108007568553951382) (lf 1026938374328189014) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 132507192074417) (lf 96761587064880) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1237015) (lf 954870333587488792) (lf 792723699739787300) (lf 1237015)) (node (lf 1515699) (lf 1080981568514342936) (lf 1515699) (lf 1515699)) (node (lf 53332690001951) (lf 9298167925027583557696) (lf 53332690001951) (lf 53332690001951)) (node (lf 8658034793) (lf 1153057309192093790) (lf 8658034793) (lf 8658034793))) (node (node (lf 122606352326799) (lf 878307491728326696) (lf 1062958370958917700) (lf 122606352326799)) (node (lf 8523341871) (lf 954873082634993692) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280612) (lf 1144052859924365436) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023808609) (lf 999877188910612494) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 125905692565637) (lf 1026919680415924276) (lf 125905692565637) (lf 125905692565637)) (node (lf 1925325) (lf 9150368779262130241576) (lf 1925325) (lf 1925325)) (node (lf 9150666052579047833768) (lf 1153057304226037780) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3227941) (lf 792714903646765076) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1044916484390387732) (lf 1204357)) (node (lf 15503515783) (lf 1135009370007896122) (lf 15503515783) (lf 15503515783)) (node (lf 7449731143) (lf 1117002670025932840) (lf 7449731143) (lf 7449731143)) (node (lf 139104396091627) (lf 140749501890586) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7600842271574514024582) (lf 3178861) (lf 8191093047033168429088) (lf 7600842271574514024582)) (node (lf 1369129474381430824) (lf 131956697751652) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 6241869851) (lf 8264952088618760306734) (lf 6241869851) (lf 6241869851)) (node (lf 2007219) (lf 5369266227) (lf 2007219) (lf 2007219))) (node (node (lf 10805780629) (lf 878304192388087836) (lf 8191345250811324891172) (lf 10805780629)) (node (lf 8120705081) (lf 7822176177757792567324) (lf 8120705081) (lf 8120705081)) (node (lf 1843297) (lf 1035953272043389028) (lf 1843297) (lf 1843297)) (node (lf 16846119099) (lf 720654007852548110) (lf 16846119099) (lf 16846119099))) (node (node (lf 4362346521) (lf 107215270019136) (lf 999907975236288582) (lf 4362346521)) (node (lf 141300197744817) (lf 8486511165991677591580) (lf 141300197744817) (lf 141300197744817)) (node (lf 108203214755541699262988326) (lf 738668407637180430) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304224751857) (lf 8781641049076476379150) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 303109) (lf 3260741) (lf 87965493887002) (lf 303109)) (node (lf 128104984289447) (lf 1135014321366990912) (lf 128104984289447) (lf 128104984289447)) (node (lf 14430150867) (lf 1116988376643207214) (lf 14430150867) (lf 14430150867)) (node (lf 8855504637150434525356) (lf 990890335050367008) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 945853788350218387) (lf 3506547) (lf 999887084515262496) (lf 945853788350218387)) (node (lf 1080969475564863656) (lf 139654083887171) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 53332555767837) (lf 1080969475765305396) (lf 53332555767837) (lf 53332555767837)) (node (lf 8121131061) (lf 1112519963132674118) (lf 8121131061) (lf 8121131061))) (node (node (lf 237595) (lf 131954482839580) (lf 8117459201921619902512) (lf 237595)) (node (lf 483355) (lf 131952939335708) (lf 483355) (lf 483355)) (node (lf 8657838161) (lf 1117024663211278420) (lf 8657838161) (lf 8657838161)) (node (lf 139104664527069) (lf 8117288046444081840142) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1008894837821505688) (lf 878300895061114926) (lf 1062977062656868432) (lf 1008894837821505688)) (node (lf 1728707) (lf 9372062967922403770396) (lf 1728707) (lf 1728707)) (node (lf 66527500754985) (lf 1112516660839645198) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162371) (lf 81369229377556) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1630343) (lf 3244369) (lf 96762392346650) (lf 1630343)) (node (lf 163834346553378) (lf 1008922874092453972) (lf 163834346553378) (lf 163834346553378)) (node (lf 134155184283858) (lf 131954281644096) (lf 134155184283858) (lf 134155184283858)) (node (lf 140203907735727) (lf 90165322604580) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516339658901) (lf 3506559) (lf 8560280130087163756576) (lf 99516339658901)) (node (lf 828761849185206420) (lf 1144008873553674264) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 139103322218653) (lf 9298167921729048674362) (lf 139103322218653) (lf 139103322218653)) (node (lf 16443416757) (lf 140749501890640) (lf 16443416757) (lf 16443416757))) (node (node (lf 1302559) (lf 954870333990141982) (lf 8560289146082511536176) (lf 1302559)) (node (lf 1423205656265441332) (lf 7822257242551085383708) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 15772459235) (lf 1144046261780856928) (lf 15772459235) (lf 15772459235)) (node (lf 140204578824383) (lf 792711604306575374) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 99517145063587) (lf 1116999921649516590) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486466157489704943750) (lf 783720904437121064) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388489) (lf 98416223354900) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457297) (lf 6493992585651732906004) (lf 3457297) (lf 3457297)))) (node (node (node (lf 109962438312070) (lf 3318163) (lf 122052099571738) (lf 109962438312070)) (node (lf 105015240155279) (lf 1135024766928781398) (lf 105015240155279) (lf 105015240155279)) (node (lf 6510272597) (lf 131956429127776) (lf 6510272597) (lf 6510272597)) (node (lf 141303419347121) (lf 1112497971423395888) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10268893331) (lf 1026904287253135384) (lf 8707655926492527198244) (lf 10268893331)) (node (lf 2023609) (lf 6198817663272125448220) (lf 2023609) (lf 2023609)) (node (lf 105785658228184424664186958) (lf 1117024661869101120) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1153058410315284712) (lf 1153049056546455603) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 855771900802154638) (lf 963877533915988008) (lf 129749620490308) (lf 855771900802154638)) (node (lf 12953575583) (lf 1035937875927810076) (lf 12953575583) (lf 12953575583)) (node (lf 130307766132963) (lf 16576446515) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926889590849) (lf 1152999578522910734) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8412490009117514285188) (lf 1116999922052169780) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925327) (lf 9150395800859894513704) (lf 1925327) (lf 1925327)) (node (lf 893035) (lf 98417296834586) (lf 893035) (lf 893035)) (node (lf 3408169) (lf 8707655917696434176020) (lf 3408169) (lf 3408169)))))) (node (node (node (node (node (lf 155653) (lf 3195179) (lf 990873288056537108) (lf 155653)) (node (lf 3154452519) (lf 109964250529850) (lf 3154452519) (lf 3154452519)) (node (lf 1794187) (lf 9297996775047603634216) (lf 1794187) (lf 1794187)) (node (lf 16040960235) (lf 12013043738) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080497671) (lf 3375461) (lf 999920069864292378) (lf 2080497671)) (node (lf 855780697969049742) (lf 131956428857440) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8120885273) (lf 131956697563236) (lf 8120885273) (lf 8120885273)) (node (lf 1153054011731837104) (lf 999895880608145456) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14429642899) (lf 711654512359882780) (lf 999889283538518052) (lf 14429642899)) (node (lf 1564823) (lf 8264852999531353325596) (lf 1564823) (lf 1564823)) (node (lf 123710025162911) (lf 1035944475950366804) (lf 123710025162911) (lf 123710025162911)) (node (lf 2056315) (lf 6051198666989325418510) (lf 2056315) (lf 2056315))) (node (node (lf 999903581552427150) (lf 1035935127954047016) (lf 1153042459476590660) (lf 999903581552427150)) (node (lf 12819226783) (lf 8265096193911231774748) (lf 12819226783) (lf 12819226783)) (node (lf 134706081079461) (lf 140754065293363) (lf 134706081079461) (lf 134706081079461)) (node (lf 14167680481138641207360) (lf 8781541969884674048014) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 1335431) (lf 3178813) (lf 8560280123490093989908) (lf 1335431)) (node (lf 57728185999397) (lf 963877535526600768) (lf 57728185999397) (lf 57728185999397)) (node (lf 14966972615) (lf 1080987067146305576) (lf 14966972615) (lf 14966972615)) (node (lf 132507057823949) (lf 806241101060374560) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5436088335) (lf 3342701) (lf 7305703374689027883040) (lf 5436088335)) (node (lf 132503030849705) (lf 1144039659006836836) (lf 132503030849705) (lf 132503030849705)) (node (lf 14967087323) (lf 1080987067548958766) (lf 14967087323) (lf 14967087323)) (node (lf 2056419) (lf 127555362160708) (lf 2056419) (lf 2056419))) (node (node (lf 32437673631771) (lf 954848892238331932) (lf 9445732855025110859812) (lf 32437673631771)) (node (lf 12416622761) (lf 9150341751067296202780) (lf 12416622761) (lf 12416622761)) (node (lf 6510338129) (lf 136355549610104) (lf 6510338129) (lf 6510338129)) (node (lf 8658067565) (lf 78070694494222) (lf 8658067565) (lf 8658067565))) (node (node (lf 88521357631641) (lf 123158389948512) (lf 8781650087062056714310) (lf 88521357631641)) (node (lf 141300197630113) (lf 8486529180390187106332) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143526599) (lf 78069889392654) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224555201) (lf 9445732842930482954254) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1220741) (lf 3227975) (lf 1044923081459761178) (lf 1220741)) (node (lf 12416524453) (lf 123158725681248) (lf 12416524453) (lf 12416524453)) (node (lf 14698569875) (lf 1008905284121002036) (lf 14698569875) (lf 14698569875)) (node (lf 69826438324327) (lf 1112516662047604768) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 46732801187861) (lf 3449251) (lf 891800692518862880) (lf 46732801187861)) (node (lf 417811) (lf 1144050657881211000) (lf 417811) (lf 417811)) (node (lf 12839492372788973043740) (lf 1080987067951611956) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 7852564533) (lf 122052099571763) (lf 7852564533) (lf 7852564533))) (node (node (lf 6241394717) (lf 1144000076588236828) (lf 9445624775231123537968) (lf 6241394717)) (node (lf 4362559541) (lf 8264925057125391384604) (lf 4362559541) (lf 4362559541)) (node (lf 123710025212065) (lf 1080987070233313366) (lf 123710025212065) (lf 123710025212065)) (node (lf 1139548161054703836) (lf 9445453619753585475598) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 303139) (lf 109964250431534) (lf 1153052355081388112) (lf 303139)) (node (lf 11953940565910645915652) (lf 963864888861179934) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361843598295080) (lf 1112519959374577678) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3383707) (lf 1153002877057450004) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13356032135) (lf 3227993) (lf 1071953475719790618) (lf 13356032135)) (node (lf 129754184655012) (lf 1117009265149542484) (lf 129754184655012) (lf 129754184655012)) (node (lf 1761367) (lf 126457260376166) (lf 1761367) (lf 1761367)) (node (lf 9372026984762365821102) (lf 1112511164757819428) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 117110136348821) (lf 878294296514854936) (lf 8781650066171335786528) (lf 117110136348821)) (node (lf 466995) (lf 963880281621315608) (lf 466995) (lf 466995)) (node (lf 9298167940976811278492) (lf 1080980471687053376) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 974951) (lf 1071977664975962163) (lf 974951) (lf 974951))) (node (node (lf 52229017165839) (lf 131954482855966) (lf 8781695110963702595632) (lf 52229017165839)) (node (lf 4362592303) (lf 9150422815860589019164) (lf 4362592303) (lf 4362592303)) (node (lf 59930162520133) (lf 1117024664285020260) (lf 59930162520133) (lf 59930162520133)) (node (lf 9445881521099733975230) (lf 8560081961807954444302) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 99517413531813) (lf 878304193998700596) (lf 99517413531813) (lf 99517413531813)) (node (lf 745539) (lf 1026915284315570216) (lf 745539) (lf 745539)) (node (lf 136905372803273) (lf 990890334245060628) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244315) (lf 8191093040436098662420) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548871) (lf 3326251) (lf 1071938082557165588) (lf 548871)) (node (lf 11745435815) (lf 1008913531397734458) (lf 11745435815) (lf 11745435815)) (node (lf 15839494349) (lf 9150449844055423057960) (lf 15839494349) (lf 15839494349)) (node (lf 16846282987) (lf 7986610202) (lf 16846282987) (lf 16846282987))) (node (node (lf 9961593105864873598982) (lf 3359079) (lf 1071986461069115418) (lf 9961593105864873598982)) (node (lf 8781505959783715618958) (lf 1135030260728823904) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8120967193) (lf 136355549380728) (lf 8120967193) (lf 8120967193)) (node (lf 1007667) (lf 1112518862144634928) (lf 1007667) (lf 1007667))) (node (node (lf 7895918115861830975622) (lf 94568470110236) (lf 8560181053094384680996) (lf 7895918115861830975622)) (node (lf 2023575) (lf 9371657643955939688476) (lf 2023575) (lf 2023575)) (node (lf 140202699579551) (lf 1035945575461994582) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114833147) (lf 666610815545278478) (lf 17114833147) (lf 17114833147))) (node (node (lf 35736342749209) (lf 1135014319756378152) (lf 1153043558988234820) (lf 35736342749209)) (node (lf 1581121) (lf 9150539909450900865052) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260004) (lf 1112470481350590478) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304359002305) (lf 1044913185855504398) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1597579) (lf 3350935) (lf 8707908119275567382548) (lf 1597579)) (node (lf 10920940896786378440740) (lf 1026927930309902400) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14966972559) (lf 1117024660258488360) (lf 14966972559) (lf 14966972559)) (node (lf 132507057627309) (lf 891811143248035872) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 663601) (lf 3309935) (lf 8560081971703559094304) (lf 663601)) (node (lf 132504104607917) (lf 1135033563021803622) (lf 132504104607917) (lf 132504104607917)) (node (lf 16846151899) (lf 1080990366083891246) (lf 16846151899) (lf 16846151899)) (node (lf 1859763) (lf 130849266237491) (lf 1859763) (lf 1859763))) (node (node (lf 10404369013426366930962) (lf 1008892087766876188) (lf 990888681219326000) (lf 10404369013426366930962)) (node (lf 12953526425) (lf 810742501396086812) (lf 12953526425) (lf 12953526425)) (node (lf 53332689952801) (lf 1080981572540874836) (lf 53332689952801) (lf 53332689952801)) (node (lf 114852675792889672658419804) (lf 1071934784021938190) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 123705863954585) (lf 16107536523) (lf 1062970465587003472) (lf 123705863954585)) (node (lf 1153027620231053472) (lf 9371972895929856196636) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 9076870068535266394278) (lf 1112497969141694478) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141303419248833) (lf 8781713106670514438158) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4764852231) (lf 3195211) (lf 90164517175322) (lf 4764852231)) (node (lf 128105521225897) (lf 16107765899) (lf 128105521225897) (lf 128105521225897)) (node (lf 6241820741) (lf 109963646435386) (lf 6241820741) (lf 6241820741)) (node (lf 13503584176538449985582) (lf 1071955128343183392) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 86321931657363) (lf 3219847) (lf 990879885126402080) (lf 86321931657363)) (node (lf 1466515) (lf 8264843990133075312664) (lf 1466515) (lf 1466515)) (node (lf 139103053766869) (lf 7822284280641524072506) (lf 139103053766869) (lf 139103053766869)) (node (lf 16712114389) (lf 135805256138832) (lf 16712114389) (lf 16712114389))) (node (node (lf 6241361941) (lf 107213927727134) (lf 1062946276331094064) (lf 6241361941)) (node (lf 8389091381) (lf 6862999529118679597084) (lf 8389091381) (lf 8389091381)) (node (lf 123709958095008) (lf 1080990368768245846) (lf 123709958095008) (lf 123709958095008)) (node (lf 115457138711704186634747966) (lf 738668409583337486) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1351717) (lf 1008913530592428078) (lf 9445777921807710224476) (lf 1351717)) (node (lf 12027736546106338197510) (lf 1080962877219045406) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108608659625) (lf 98416223010836) (lf 128108608659625) (lf 128108608659625)) (node (lf 3244301) (lf 7305631310497920057364) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13490135173) (lf 3178845) (lf 120952453627930) (lf 13490135173)) (node (lf 1433647) (lf 1144030866671910996) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 1008922876307046484) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419363565) (lf 1071955128611618852) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7822230218758660702340) (lf 864774700667502616) (lf 8781713116566119088160) (lf 7822230218758660702340)) (node (lf 417815) (lf 8265096191712208519192) (lf 417815) (lf 417815)) (node (lf 69825498701915) (lf 9298122889031309770816) (lf 69825498701915) (lf 69825498701915)) (node (lf 2023655) (lf 1062971569863491678) (lf 2023655) (lf 2023655))) (node (node (lf 88521357582479) (lf 878297596123529256) (lf 108857020432452) (lf 88521357582479)) (node (lf 4228341791) (lf 8265006121918684200988) (lf 4228341791) (lf 4228341791)) (node (lf 64328745918533) (lf 1144046262183510118) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023841401) (lf 891790796243107854) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 125905424130181) (lf 954870335466537012) (lf 125905424130181) (lf 125905424130181)) (node (lf 1695949) (lf 8412499016312405999656) (lf 1695949) (lf 1695949)) (node (lf 9150666052579048063144) (lf 1062947928283119636) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440927) (lf 9445471637450629873684) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 9518817198302440767492) (lf 3375413) (lf 8781541973183208931348) (lf 9518817198302440767492)) (node (lf 15503515811) (lf 131954483085370) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 1026930677478359080) (lf 7449747535) (lf 7449747535)) (node (lf 1639378441399517284) (lf 127555362160666) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 927828394254614662) (lf 3539303) (lf 7305649331493499338784) (lf 927828394254614662)) (node (lf 3288719401) (lf 1035953267949748324) (lf 3288719401) (lf 3288719401)) (node (lf 1549304248956256280) (lf 1144050656337707128) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2056437) (lf 1153057306105086000) (lf 2056437) (lf 2056437))) (node (node (lf 88520954929301) (lf 810733704162213916) (lf 1062939679261327396) (lf 88520954929301)) (node (lf 3825639449) (lf 6862945485923151052828) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918371161129118) (lf 1026943873765376096) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17114816747) (lf 8707529813608332689422) (lf 17114816747) (lf 17114816747))) (node (node (lf 53330676293663) (lf 102266125246522) (lf 1071986461069115460) (lf 53330676293663)) (node (lf 70922862469153) (lf 9150548916650155622428) (lf 70922862469153) (lf 70922862469153)) (node (lf 61029808365639) (lf 806232303759261710) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304358904033) (lf 8191345238716696985614) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 9445795896623801139220) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 1116998270033264704) (lf 11342766245) (lf 11342766245)) (node (lf 1728595) (lf 9372080988917983051816) (lf 1728595) (lf 1728595)) (node (lf 139104127393965) (lf 87968916832288) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1812111379) (lf 3391859) (lf 891800691847757856) (lf 1812111379)) (node (lf 1080961229026328744) (lf 138554572365948) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 51133398294557) (lf 7822284277342989189172) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389599349) (lf 108863664291910) (lf 8389599349) (lf 8389599349))) (node (node (lf 1946378261) (lf 1035913685531148316) (lf 1071953475719954480) (lf 1946378261)) (node (lf 16711622809) (lf 954857689472204828) (lf 16711622809) (lf 16711622809)) (node (lf 70925010313297) (lf 9298167936022699835476) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224719085) (lf 720654010268516366) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 123708011454621) (lf 138551552737404) (lf 1062971565098647632) (lf 123708011454621)) (node (lf 565315) (lf 1135039057962696732) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 1112511163281424398) (lf 1908841) (lf 1908841)) (node (lf 9482770506746634698944) (lf 792714901499101204) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1171591) (lf 3342667) (lf 1044925280483049498) (lf 1171591)) (node (lf 163831125229602) (lf 138551888470140) (lf 163831125229602) (lf 163831125229602)) (node (lf 51132995510293) (lf 1135009372222488634) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203907735783) (lf 1112485875990003748) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108525670547) (lf 3383707) (lf 1071944679627030560) (lf 117108525670547)) (node (lf 93091568007182266614972436) (lf 109962706747416) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 139103322218709) (lf 8412670162993851039802) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980549813) (lf 130853897093200) (lf 16980549813) (lf 16980549813))) (node (node (lf 14765260957) (lf 864777999202385950) (lf 8560280138883256778800) (lf 14765260957)) (node (lf 8389140509) (lf 1080962877084827676) (lf 8389140509) (lf 8389140509)) (node (lf 140752589652128) (lf 1080990369439334496) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304358887615) (lf 8707601871202370748430) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10773348927598900822020) (lf 131953073414190) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7896134315035445444742) (lf 9298167906335885885470) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915977) (lf 1112479277846396948) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162383) (lf 8560009907512451268628) (lf 3162383) (lf 3162383)))) (node (node (node (lf 109961364422788) (lf 3211615) (lf 130849266237466) (lf 109961364422788)) (node (lf 91277957943850287122137102) (lf 131955758227542) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1108003719927611542) (lf 131955758039126) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303419363505) (lf 98418102403120) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2080579607) (lf 963877532842246168) (lf 8117360116132747804708) (lf 2080579607)) (node (lf 1564857) (lf 9150548914451132366872) (lf 1564857) (lf 1564857)) (node (lf 69825498701855) (lf 9371954901322555981888) (lf 69825498701855) (lf 69825498701855)) (node (lf 113643749955258445950943288) (lf 1071984262045827123) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 122608365609119) (lf 109964250382376) (lf 120952453726276) (lf 122608365609119)) (node (lf 8523341855) (lf 963880281889751068) (lf 8523341855) (lf 8523341855)) (node (lf 107598382910851810972958756) (lf 135799215906830) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 70927023808577) (lf 1044913185855406094) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 125906229436549) (lf 1035935128759353396) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679499) (lf 6862999535715749363752) (lf 1679499) (lf 1679499)) (node (lf 9150666052578913616040) (lf 87964353036314) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3309861) (lf 8117360107336654782484) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 1062930883168305172) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1135014320964337722) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302181903) (lf 9150539916047970631720) (lf 5302181903) (lf 5302181903)) (node (lf 139104127639781) (lf 738678303241830432) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 270351) (lf 3195245) (lf 8560027928508030550048) (lf 270351)) (node (lf 97318524526761) (lf 1117018061242564708) (lf 97318524526761) (lf 97318524526761)) (node (lf 6376087635) (lf 1080962878292787246) (lf 6376087635) (lf 6376087635)) (node (lf 2056439) (lf 12013142084) (lf 2056439) (lf 2056439))) (node (node (lf 101715631349909) (lf 864776899690758172) (lf 8560280132286187012132) (lf 101715631349909)) (node (lf 3825541145) (lf 8264898035527627112476) (lf 3825541145) (lf 3825541145)) (node (lf 6510338141) (lf 131956697792612) (lf 6510338141) (lf 6510338141)) (node (lf 9372081034554964132026) (lf 738668406630465550) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6509830169) (lf 13423181963) (lf 1044943972181082182) (lf 6509830169)) (node (lf 141300197744801) (lf 1080987066340999196) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407277777123) (lf 806234502782550030) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304224751841) (lf 9445723835731228196878) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 565253) (lf 3293509) (lf 891800691847462938) (lf 565253)) (node (lf 15637749927) (lf 1144019867797536832) (lf 15637749927) (lf 15637749927)) (node (lf 14698586323) (lf 1144009974407479342) (lf 14698586323) (lf 14698586323)) (node (lf 9298240007368015970476) (lf 1112510064977739808) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1220629) (lf 3252619) (lf 1044923081460056096) (lf 1220629)) (node (lf 1466419) (lf 139654084452478) (lf 1466419) (lf 1466419)) (node (lf 68725987057693) (lf 1008916279774150708) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389566565) (lf 1153057307581481030) (lf 8389566565) (lf 8389566565))) (node (node (lf 6241361947) (lf 1116978478823964700) (lf 8191246178216592326704) (lf 6241361947)) (node (lf 12752216242) (lf 1116987276057837596) (lf 12752216242) (lf 12752216242)) (node (lf 6510223393) (lf 1135039061720793172) (lf 6510223393) (lf 6510223393)) (node (lf 9445872513900345131228) (lf 8191075022739054264334) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1008911880453079196) (lf 837765197531136046) (lf 1071984262045827152) (lf 1008911880453079196)) (node (lf 1859779) (lf 9372080982320913285148) (lf 1859779) (lf 1859779)) (node (lf 66527500738601) (lf 1062947927880466446) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227907) (lf 990873288056193044) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134610055) (lf 3260753) (lf 990888681219162138) (lf 10134610055)) (node (lf 1342130966965370914) (lf 1008922871206674499) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 120960574963860) (lf 1116998272247857216) (lf 120960574963860) (lf 120960574963860)) (node (lf 140203773452463) (lf 98417297195044) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525703317) (lf 3309953) (lf 8781641058972081029152) (lf 117108525703317)) (node (lf 1098979476296319140) (lf 7084360455804573614104) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103053717661) (lf 9150611983537613340730) (lf 139103053717661) (lf 139103053717661)) (node (lf 9298276040562678857908) (lf 140754065293392) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 18144022454295) (lf 1008893187278503966) (lf 8707863098672456384560) (lf 18144022454295)) (node (lf 1423205656265441308) (lf 7896044218846057807900) (lf 1423205656265441308) (lf 1423205656265441308)) (node (lf 15772475619) (lf 9298276029010826690656) (lf 15772475619) (lf 15772475619)) (node (lf 140204578693311) (lf 7305703364793423233038) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 125905424130211) (lf 1135002772938129454) (lf 125905424130211) (lf 125905424130211)) (node (lf 15638012103) (lf 810742502201393192) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388457) (lf 135799618699284) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227925) (lf 738671707312914452) (lf 3227925) (lf 3227925)))) (node (node (node (lf 109962438312068) (lf 3342687) (lf 127550328799258) (lf 109962438312068)) (node (lf 131404458762415) (lf 1144031966183538774) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120885333) (lf 1117015864433901664) (lf 8120885333) (lf 8120885333)) (node (lf 141303419314353) (lf 96762392371248) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10671562903) (lf 131954482806808) (lf 8781442902787499622436) (lf 10671562903)) (node (lf 1564851) (lf 774706007795548188) (lf 1564851) (lf 1564851)) (node (lf 105784551419033653416149022) (lf 1135039060378615872) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445854497302812360888) (lf 1153052355081388083) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 999887088878010510) (lf 1008898684836642856) (lf 130849266335812) (lf 999887088878010510)) (node (lf 17114341567) (lf 131954818383900) (lf 17114341567) (lf 17114341567)) (node (lf 128108474425509) (lf 16576544819) (lf 128108474425509) (lf 128108474425509)) (node (lf 70926889394241) (lf 891790796914212878) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8412526037914533249156) (lf 1135014320561684532) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1695883) (lf 9297969753449839362088) (lf 1695883) (lf 1695883)) (node (lf 8255299691) (lf 135800692178970) (lf 8255299691) (lf 8255299691)) (node (lf 3424553) (lf 8781442893991406600212) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 286725) (lf 3244331) (lf 999880487445495828) (lf 286725)) (node (lf 6912548903) (lf 954870335869190202) (lf 6912548903) (lf 6912548903)) (node (lf 1925259) (lf 7822284270745919422504) (lf 1925259) (lf 1925259)) (node (lf 15906726115) (lf 16576446490) (lf 15906726115) (lf 15906726115))) (node (node (lf 3154239495) (lf 3391845) (lf 1153042459476590618) (lf 3154239495)) (node (lf 1071961176731410598) (lf 131956429316192) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8120967253) (lf 1117018063457157220) (lf 8120967253) (lf 8120967253)) (node (lf 1153054011731804336) (lf 999897535378866224) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10671546503) (lf 878288799225069596) (lf 1071946878650187812) (lf 10671546503)) (node (lf 2023615) (lf 8412426952121298173980) (lf 2023615) (lf 2023615)) (node (lf 140202833862815) (lf 1117009269243183188) (lf 140202833862815) (lf 140202833862815)) (node (lf 8523849851) (lf 6493920524759159963662) (lf 8523849851) (lf 8523849851))) (node (node (lf 1318945) (lf 131954482937896) (lf 1044957166320730180) (lf 1318945)) (node (lf 17114325167) (lf 8412670146501176623132) (lf 17114325167) (lf 17114325167)) (node (lf 1099008067021611234) (lf 666610813599121422) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304359002361) (lf 9445624756539425865742) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1597575) (lf 3244349) (lf 8707854076080038838292) (lf 1597575)) (node (lf 10920724719606218145828) (lf 1008911878976176192) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 16040714439) (lf 9298167911833444024360) (lf 16040714439) (lf 16040714439)) (node (lf 132507057823917) (lf 1112485875721568288) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5436219407) (lf 3211631) (lf 792721500716531744) (lf 5436219407)) (node (lf 132504104607919) (lf 1144039662764933220) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832853203) (lf 9150593962542034059310) (lf 14832853203) (lf 14832853203)) (node (lf 2056403) (lf 135805256138820) (lf 2056403) (lf 2056403))) (node (node (lf 10404224882845128286226) (lf 954870333855924252) (lf 8781695104366632828964) (lf 10404224882845128286226)) (node (lf 12416622745) (lf 9297915703657241051164) (lf 12416622745) (lf 12416622745)) (node (lf 8657838175) (lf 138554572865660) (lf 8657838175) (lf 8657838175)) (node (lf 8658067549) (lf 990869989521309710) (lf 8658067549) (lf 8658067549))) (node (node (lf 106113677910173) (lf 125355869429860) (lf 9445732873716808532038) (lf 106113677910173)) (node (lf 869299194036617376) (lf 1080989265364287516) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 131407143526567) (lf 98415820701710) (lf 131407143526567) (lf 131407143526567)) (node (lf 141303956250849) (lf 8707908115977032499214) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1351813) (lf 3260743) (lf 1062937480237678618) (lf 1351813)) (node (lf 128105521160357) (lf 125357748478052) (lf 128105521160357) (lf 128105521160357)) (node (lf 8043744303020015894674) (lf 131953476337716) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69826438291503) (lf 1062947929088426016) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83417800140907063963435012) (lf 3473785) (lf 8191246169420499304480) (lf 83417800140907063963435012)) (node (lf 1482931) (lf 1144052853146370172) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441811996) (lf 9298167918430513791028) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 7852433461) (lf 122057803939920) (lf 7852433461) (lf 7852433461))) (node (node (lf 6241394717) (lf 1144021518205829148) (lf 990888681219424304) (lf 6241394717)) (node (lf 4362559517) (lf 8412499009715336232988) (lf 4362559517) (lf 4362559517)) (node (lf 141302345490593) (lf 9150593984532266614870) (lf 141302345490593) (lf 141302345490593)) (node (lf 1153060609204256988) (lf 6493992582353198022670) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 11208532131) (lf 954858787842981934) (lf 8560289170271767347292) (lf 11208532131)) (node (lf 1630279) (lf 1008900885134966814) (lf 1630279) (lf 1630279)) (node (lf 132506789404901) (lf 1152999578522771470) (lf 132506789404901) (lf 132506789404901)) (node (lf 3424519) (lf 6051252713483388846100) (lf 3424519) (lf 3424519)))) (node (node (node (lf 11342651527) (lf 3277145) (lf 1153018270220419098) (lf 11342651527)) (node (lf 15839133869) (lf 1117009268907638868) (lf 15839133869) (lf 15839133869)) (node (lf 6376054855) (lf 16107765932) (lf 6376054855) (lf 6376054855)) (node (lf 9372026984762097385646) (lf 1044933530847346724) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 6641530511650192507012) (lf 107213927677976) (lf 9445732852826087604256) (lf 6641530511650192507012)) (node (lf 466983) (lf 1008916277895102488) (lf 466983) (lf 466983)) (node (lf 9298154428528259072156) (lf 9150539929242110165056) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 974935) (lf 1044957166320730163) (lf 974935) (lf 974935))) (node (node (lf 52228882915351) (lf 1135014319085289502) (lf 9445777897618454413360) (lf 52228882915351)) (node (lf 4362592287) (lf 9297996768450533867548) (lf 4362592287) (lf 4362592287)) (node (lf 59930430971973) (lf 1135039062794535012) (lf 59930430971973) (lf 59930430971973)) (node (lf 9445881518900173848766) (lf 8707655914397899292686) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 95119098552453) (lf 864790093830291508) (lf 95119098552453) (lf 95119098552453)) (node (lf 876611) (lf 1035922483570327592) (lf 876611) (lf 876611)) (node (lf 136905372803241) (lf 1112510064172433428) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277083) (lf 8560027921910960783380) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286739) (lf 3359023) (lf 1153002877057794068) (lf 286739)) (node (lf 11342766215) (lf 1026922978950807610) (lf 11342766215) (lf 11342766215)) (node (lf 1695823) (lf 9298023796645367906344) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 16576544794) (lf 1941613) (lf 1941613))) (node (node (lf 113811198697607) (lf 3408231) (lf 1153051255569743898) (lf 113811198697607)) (node (lf 1071961176664227982) (lf 1135030264486920288) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1549304248956272724) (lf 138554572636284) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 679987) (lf 1071955129416925232) (lf 679987) (lf 679987))) (node (node (lf 1253401) (lf 107213927710748) (lf 990882084149657636) (lf 1253401)) (node (lf 9076653869361316282518) (lf 774711505353768988) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918371161194702) (lf 131955758268502) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16980599019) (lf 8117234003248553295886) (lf 16980599019) (lf 16980599019))) (node (node (lf 53328528793625) (lf 1144021519011135528) (lf 1062977062656868420) (lf 53328528793625)) (node (lf 4362477601) (lf 9298113862040845713436) (lf 4362477601) (lf 4362477601)) (node (lf 1099008067021611172) (lf 78068748337166) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 141304358969585) (lf 1062927584633421838) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1335443) (lf 3440961) (lf 8781695095570539806740) (lf 1335443)) (node (lf 10920940896786848227366) (lf 1035935129564659776) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 16040714383) (lf 1144046258022760488) (lf 16040714383) (lf 16040714383)) (node (lf 139104127590605) (lf 1112497970349654048) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5436219425) (lf 3342703) (lf 8707655924293503942688) (lf 5436219425)) (node (lf 132504104607913) (lf 1144040762276560998) (lf 132504104607913) (lf 132504104607913)) (node (lf 1126021967399051474) (lf 1144046258425413678) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1728691) (lf 130853897093188) (lf 1728691) (lf 1728691))) (node (node (lf 1286173) (lf 1008913529384468508) (lf 999895880608284720) (lf 1286173)) (node (lf 16711688377) (lf 837764099160358940) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329633) (lf 9150548947436481200212) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224768237) (lf 1152999578522566670) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 123708011454623) (lf 16107724972) (lf 1071977664975962192) (lf 123708011454623)) (node (lf 9445602264933327044768) (lf 1080990364875931676) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076843046387410583718) (lf 78070694699022) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 9482770506747171700960) (lf 9445804900524521013262) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 4764917767) (lf 3244363) (lf 90165322481690) (lf 4764917767)) (node (lf 15637815465) (lf 16107765955) (lf 15637815465) (lf 15637815465)) (node (lf 6241820693) (lf 1008908582655885370) (lf 6241820693) (lf 6241820693)) (node (lf 13503584176538181550126) (lf 1112519960582537248) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 99516071190675) (lf 3391869) (lf 999887084515360800) (lf 99516071190675)) (node (lf 1482805) (lf 1080949682676662296) (lf 1482805) (lf 1482805)) (node (lf 121510733455517) (lf 7896071256936496496698) (lf 121510733455517) (lf 121510733455517)) (node (lf 16712114357) (lf 129754385449040) (lf 16712114357) (lf 16712114357))) (node (node (lf 761885) (lf 783713205909569566) (lf 1071953475720052784) (lf 761885)) (node (lf 8389091357) (lf 7084360458003596869660) (lf 8389091357) (lf 8389091357)) (node (lf 1153045214564941984) (lf 1117024663345496150) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457138711704186634616894) (lf 8117306060842591354894) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 55528894308389) (lf 1026916381881040942) (lf 8781713156148537688168) (lf 55528894308389)) (node (lf 127007486189767) (lf 1035937876062027806) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803303) (lf 135799618355220) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260685) (lf 720657309608706068) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13490266245) (lf 3244381) (lf 122052099473434) (lf 13490266245)) (node (lf 3288719375) (lf 1008923977362178134) (lf 3288719375) (lf 3288719375)) (node (lf 122609976533143) (lf 1144030865128407124) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507192107185) (lf 1112519960850972708) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7822230220957683957892) (lf 878307490654584856) (lf 792723698934480932) (lf 7822230220957683957892)) (node (lf 516135) (lf 9150539907251877609496) (lf 516135) (lf 516135)) (node (lf 53332690034719) (lf 1080987068756918336) (lf 53332690034719) (lf 53332690034719)) (node (lf 2023639) (lf 1071978764487606323) (lf 2023639) (lf 2023639))) (node (node (lf 122606352326807) (lf 878300894658461736) (lf 999907975236206660) (lf 122606352326807)) (node (lf 8523341883) (lf 1080969474154692636) (lf 8523341883) (lf 8523341883)) (node (lf 59930162274341) (lf 1135043461646352504) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023841377) (lf 78070694838286) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 99517413499013) (lf 963877534721294388) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679555) (lf 8486285992607378423848) (lf 1679555) (lf 1679555)) (node (lf 8855486620552901755048) (lf 1071938082557026324) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3277089) (lf 792714902841458708) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1106053) (lf 3473717) (lf 990873288056635412) (lf 1106053)) (node (lf 11745419399) (lf 1116994971498381370) (lf 11745419399) (lf 11745419399)) (node (lf 5436465167) (lf 1035937876733116456) (lf 5436465167) (lf 5436465167)) (node (lf 200119438647396) (lf 135805256138778) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 927837190347636870) (lf 3228009) (lf 738678305187987488) (lf 927837190347636870)) (node (lf 4362477615) (lf 1035953271707844708) (lf 4362477615) (lf 4362477615)) (node (lf 1794139) (lf 1144052855360962684) (lf 1794139) (lf 1794139)) (node (lf 2007267) (lf 108863664209988) (lf 2007267) (lf 2007267))) (node (node (lf 10268893333) (lf 878300893853155356) (lf 1071946878650286116) (lf 10268893333)) (node (lf 8120639541) (lf 7084306414808068325404) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918370892693662) (lf 131956429357152) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 17114816731) (lf 8781316789903305113614) (lf 17114816731) (lf 17114816731))) (node (node (lf 4362346525) (lf 107214867365946) (lf 1153051255569743940) (lf 4362346525)) (node (lf 96718788228421268019740704) (lf 9371909845535072895004) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 61029808136231) (lf 720654013691068430) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304358904001) (lf 8560280120191559106574) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1089541) (lf 3195205) (lf 738678302235164698) (lf 1089541)) (node (lf 128104447402149) (lf 1116999922857476160) (lf 128104447402149) (lf 128104447402149)) (node (lf 5839167571) (lf 1026916384095633454) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368016167116) (lf 135800424103968) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10134659219) (lf 3424627) (lf 87966299488288) (lf 10134659219)) (node (lf 1080969475564880044) (lf 138554572824700) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 68725718605853) (lf 7896071253637961613364) (lf 68725718605853) (lf 68725718605853)) (node (lf 8121131109) (lf 135802974240838) (lf 8121131109) (lf 8121131109))) (node (node (lf 1946378261) (lf 1035935127148740636) (lf 1153018270220582960) (lf 1946378261)) (node (lf 9150449853405299277976) (lf 1008900885000749084) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332555735073) (lf 9371954912317672259668) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224719069) (lf 7305631307199385174030) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 123708011454617) (lf 139649520590974) (lf 1071978764487606352) (lf 123708011454617)) (node (lf 581699) (lf 1144046257217454108) (lf 581699) (lf 581699)) (node (lf 66527500755045) (lf 1044913185855266830) (lf 66527500755045) (lf 66527500755045)) (node (lf 9482770504547611443392) (lf 81368424071188) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1237127) (lf 3178833) (lf 96761587040282) (lf 1237127)) (node (lf 163834346455074) (lf 139651400097918) (lf 163834346455074) (lf 163834346455074)) (node (lf 121510330785941) (lf 109964049088576) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507192058031) (lf 98417297096740) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136283283) (lf 3408255) (lf 1153009474127659040) (lf 117110136283283)) (node (lf 101716973625493) (lf 1026915283241828376) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709890928797) (lf 1080980471284400186) (lf 123709890928797) (lf 123709890928797)) (node (lf 16443547861) (lf 135805658841168) (lf 16443547861) (lf 16443547861))) (node (node (lf 14765236372) (lf 878307491057238046) (lf 8781641067768174051376) (lf 14765236372)) (node (lf 8389042205) (lf 9297969746852769595420) (lf 8389042205) (lf 8389042205)) (node (lf 6913040483) (lf 1117024664016584800) (lf 6913040483) (lf 6913040483)) (node (lf 141304358756543) (lf 8781388847497343172622) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10773348927599102173188) (lf 131954482987054) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8486430125394151096454) (lf 9371954882630858309662) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608430249) (lf 806241100255068180) (lf 128108608430249) (lf 128108608430249)) (node (lf 3211535) (lf 8707583860102396117012) (lf 3211535) (lf 3211535)))) (node (node (node (lf 109962438164612) (lf 3244383) (lf 108857020432410) (lf 109962438164612)) (node (lf 97318524477583) (lf 1117010364661170262) (lf 97318524477583) (lf 97318524477583)) (node (lf 1108007568553853078) (lf 1144031964640034902) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303419347177) (lf 96765009756208) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5838675991) (lf 1008889888743620632) (lf 8191147092427720228900) (lf 5838675991)) (node (lf 1515687) (lf 9150593950447406153752) (lf 1515687) (lf 1515687)) (node (lf 69825364451415) (lf 1080989267780206656) (lf 69825364451415) (lf 69825364451415)) (node (lf 141303956283625) (lf 1071984266676387944) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 122606218043535) (lf 954855489308098600) (lf 122052099571780) (lf 122606218043535)) (node (lf 12953575611) (lf 1008916278163537948) (lf 12953575611) (lf 12953575611)) (node (lf 107598678058756990325784612) (lf 16576307226) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70927023611969) (lf 1062927584633323534) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6641602578041397330052) (lf 131953476067380) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1695939) (lf 7084360464600666636328) (lf 1695939) (lf 1695939)) (node (lf 1925227) (lf 135800423710746) (lf 1925227) (lf 1925227)) (node (lf 3326245) (lf 8191147083631627206676) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1071938082557263892) (lf 1597573)) (node (lf 1384489) (lf 1144021520219095098) (lf 1384489) (lf 1384489)) (node (lf 7449862223) (lf 8265105207707556298792) (lf 7449862223) (lf 7449862223)) (node (lf 130307900350637) (lf 806234503990509600) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 401423) (lf 3244397) (lf 8707601881097975398432) (lf 401423)) (node (lf 106114751783085) (lf 1117018065000661092) (lf 106114751783085) (lf 106114751783085)) (node (lf 8255168603) (lf 8264979110216524578862) (lf 8255168603) (lf 8255168603)) (node (lf 2023651) (lf 16576544836) (lf 2023651) (lf 2023651))) (node (node (lf 12416393365) (lf 878307490923020316) (lf 8781641061171104284708) (lf 12416393365)) (node (lf 8120639529) (lf 8412471988117571960860) (lf 8120639529) (lf 8120639529)) (node (lf 53332690051153) (lf 1117018065336205412) (lf 53332690051153) (lf 53332690051153)) (node (lf 2072701) (lf 792711602964217870) (lf 2072701) (lf 2072701))) (node (node (lf 53330676293657) (lf 13423370412) (lf 1062958370958999622) (lf 53330676293657)) (node (lf 106115288670369) (lf 9150593952646429409308) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407277777095) (lf 792711603165724686) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304224751809) (lf 8560289127390813863950) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 87966299193370) (lf 2483200005)) (node (lf 101716705222821) (lf 1144021520621748288) (lf 101716705222821) (lf 101716705222821)) (node (lf 14295916691) (lf 837768498280611892) (lf 14295916691) (lf 14295916691)) (node (lf 9298226494919463764140) (lf 999887084515123232) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 29139004497941) (lf 3375481) (lf 1062937480237973536) (lf 29139004497941)) (node (lf 434227) (lf 1135043454868357240) (lf 434227) (lf 434227)) (node (lf 68725718556701) (lf 1026930678283665460) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389566549) (lf 120952453726259) (lf 8389566549) (lf 8389566549))) (node (node (lf 6241361947) (lf 1116999920441557020) (lf 8560181059691454447664) (lf 6241361947)) (node (lf 137451705688242) (lf 1135001674567352348) (lf 137451705688242) (lf 137451705688242)) (node (lf 70925010214945) (lf 1144046260975550548) (lf 70925010214945) (lf 70925010214945)) (node (lf 1153060609606975724) (lf 8560009904213916385294) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1008911880453079192) (lf 878304193596047406) (lf 1153049056546455632) (lf 1008911880453079192)) (node (lf 1459221260487139394) (lf 1080956280149180446) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1621361843598311524) (lf 1112518859862933518) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3293443) (lf 1044916484389945364) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3293521) (lf 999895880608120858) (lf 11208351879)) (node (lf 130304007577765) (lf 1008922877850550356) (lf 130304007577765) (lf 130304007577765)) (node (lf 134154714497172) (lf 1135012670757371968) (lf 134154714497172) (lf 134154714497172)) (node (lf 9372026984762366017742) (lf 135800692539428) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 99516071190661) (lf 702645114081869848) (lf 9445723845626832846880) (lf 99516071190661)) (node (lf 1098979476296319124) (lf 7084387477402337886232) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9298167940976811344076) (lf 1117024661466447930) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2023543) (lf 999920069864292403) (lf 2023543) (lf 2023543))) (node (node (lf 18144022454287) (lf 1008913529518686238) (lf 8781650074967428808752) (lf 18144022454287)) (node (lf 1423205656265392156) (lf 8264979100320919928860) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 15504007331) (lf 9372063005305799114848) (lf 15504007331) (lf 15504007331)) (node (lf 140203773386943) (lf 792711605111881742) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 99517413499043) (lf 1135014320159031342) (lf 99517413499043) (lf 99517413499043)) (node (lf 15570903238) (lf 837764099965665320) (lf 15570903238) (lf 15570903238)) (node (lf 136904835899593) (lf 81369229582356) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277077) (lf 7305649324896429572116) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1171595) (lf 3473761) (lf 129749620490266) (lf 1171595)) (node (lf 131403519221903) (lf 1026943869671735392) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167513) (lf 1135030262943416416) (lf 5839167513) (lf 5839167513)) (node (lf 1153054011731837160) (lf 98418102501424) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10268893319) (lf 1116999920173121560) (lf 891802890871013412) (lf 10268893319)) (node (lf 1466535) (lf 6862900449926877265948) (lf 1466535) (lf 1466535)) (node (lf 105785658228184424664121374) (lf 1144046259633373248) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1153058410315284664) (lf 1153057310265835630) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 999903581619609750) (lf 1008913530189774888) (lf 140746078945348) (lf 999903581619609750)) (node (lf 12819325103) (lf 1117002669220626460) (lf 12819325103) (lf 12819325103)) (node (lf 130307497681061) (lf 135804450734131) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926620958785) (lf 8117459183229922230286) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8412526040113556504708) (lf 1144021519816441908) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1794243) (lf 7084387486198430908456) (lf 1794243) (lf 1794243)) (node (lf 909419) (lf 96760446189594) (lf 909419) (lf 909419)) (node (lf 3457321) (lf 9445525680646158417940) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 155655) (lf 3260715) (lf 1044916484390289428) (lf 155655)) (node (lf 6912598055) (lf 963877535123947578) (lf 6912598055) (lf 6912598055)) (node (lf 8634058124478226382986) (lf 8265006128515753967656) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16846266603) (lf 5369126938) (lf 16846266603) (lf 16846266603))) (node (node (lf 3154370575) (lf 3457381) (lf 1071978764487606298) (lf 3154370575)) (node (lf 1071953480082833550) (lf 1117015862219309152) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6510256153) (lf 1144039661221429348) (lf 6510256153) (lf 6510256153)) (node (lf 1153054011597586608) (lf 1112511165563125808) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 14429708439) (lf 756690508633669660) (lf 1153011673150816292) (lf 14429708439)) (node (lf 1368215) (lf 1080950782456741916) (lf 1368215) (lf 1368215)) (node (lf 140202699612375) (lf 1008923977697722454) (lf 140202699612375) (lf 140202699612375)) (node (lf 8389615675) (lf 666610814739972110) (lf 8389615675) (lf 8389615675))) (node (node (lf 2214846493) (lf 1116985075893731368) (lf 1062971565098647620) (lf 2214846493)) (node (lf 17114325151) (lf 8486457122796149047324) (lf 17114325151) (lf 17114325151)) (node (lf 1062977070778040484) (lf 806225706689396750) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 141304359002353) (lf 990869989521752078) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1204363) (lf 3277117) (lf 9445723839029763080212) (lf 1204363)) (node (lf 89464347826477860678582308) (lf 1008913531800387648) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 13893165199) (lf 1080989266169593896) (lf 13893165199) (lf 13893165199)) (node (lf 139104396091597) (lf 98417028661280) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 401441) (lf 3260783) (lf 8117360113933724549152) (lf 401441)) (node (lf 106114751766697) (lf 131956831969382) (lf 106114751766697) (lf 106114751766697)) (node (lf 16846135515) (lf 9298167915131978907694) (lf 16846135515) (lf 16846135515)) (node (lf 2056371) (lf 129754385449028) (lf 2056371) (lf 2056371))) (node (node (lf 10404368998033204142098) (lf 963856091493089308) (lf 891809487940780080) (lf 10404368998033204142098)) (node (lf 16711622837) (lf 9371702679952213475356) (lf 16711622837) (lf 16711622837)) (node (lf 6510338081) (lf 139654084493438) (lf 6510338081) (lf 6510338081)) (node (lf 8389566573) (lf 1044913185855062030) (lf 8389566573) (lf 8389566573))) (node (node (lf 123705863954589) (lf 125357413204068) (lf 999920069864292432) (lf 123705863954589)) (node (lf 1153027620231119024) (lf 9150611967044938924060) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407143297191) (lf 78073312083982) (lf 131407143297191) (lf 131407143297191)) (node (lf 141303956250817) (lf 8781695092272004923406) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 1071944679626637338) (lf 11074183301)) (node (lf 15637749925) (lf 125357748936804) (lf 15637749925) (lf 15637749925)) (node (lf 1744981) (lf 1135006073687605300) (lf 1744981) (lf 1744981)) (node (lf 13503584176538450182222) (lf 1112518861070893088) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 83418980732527781374738436) (lf 3539321) (lf 8560181050895361425440) (lf 83418980732527781374738436)) (node (lf 1532083) (lf 1144052856904466556) (lf 1532083) (lf 1532083)) (node (lf 123709890978005) (lf 1117024661063794740) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980582645) (lf 127550328799283) (lf 16980582645) (lf 16980582645))) (node (node (lf 237589) (lf 878294296917508126) (lf 999895880608383024) (lf 237589)) (node (lf 8389140539) (lf 1080959578549895196) (lf 8389140539) (lf 8389140539)) (node (lf 141302345474209) (lf 9371954913417183887446) (lf 141302345474209) (lf 141302345474209)) (node (lf 2089087) (lf 738668408778031118) (lf 2089087) (lf 2089087))) (node (node (lf 15235063971) (lf 954870335063883822) (lf 9445732885811436437596) (lf 15235063971)) (node (lf 12027736550504854511682) (lf 1026915283644481566) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136904835916005) (lf 1153057303823384590) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178765) (lf 6493974571253223391252) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13490135175) (lf 3440987) (lf 108856349327386) (lf 13490135175)) (node (lf 15839109284) (lf 1135023663659057236) (lf 15839109284) (lf 15839109284)) (node (lf 52232641470535) (lf 136352865026168) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372022478413690945710) (lf 1112516662316040228) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7822122132367603810436) (lf 783709907374686232) (lf 8707908125872637149216) (lf 7822122132367603810436)) (node (lf 516147) (lf 1117002668952191000) (lf 516147) (lf 516147)) (node (lf 9298167940976408625308) (lf 9298113881832055013440) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2040055) (lf 1044957171353976926) (lf 2040055) (lf 2040055))) (node (node (lf 52228882915343) (lf 1144001176099864606) (lf 8781713125362212110384) (lf 52228882915343)) (node (lf 8523358271) (lf 9371783744745506291740) (lf 8523358271) (lf 8523358271)) (node (lf 59930430971941) (lf 9298276031209849946212) (lf 59930430971941) (lf 59930430971941)) (node (lf 9408965512754617893054) (lf 8781442890692871716878) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125905692598437) (lf 878307492533633076) (lf 125905692598437) (lf 125905692598437)) (node (lf 876635) (lf 131952939434024) (lf 876635) (lf 876635)) (node (lf 132506789159081) (lf 1044933529773604884) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293467) (lf 8707601874500905631764) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 548883) (lf 3440943) (lf 891794095449096212) (lf 548883)) (node (lf 15503532199) (lf 1035935129162006586) (lf 15503532199) (lf 15503532199)) (node (lf 5436465223) (lf 954873083440300072) (lf 5436465223) (lf 5436465223)) (node (lf 200118431989860) (lf 135804450734106) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 113811198828687) (lf 3424615) (lf 6493992592248802672672) (lf 113811198828687)) (node (lf 1450033) (lf 1144037459983581280) (lf 1450033) (lf 1450033)) (node (lf 1549291054145634328) (lf 139654084264062) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 111830139851395718072385586) (lf 1112519961656279088) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1677910037) (lf 783712106397941788) (lf 999889283538616356) (lf 1677910037)) (node (lf 1515577) (lf 6420223628153316507676) (lf 1515577) (lf 1515577)) (node (lf 8265145767599913156766) (lf 1117010368754810966) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16980599003) (lf 8191020979543525720078) (lf 16980599003) (lf 16980599003))) (node (node (lf 4362346527) (lf 107214062059566) (lf 1071984262045827140) (lf 4362346527)) (node (lf 8657575985) (lf 9371900838335818137628) (lf 8657575985) (lf 8657575985)) (node (lf 1892455) (lf 98415820357646) (lf 1892455) (lf 1892455)) (node (lf 141304358969569) (lf 1071934784022380558) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1597587) (lf 3522881) (lf 9445777882225291624468) (lf 1597587)) (node (lf 10920940896786848227364) (lf 131954281373760) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1071978770998018190) (lf 9298275998224501112872) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104127590573) (lf 87966299349024) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1225023082331373582) (lf 3482023) (lf 8781442900588476366880) (lf 1225023082331373582)) (node (lf 864788446912544936) (lf 136355549110392) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1810525) (lf 8264979113515059462196) (lf 1810525) (lf 1810525)) (node (lf 9224480056518695862450) (lf 135805658841156) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214830107) (lf 1026906486276390940) (lf 1044931877553078320) (lf 2214830107)) (node (lf 12416524441) (lf 864785696924631068) (lf 12416524441) (lf 12416524441)) (node (lf 6510321745) (lf 1080987070099095636) (lf 6510321745) (lf 6510321745)) (node (lf 141304224768221) (lf 6051252710184853962766) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 106113677893785) (lf 136350985707640) (lf 1153042459476590672) (lf 106113677893785)) (node (lf 1153027619828400288) (lf 9150620974244193681436) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 9076870068535266164902) (lf 98415820800014) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9482770506747171700928) (lf 720657306387431444) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 4765048839) (lf 3260747) (lf 990882084149297178) (lf 4765048839)) (node (lf 15637881001) (lf 136352864755832) (lf 15637881001) (lf 15637881001)) (node (lf 5704818709) (lf 131953878990906) (lf 5704818709) (lf 5704818709)) (node (lf 132507192090855) (lf 1153009474127421472) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 117108257235091) (lf 3416479) (lf 1044923081460154400) (lf 117108257235091)) (node (lf 3557072917) (lf 6641584554839210524696) (lf 3557072917) (lf 3557072917)) (node (lf 139103053766813) (lf 8265006138411358617658) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980549861) (lf 135805524607056) (lf 16980549861) (lf 16980549861))) (node (node (lf 121506840682645) (lf 878300893987373086) (lf 1153018270220681264) (lf 121506840682645)) (node (lf 4362510365) (lf 900818891990007836) (lf 4362510365) (lf 4362510365)) (node (lf 1153045214564941984) (lf 1144046261109768278) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358985967) (lf 8191093037137563779086) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10773132748219717271556) (lf 1026927929101942830) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 127008023060679) (lf 1080987066475216926) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 720657307662549012) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293453) (lf 8117288049742616723476) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13490266265) (lf 3277149) (lf 127550328700954) (lf 13490266265)) (node (lf 7449485359) (lf 1026938372113596502) (lf 7449485359) (lf 7449485359)) (node (lf 1108007568553951430) (lf 1008923975818674262) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303419363561) (lf 1153011673150677028) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7822230220957885309060) (lf 109964250251288) (lf 7305703376888051138596) (lf 7822230220957885309060)) (node (lf 93696104730989123072213014) (lf 8265105198911463276568) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701911) (lf 9150593972437638709312) (lf 69825498701911) (lf 69825498701911)) (node (lf 2039929) (lf 1112519964743286878) (lf 2039929) (lf 2039929))) (node (node (lf 105014166282383) (lf 878304193193394216) (lf 1044943972181000260) (lf 105014166282383)) (node (lf 4228243487) (lf 9298023790048298139676) (lf 4228243487) (lf 4228243487)) (node (lf 107598678076773038304280644) (lf 1144050660901109880) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70927023841345) (lf 990869989521653774) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 125906229502117) (lf 1008913530995081268) (lf 125906229502117) (lf 125906229502117)) (node (lf 1794253) (lf 1080959579355201576) (lf 1794253) (lf 1794253)) (node (lf 9150634525732254580904) (lf 1112519959777230868) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3178789) (lf 7305703368091958116372) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 999880487445594132) (lf 1138821)) (node (lf 15503581351) (lf 1116999922454822970) (lf 15503581351) (lf 15503581351)) (node (lf 6375989319) (lf 131954818482216) (lf 6375989319) (lf 6375989319)) (node (lf 132507057873125) (lf 130849266098202) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 927837191354310794) (lf 3309929) (lf 8117306070738196004896) (lf 927837191354310794)) (node (lf 4362477609) (lf 131956697292900) (lf 4362477609) (lf 4362477609)) (node (lf 6376104027) (lf 7822230230848925761582) (lf 6376104027) (lf 6376104027)) (node (lf 2007251) (lf 135802974158916) (lf 2007251) (lf 2007251))) (node (node (lf 10805780631) (lf 837755301926486044) (lf 1153011673150914596) (lf 10805780631)) (node (lf 4362543145) (lf 900812294920142876) (lf 4362543145) (lf 4362543145)) (node (lf 9371950412022486253726) (lf 1117015866312949856) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 17114816699) (lf 9445399576558056931342) (lf 17114816699) (lf 17114816699))) (node (node (lf 6509830173) (lf 105564660129856) (lf 990900775847329862) (lf 6509830173)) (node (lf 106115691323553) (lf 8412724189696705167388) (lf 106115691323553) (lf 106115691323553)) (node (lf 108203214782563847118798886) (lf 1112477078420455438) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358772929) (lf 8707854072781503954958) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 172037) (lf 3227973) (lf 792721498568917018) (lf 172037)) (node (lf 11879653543) (lf 1135012668542779456) (lf 11879653543) (lf 11879653543)) (node (lf 6107603027) (lf 131953073684526) (lf 6107603027) (lf 6107603027)) (node (lf 9298240007368016167084) (lf 990879885126164512) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161191059) (lf 3473779) (lf 990879885126303776) (lf 14161191059)) (node (lf 1080969475564880040) (lf 139654083993726) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 68725987057749) (lf 8265006135112823734324) (lf 68725987057749) (lf 68725987057749)) (node (lf 8121131093) (lf 1062958375723958342) (lf 8121131093) (lf 8121131093))) (node (node (lf 51129237069845) (lf 131951865454620) (lf 891809488611885104) (lf 51129237069845)) (node (lf 1531963) (lf 1035922482765021212) (lf 1531963) (lf 1531963)) (node (lf 70925010313249) (lf 1080989269122383956) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224653533) (lf 720654011073822734) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 864779649745649816) (lf 139651064365182) (lf 1153043558988234832) (lf 864779649745649816)) (node (lf 1630403) (lf 9298275991627431346204) (lf 1630403) (lf 1630403)) (node (lf 57731273498665) (lf 1044933529370951694) (lf 57731273498665) (lf 57731273498665)) (node (lf 9482761497348356702400) (lf 891794094777647124) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1368199) (lf 3211601) (lf 891809487940616218) (lf 1368199)) (node (lf 163834346553390) (lf 963886881576763476) (lf 163834346553390) (lf 163834346553390)) (node (lf 134705007206549) (lf 1008911881190768704) (lf 134705007206549) (lf 134705007206549)) (node (lf 140203907735759) (lf 135800692441124) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 86321931657349) (lf 3441023) (lf 8191345248612301635616) (lf 86321931657349)) (node (lf 134702322458773) (lf 131952939302936) (lf 134702322458773) (lf 134702322458773)) (node (lf 139103322218701) (lf 1080987068354265146) (lf 139103322218701) (lf 139103322218701)) (node (lf 16443547829) (lf 140746078945331) (lf 16443547829) (lf 16443547829))) (node (node (lf 120957017759892) (lf 109964250300446) (lf 9445723854422925869104) (lf 120957017759892)) (node (lf 1423172670513905692) (lf 7084387479601361141788) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 15504023779) (lf 1135039062526099552) (lf 15504023779) (lf 15504023779)) (node (lf 140204578824415) (lf 9445471634152094990350) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 95119098552483) (lf 1116988374428614702) (lf 95119098552483) (lf 95119098552483)) (node (lf 8486466154191170060422) (lf 1080990365010149406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803301) (lf 1112485874916261908) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440913) (lf 8781370836397368541204) (lf 3440913) (lf 3440913)))) (node (node (node (lf 900812294652477572) (lf 3277151) (lf 120952453726234) (lf 900812294652477572)) (node (lf 131403519221927) (lf 1117010368419266646) (lf 131403519221927) (lf 131403519221927)) (node (lf 9076798001593970114710) (lf 1026943871886327904) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507057856689) (lf 135801497747504) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5838725143) (lf 1008913529116033048) (lf 8560081973902582349860) (lf 5838725143)) (node (lf 1515671) (lf 1080989265095852056) (lf 1515671) (lf 1515671)) (node (lf 69825364418591) (lf 1080990367291850816) (lf 69825364418591) (lf 69825364418591)) (node (lf 141303956185273) (lf 1112519965414375528) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 122608365592719) (lf 954870334661230632) (lf 127550328799300) (lf 122608365592719)) (node (lf 12953575599) (lf 1026930676673052700) (lf 12953575599) (lf 12953575599)) (node (lf 107598678076773038304034852) (lf 135800423866400) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 70926889590881) (lf 1071934784022282254) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8412526040113757855906) (lf 131954483036212) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1794255) (lf 8264952085320225423400) (lf 1794255) (lf 1794255)) (node (lf 7449976939) (lf 90163376324634) (lf 7449976939) (lf 7449976939)) (node (lf 3375401) (lf 8560081965106489327636) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1138823) (lf 3473719) (lf 1153002877057892372) (lf 1138823)) (node (lf 57727112241189) (lf 109964250579008) (lf 57727112241189) (lf 57727112241189)) (node (lf 6375989263) (lf 8412679160297501147176) (lf 6375989263) (lf 6375989263)) (node (lf 139104127639725) (lf 1112479278651703328) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 663567) (lf 3260781) (lf 8781388857392947822624) (lf 663567)) (node (lf 132503030849709) (lf 1135032459752079460) (lf 132503030849709) (lf 132503030849709)) (node (lf 6376087579) (lf 1080969475362652206) (lf 6376087579) (lf 6376087579)) (node (lf 2023635) (lf 122057803939908) (lf 2023635) (lf 2023635))) (node (node (lf 12416458905) (lf 109961632899100) (lf 8560289139485441769508) (lf 12416458905)) (node (lf 8120639513) (lf 8486258964412544385052) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329693) (lf 131956832010342) (lf 70925010329693) (lf 70925010329693)) (node (lf 8389615725) (lf 78069889187854) (lf 8389615725) (lf 8389615725))) (node (node (lf 6510092321) (lf 116561320181844) (lf 1071965570347958342) (lf 6510092321)) (node (lf 141300197695665) (lf 9298167905236374257692) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777063) (lf 806241099852414990) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224686305) (lf 8707863079980758712334) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 990879885126008858) (lf 4630683653)) (node (lf 11879653541) (lf 116561655914580) (lf 11879653541) (lf 11879653541)) (node (lf 14698602707) (lf 864790096044884020) (lf 14698602707) (lf 14698602707)) (node (lf 9298240007367613317292) (lf 1112511164489383968) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 46731190542357) (lf 3408249) (lf 1071944679626932256) (lf 46731190542357)) (node (lf 483379) (lf 1135043458626453624) (lf 483379) (lf 483379)) (node (lf 12839366271999406669852) (lf 131954818580532) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389566517) (lf 120958292295760) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214830101) (lf 1134992877333479452) (lf 8707755012281399296048) (lf 2214830101)) (node (lf 137451705688242) (lf 900815593455075356) (lf 137451705688242) (lf 137451705688242)) (node (lf 106390194929471084095471648) (lf 8412724221582542372950) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1153060609606975708) (lf 8707583856803861233678) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1008911880453062808) (lf 864786795295408174) (lf 1071986461069115472) (lf 1008911880453062808)) (node (lf 1459212463387459588) (lf 9297915704756752678942) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1621353597059760168) (lf 1071934784022142990) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3318163) (lf 1062930883167862804) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3342673) (lf 1044931877552914458) (lf 13355835527)) (node (lf 11812577444) (lf 1026937272601968724) (lf 11812577444) (lf 11812577444)) (node (lf 1098999269653364884) (lf 1144019870012129344) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372026984762366017710) (lf 999889283538378788) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117108257235077) (lf 878287699444989976) (lf 8560289137286418513952) (lf 117108257235077)) (node (lf 9002839869819446395028) (lf 1080966175351324696) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8265136760400524181660) (lf 1135039059975962682) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 991351) (lf 999920075568562268) (lf 991351) (lf 991351))) (node (node (lf 52229017165851) (lf 1026907585788018718) (lf 9445732861622180626480) (lf 52229017165851)) (node (lf 1564735) (lf 8412553052910864777244) (lf 1564735) (lf 1564735)) (node (lf 8634112179769926238370) (lf 9372081019704308629600) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445881521099734106334) (lf 8117360104038119899150) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125905692565667) (lf 1144021519413788718) (lf 125905692565667) (lf 125905692565667)) (node (lf 745551) (lf 864785697729937448) (lf 745551) (lf 745551)) (node (lf 136904835899561) (lf 98416223453204) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162395) (lf 738671708118220820) (lf 3162395) (lf 3162395)))) (node (node (node (lf 17985404932) (lf 3490145) (lf 130849266335770) (lf 17985404932)) (node (lf 131403384938639) (lf 1026943873429831776) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120967255) (lf 1144037462198173792) (lf 8120967255) (lf 8120967255)) (node (lf 9445818464107210014896) (lf 135801497845808) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14429659287) (lf 1135014318682636312) (lf 90165322743844) (lf 14429659287)) (node (lf 1466519) (lf 7822131141761518780444) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424395685918) (lf 963886881912307796) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1121531563521933496) (lf 666610811921399822) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 999903581619609742) (lf 1026913083346157608) (lf 1044956066809086020) (lf 999903581619609742)) (node (lf 12819325087) (lf 1135017067730141212) (lf 12819325087) (lf 12819325087)) (node (lf 134706081112293) (lf 135804584968243) (lf 134706081112293) (lf 134706081112293)) (node (lf 14167680482238421467232) (lf 8560181040999756775438) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 8412526040113757855876) (lf 864793392365174842) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925315) (lf 8264979106917989695528) (lf 1925315) (lf 1925315)) (node (lf 876643) (lf 98418102239258) (lf 876643) (lf 876643)) (node (lf 3522857) (lf 891794094777991188) (lf 3522857) (lf 3522857)))))))
set_option maxRecDepth 524288 in
private def p41572 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6d403882db00fa3c7492f92d685b72af40d681b50366497c1d382fb14124b5400b8027026a4acc07280e70db20b6c0f18949010e048c4dd4abd80fa4a6a283c6e70a0d2a2e96888e912b64b2420183f315161b9c56084e3157a046495986fd0d964b7496c4abd8dce005c00f8abca5bb027c82c9145225204cc229892295832a2c37388e92592005c00f81af157b01cc283807095174b44474895b157a4b6c5454abda5a223a44ad8abd150e1db456092db86f60e9a96cc07d1e3a3d7c09d853112554b4e37385e324651c063738700942b01f419c8a1491d34b24474925f25a64b5e09c8339122d4b564818087121d4b4e03e8a1491d301f40d981af11d2285678e8a09813e4162474d25f067223a450a87a7142123a692f83391412122c47452c9a59201f4798809f21494b4600b801f259f0cac904c32900e1289620183fb0a26063428648eb9196226a0cec6e72411064e1999208831b01f41bc810702f1062e0c68a25031623d20c6c18d032623aa0c6c19d03194b0e2f292c2a59b0dec3ca83aca59701f44b3c2f705e605e24a8c36106ce254440b896691a3234c46852c980fa026c963c0a91eb94b162f285e300e928ce9358a32a5871b9c19886faa583127c0b38126a57f06cc1d552bd8166049a41ac8cb1069256e03e895b1ed14aee09392b9a3d21f1a283c5e90a0d4ade21c8472a56b1f44415883c92b7027c8a748e180fa49ea0c9c19311c1062e0c5819d12b526d61c18282932f265c4da52b380fa4ac6782809f1fe14abe04f8f18a55b3ccc955c09f21694aa609d8fb4a54f3dcc04f9176a54b17449514997932e1dcc4d752a3841e16b294dc37725354a8628b854ea53f3f240978fb4a53b15e435752558dce0cc492a529b84160a8414152998dce177c37d52978dce495294ac6e706621b1c2f286faa5271a9439f5291870a1982541ca83155e1df4517526f8d9e49ba947c32906f60ab41d34ab795061dc455b528d81c2137a945c191010e3cea8fbc2ef23ee1fda4edc77913b5205e1c091de8f831f0440b52898dd21c2c3af528783660542942c2c506421b4c16e4ab395661de45175283a4ee08b23fec8af0ff9477e16391dea50307ec12f527f8c521d02547c82d1183230c4604a8ba4fe2a3c3b58a8aa4ff1ddc3b88ac4a4fb1b3c39f495383f6099a0c6c18d12a50b8616282e0a4f71964143525f858e497a93cc70b0e7949de3fe88af118949d6162832105b949ce3148264a4e318940fd526f8c421cf2936c1391f5d49ae9358a8b0ef22892935c7770efa28da934c0fb02ff0de40bc417b82f60c0c0bf504186724102933c6d30e7d499619c8a14a4c71b4c927482f8f8220ba930c5570b09497e1ba833a912322bc448525d8dce1b2492d82f50df522c637386cd064e1bea3e1c7c311621a3a92dc5570b59496638b876290331f0c40c82eea4af20b43fdc8c30ff5222e469888aa4ab1b1c37d52538d4e0c32928c70b0d5d493e385873ea49b0b1c37487170d5d492e16282da85bf0b1416f5249957a2b043b78a32a48f1dec55e52458bf21842144c70b0ec10a1e14383010511490e0a781bea4831f74063523f838a086a3eec8390e8b22a43ee42d9858a0b623a0c7450d261d0258acb1517ea0d245fe523d858e1c441a051ef8dda03fc21c847098171b9c3648aec980f0b1c19d49878dce48f24bdc6d10e8525d64bd8987090a25d2602cc0b180a12146034aef8dce2bba2c6c6eb042615742d545878b0e1a542c643af8896113c78643ab875e0bcc1d5400b8016000424b814d07d201fc8f78848a47b0cc436586fe9adb33e46b6876f1add48ee36a8584a473315c3b98c7e912f0e7c1cc830c8b7f20ec2df87bf8f7e225a91bc89d106f22ec41b523586020e9a919c32d0e01218641a88cb10c1203e13982ef101e230c40e43d5876e0f52328c6e70a0f0cc438044618dda1944203843f0a0e1c5423883030ec5116e22d869708c148c634986a508b12bd6165810123c12bce10785ae95db0cc437f4aeb95d62bb4579847915e948be070845ca45b0ccc3804aef86661bfa575cae915de11ec5754ae988fe1214574522b80fa0252914c2170aae16aa913c6c90df1489603e8093012a01d4039810707060cbc8f0522391922002910c3b30f8e20cc1df844700fe04b4272521f8aca183a90ec3210751486e3e69219915221ba90bc3b30ada01041e048098f7e202290ac603080d484e08c80e4a42301041d983c103a6483e41d87f390f21fca906c4a90d5d200e46588028fab1f54401520b8bfa09bc12a52098d8e1bf2903c041044215a40e852058046006c901c24d00e948061978250a3ff0cac1d651fd919e22ca41fc8c9107d47ee011801b00e947e62fc860e90270bbc40991f791a620628fac377051947ce11f8074a3e320048f7c8c90f8d47b6123807481af0e1c38580d68fa723243e951eb822e0c328f4c8c90fbd1f5646587d4a3cf228443c87cea3cb1f2c3f8c8bb0fe1478e2b3860e90ff220443f40d78dd214143c487628197032c06b8032a3c31bac107830ca3bf1c5c19f51dd885a02620f5c1db03d600ca8edc32b035e04828ecc6e90cb635a610b85b0985735a42db8c2aa3af083c2d551d5841e17541e785aca3a735442da8d52a3a303fc2384239849608e418651cf80c20f622cbc5550b2d07960eb81e50065) (q (ReplayFast.packedGroup 6 0x24603e8090a3bb01f48ee409980fa02628e7c3b7239d1d7e374875e86830b1c1a047678dd21d9a3b0c6e90ec111161dc84448dff1b9c37f46fb8dce1bea37cc6e70df11d96374876481730b2c05c42dd858a0b722d6c6eb0b5935a63758d688b631bac2d845a98dd616a28ebc6eb23ad16ae37585aa8b5f1bac2d743d7876e0f5a1e9c3b707a5157e1dd855e83930b240e451d58dda4752049c07d0125474637691d088df1bb423744778dda11da238c6ed08e111d63768474812b10b404a46a18d424bba4a8c79925290d961b289509817177c60548a78c9613f44538877915221da9c2c13301664aee95d807ea707169c10d5381884a101a9acc4a726b14dfe08f824900e14dd608c922d049208dc96b9375036d4df61f583f709bd4dee13a923ea6f309d418648ab90f222aa935c5f924d54dde3a4864aa6eb4b5c03e839705420c3402d8090a6d304649b45373873a4daa9b8c04703f14dbe0ac81b8a6d701549b5536d872e09ec15b536b80ae0c329b4d36301cd4d9e2fb864aa6cb16442de5363804201c29b0c3c123fb48dc307407b849a01e603c801500f5206e39484c0848b0bbc34791fd103507fe122830c83ef07fc00d81f6812b01f402e827f01294d7e3678742a6bb0c8419580e4a6b70c8c0725359894a1aba992d325082e10648da5357849e0c329a1c14126852086177883110414c6e3d9931b0f691f8646587e0a6ab00b407553478be617c42ab85b0a66f1bd43db47c991961f22999c3b9080d4cb6996813d02963bfa996cf0d026a3c92982ca27147a1dc451a486f90de22a441c50838272053484152fd8e2a1d8a400d32d10014bd60758154a45b014c81fc04300e122863a982810cc50cfe163837f067d209e0a0814d027240fa1efc3e107be1ca497e47df8dce48b219ec2c7067911ce99b93050836103c97a8f8d104e3c8c09c840f0836105c7c484191f1e3c8c0b681591b6210341f087df0c221c7439187291f223e1c2a28751094614342398f8b26663db2239c66f0f6611cc0d2843909c1209e982841b081e4bd4413889f82723c8a413d3050836103c97a8f8d08323e3c20b8f89266e0a3c1f083df26aa3e1c3948611113e22844548879104e21bc3e784c100fe146401b8f0b023206f41c59346a6ab10341f0854309464bdc9908f910e46184445088790f9e01fc01b9355029e3c2a97dc6ed08e5223e461888ea5eb01f499b9305082e103c20683df25ea05640b890790272014c04a826b25f54d560dd81b906560e9a9a9c14d23554d4621c86aea69f0cac038534d84860474038534b8cde4d2a97ed2fd0c214d2e37b87ae916722cc3475349867242029a2c02303f14cfe01181f4a6734ce40955337a60a4cdc207841b014e10341f090d121963cdc394807d0c22014c0498159267d4ce60068258a66f4c1499c9336a6830bdc0be5339881e4ce42a09340a66f4c1499b9344a68f0d6c19c8f22a68b103c9a0c0a707c2434486a87230c22228443c87cf26824d0e09c903ca68301fc01d90b4a66f4c1420793372677029c8685337a60a4cdc99cc417081e4cea99bd30507c24cdc3089339081e103497b8159014e4cfe81e81390fbd4ce620c840f26714cde982841b081e4cdc99ec0a71e6d4cde38e8417081e4cdc99dc0a721994cde20c840f051e103499c93370cde029c85a903d219e04e49995339814e434a99bc751266d4b6607d92d89137226c4658856a66f1ecc3d6832d074a05dc14085130802198a99ac30307494cce1f0803b243e479e8f3807ea663082c142532f8f661eb419683a48fb722ec3ed532d919220ca995c053245528262518a08a56f1bb495b530d8c16182435752eb82e24baa04bc07d012d4bee97d8339100e1f940945305881a4c14055919922d6107c01d8f7b00a648ac1359075261a01fc8f892faa6534ba418686f70f6d4c1698280ab264610340b892f2a60b02ac982532783f60b541865325a346467c20e9198a347104c20891a2a64702747bd52eb8a8a4baa990c75d0a254c7e022811f048601ea98ec7510cc54c6e3638742a6331c4419e531787761aba98acc0306862fea0d0c52703414c4e19583a4a62320044648822a61f147c260530d827241d2985c329074d1f7e1ef87dea5f70f8497d5309a4462262983c11d06194c1605390c28fbf226446487df067204a2981c11900e54c0645488268fa320ac3e852ff8232039a3f6c8a90fd94bf644f921909814bee19c8256a5f3128c28952f789461d442a08512a5eb1034979c07d00a6024a978c6ed0dd2145a977c2fd0d5616aa976c5bf07811f9645487e4a5d71d4428952e987360e8418652e785960b2401952e5a3ce1842971d2d723b94b86297853b21ad4b7e96f92e10a4614bc8e352e1a5be46bc28d91b6a5bf149429c8531234d4b76127811d00ed4b6603a8073065e048296bc16b02de0c32959c2050b2d49ae01b807f23ce183a28ac8791141144628a83f70a2149660818470a4931ba41c092588ec71ba43b152478e221cf2562c2c501b20c9416e433b858e0cea51dd249158a28dc3b58a3a958b1dcc3bc8ac495672acc5574ac18ad24842519ca3324d6491c5434abd8276429a545c2f705e6060a504c54309c5214e42983e8937720d442b48e98fa220ac42f433b86fe0cea37ec6e70df90b6e47492c9002e007c9688a8b0366) (ReplayFast.packedGroup 6 0x52d61d182b8a9671f1442a48a38bf2159c30781d10feb1fd445141d183860742a58c84310b152be24c881ea95b1684186536187664d82a55c6030cc5525e36b9496a95302d418654a7a8f60a6c07d922ca6334c6440e53cfa79e04aaa2cc26b28b15236020948ca94b483c0e854a386d2203aa03c419280d52869bc949f82ea024aa4ec02101d5526e2158092a93301042b683c2a92f07bc92554958bf2207aa49c5f904a9524612381fa8caf109c02c8656a91f0c54379548da7d2483c90353618aca4d82a45c8010781522638b83810ec1521e1c582b6a7cf00fc9f347d584e21f52a42d21907d14b6696c8072a90711e41e4548190861f8aa3dc05326f22334a3d547f859a073aa3ec30d28f704749165479820e11d2430c3bf10c2123a9abc23b26ad51de33c863aa43f17e490f5475893e517e20e87c490eb014ca2f94628caf0f4c32b83d490e704bc24f815f09f621cc43a87e11086049c00383c8a6f3024c9bc922aa8e70f74a2e5471864a0b72a37c7dd077d51b62b2946ba83a01faa34c02d016207ec16680c4a8cf09fc140830ca8cb1154a0d546380a64b72a30c17502ee0c32a2fc0932456047408a937987064de2a2ec04500a647caa2dc44125f551660ac8098a8af02dca2ac4690889514e0f08032a8a3127c093544f8bfa0952a26c42d01254bbe20c92eea897506c20354498bea101aa23c11d26d5511601181faa8730edca1c5443808a01caa20c115061950fe031830ca87b17dc307543b88121ce422b84e48b3b10942ce54398c064e02a1bc737033950163669404a86b059c45d53bb808a4eeaa19c465284150c623285911a1550be03a942d80465052a15c0e50db2039aa14c17108564bcaa09c4652756504ca105427885a025496b92f2a84b127c95e54238a8e138a959c42d2565508620c8591078d507e310862f0571507695a83c0a837181ca0cc6050d5d505e07280e70db2492a960c0b302664b02a0ac1f503f2160c16e5413908621b2a08c46507914e4e2fe81c32725503e369863ca81b4d643578607080d4ffe03e842d0cd2180c2c093fea81715841e05409903e21caa03c5fd103d4f2620c93c8a80b0c9c37e5403805a07e29b8d37105b9500623183c881df0b34074c0ef003203a29ffc57b27fb102431a93338e721cc49ac93330d5d4fee1be8880a7f3056495ec13325794f4e301825d27a54fde213922aa74b05649d253f580a6068c0b793f382d64fc64668070a7df1ccc35753ed88124fae39b8634a7d315a41e053e788a60efa912c25d24494f9638e8634a7c71edc3da870b0ecd4f861c087170ecd4a762bf929ca7bf155c2d553dd8f0a1cfa9edc3eb07f218e29ecc09300b60c329ebc43908e14f5630193d38cda18e29e8c6770b114f3e3f283e8a79b12640955225808a19b411f82b326da0ae413b922523d7047c8f553cb88da042a9d5c49727554f262b493c8a78f4f1c1e053c9878216449e3c833278b20fc1e553c38de234c29e0c6770b0218e29dfc4fb10ee21129dec6d10e7d4eee1238070a7731d4428653b78e320cfa9dac30d276704040828032a763117427247d581161f5412a53af804201ca9d6c1c304a94eae28d84bea753016401953a7817200ca9d2c26b01214e869d08254a7474dac03853a19016214a9cfc26705714e763b387ae8af7071c2bd539b874606da9ccc3a303794e5e442888ca72b093415b539384e209529c8c44b077d4e3e0e28032a71b1264094538b874619cc15b5389829200dc03f53878b4e48fa9c2c45307854dce00681d0a64b1d443d95321822e233298cc8ab0c914bde059812aa5df16441e552ed9156211a975c05925bb011496e52e3847e0ae296ec23f00e14b4e1cb9372a07f046481f52b384fa48aa917c49f117548969b980708237044c08d830ca34710941e9457b8af6166c2af4ae9885a025a46dc26f186d234e213805f0131233e2cf821a8b3b16741ea48cd846e092418648cb884e017c04948c987664bb2461c07d25c5195e029922488c3195c23048bb806e4e12450c42d114122e602192dc916f10b497548b588524c82459c6e3256522be36c922e9153122c57445978dc6165a2ccc6e30b310efe1d983be87870ecc1e143bd87660ef21e0c3b307811bce36f86f28e9b1b843a6474b8dc21d2a1e3c3b5078d0f2e1da83ca912b16d469142d3857a0b4a1e4c3b5079122061639318909f4c9420791a2906310a497b47ff90621ffa415c8c3109d1ef646187bc80a3230c028480b9056202a3fac82b0fe91fa641587e8903f232c40f44a191021282443c8af110d1f6645787d8910b233c4594879919e2332438c8cf11092036469880c90d321e446d482990f220a2432c8a910c91eee45d87ba90cf22ec44a48639176218a421c8bb10851f1646487c48f7323243dc4851919221c2347c8b90d1d213e45a868e909b22dc34744a190d21282425c86709410fa642783e8909321341f4481f90960fa240ec85107d11f1642483e885df207c17747bd903a0bba028c7c500a1004e3de80128f771eec00947b98f72004a952c07d02f5064e3738192a5471e9c96952998dd64a8a94ac6eb25494966220925885131ba4144525d86624a622e3c5c724b9496e375925aa51f1e5494752278dce489a919c6e724652bb63738aeca4531bac9144af38dd62bca1ecc3b707b1))) (q (ReplayFast.packedGroup 6 0xf968bc83e52ae530761ff803287cb45e41f28595815242f22b7c27d27ed0f968bc83e51d4e3aa42b785192852014c8c384110862215c3e487e10b2a0244152827904ea47ac03881b7006a04b403f4595a852461c0ac81ab245a41c4a1290088adf45e4a1491870a4645e4a1491870822341c21888570fc215bca14918700a60f9491690090b2a0564a1290708b2b06f415280908adf014c95991932852461c1f2828f1d4e3aa408b811f26f2109c8b883dd08ea11942d985d90bc6173c69f8d45183a350435a831d0b2a164c11694c90add341e8bc83e51d4e3aa4a9f80a9217a027c7ba8079023e50a4abd8053022e461c9bc842722e211d4683557da96610c2abdd4290a46461aa9fd17907ca55cc03c8ea71d52014c05490bd035654fa9a2d42b08b2039a00ac015268955e632488ad901622b2abbc5570b510f961f29178aaeb34c40d88b8a87cb0f9485e82a31d4e3aa41f19573813e3dd21f2c0a922f10f8e0298249046e4b5c048400f87c6003c1f2956d067255c63f3956f90120962ab6c339027a04aaab5c32305b155a611981c503e9559e05a811501d555962c1857d0d5d229e049922b02b209ac45344fd884e217442a88ab10a213f427c815908c602641ec826b0b1e1932ab1c1a71195558620984112311532e1f794caaabf1ca42fb92e4aabb0c6c1124821857e0dac4104599840a15542cc43e98bf20ce41f4881d0fca2024095800d2a05556e0a28521092e206aaacc89b0c1d555e01d83beaaab1024200861909c9554e1bb8284aaa3041c238554f8b0218daaa6c1711195552e11e82b8a947528c12c543f80c250faaa4c8b50b61551e016801b01d54d56023935503f955161bd9542a7030edc9c042458aaa0912aa1c32b0751550607f92faaa7f024413a827923d554f600a9444aa77011c075802d03f554e6a228070a93b010ca4e8070a0a7106c829473b89a61b4439d4f538a0a0e1c3b240df81be3d1c7a885651ea5037e06f85690ada3e9206fcf750ace3dca067c0df019e00ca624c471115130fe6248c3f16560d0c5974c3f98920d141a48c3eaa6f0974a6e5337816600dc95cc12b257201fa624cb2d187a0d3c6244c538e6a4cda623d53718ba311c1a18c52aa6f54dc624834b187d54de1a38351187954d6103880eaa6703f407c8032aa6302740558db09b3f54946cf552f83c61b6a0eac221059e0752a96c2cf1e0d54ae2b283c0aa5319aca6e5527a56a01fa6cfce7d013e367aa92c09d015636ba907c3c1241e0752a91c7f32a431f3c03f551f8af24d62a8ec1030065341e2328d06aa37168c1ec4d179a2e452c04f8f649a2f02ac687c09d1f192b9e080803295cb02ac7b1436386c60a44101925695c72b8c6878ae508fe2b9a687c4830902345a571cd0715c6122c68755198096106c0455517813a3db2a8ac4110a4610c2a89d17502ce3db2a88c03f077d2d465a88b5d06962e7aa87c40107de19ac31a548f8d72523a5d6c5b9175934b637586e90cb934a602380e495d7174c37f48a995d622a4694848108fa34c2694cd2d090e3512454c4891152120c69454a9808e03a407382c52951305e60b8d1b0b76348aa86c019002a042aa84c5f708261f12a83c15908c613fa093c13b0932049a273c4970822207a270c4e107de139a082c10501f601ca005c00b2a12426aa7dc74909f9500642888328017002c88852e5a5ca01fa88fc17302da2332885c46520a7012c1e44fe5a4325002005c09f1ea250a488f80ab21ee53ec8929053093e17f405590f729f64494209809f1ea2002c7f280372a0e22ec03f81590f8e232c3e283b522154dbe28c936ea80311349d5511b897e399e90c885b0861002e00591109ccb1f1c03f400baa1a399c73280ab013e02a487b8f51213653ec02181192852014c0a7912527ea48b488f80912236104c4658249046e125c13c910b061a0ed4a0380b50bfa2104085800b280154367338e65222202ac04f80a921ee3d449ba909a90df0efc43784beaa0f542484d9507025a399c73291110156027c87b93751ea1542e08c8043072e0e74a0b936b016a4fc2a84c0a92221541e0a38fe4aa0b0f7403c55038bf20962a80c9bb077d53fe039807501f6233292bc31724ad53f6216922aa9f7027c7a894f980a64acaa7bc2050b6e08aaa7ac1f503f2175c45854f38eca1d7c17994f18d261bf231fc5e915d918de31b83f10c7d53be32a82170b55084601992e704220c3292bc22d24ae0e52386c70d0e1e101aa76c6230bb216121b8c3710e9553ae2da8596a9d30a040b78096a9cf09bc12b459d87b601642ce54e58f6a1ecc3638aeca9c70dd419e54e183660ea29fbc05f27ed537e382874a9a431e1c1c286590511346634986970a0211c4181876298331a4434f845c982b1b4c5624c139a32306460a85b51825346669085bb0b723462690cd210b6e3472a6ec6030c75536e3858762a61f125c98754d9894610a420354d78a3a10c2a6ac3870ecd534e2998430a9a3137c27384950e3a533e3e288990c2153363018634902b1ff440a437f86fe2202a65c4010c71532643887f8a98f100426f53b98a824ee2a62c71d09c54ee621493b8a9871b9c2f554198c7e18e43869418a983090412e82b8a97f070c03f87bb0f9552f62158171012552169d58497290952ee39b85472973138ca5bc4010c69) (q (ReplayFast.packedGroup 6 0x15840e98e58a79b027c9e68ebca8df0f6ca37804300e9020e09c803b0766399416182bf058247a43dc8083024951beaf0814700760b0c15e844f28de0322af3c1930be557961bb828aabc71a5c37e408580760ecc16182bf05821fbc91187b9010a094aaf0c09f1bb94f3604f95db106647a49e68e06abbf125c27d55dd84e2096aae7c03b0292573a9e6c13b27994d1607f846b2689576e2259556abb300ec16082bd0ad2074aaebc6d70b094f3616182bf27994a46948865cab7f0114adf55d58aae172c8eb55d38a86137a755c7cb106e18e42b08eab2ba300ec1e055cfab9e1d1441c93e6ab9f0b0c15e84530191573604f8ed0ab970b0415e8039039d572620993e92b8f26ec2185321ab8e01cc9908074ab8f015c02a91eb119a01e26e3c09f1b8d571641f80090791570e95e844f0fc656f641b9556a607010c981408b82b209ac04555b182324b728f9c04523e556ae1c18284a3db01148f655a18b0207e2acec3330df9564e0b79356aabb20d445254a58b222322a08c04326d1481e90387f110094f3e20e9318a757112c9d5538f819a00ca98bc4c9080d4b462318490a597125c26052c9880e4a1e1dc931695471b2c37c4a9f876a125c20b87c49537198432f83870c162a5e2828762952752941e04a7d888e555a332c1a92a85197e33283f90cbd29be19c85fd279d29161db8063271d28a620b941081c31b640709470944b0364ac94a0d88060fec51281a90a25273635a85bb134b0c74379497f8c821d2a4afc36d2b55254e3148266925f1b2c31f4189880a0fcc0c4892f12be2a6c4bf8a2912a626945068c07068248f417986930c6a19d437f49a5952e19acad88a1492a7257c54d892f031210141f98029002e50144a986350c72067412f833103f525fe4af8a9b031210141f983650c6a1e9c4a9495f831210141f989a50c6a2a7c4978a6f250e28a45498a0d00fa4b444af86750cd61eac1438a7d139a0a4c522897e92bf01f41d3837b06f20ddc551895f139a1dac04383391e594a1e549834714192a4e92f959714520a544e64a6f953e10141f9863500fa0b6c514877912b619d43358a15050e28344e688170676301c1a08aa312be0c0435180870b563d9c3228a92934b062454b86291349297eac1868492a7254c4f8c5e50ca1254e00b801f00e2254c03a492f934a062420283f304ba24bc31a8a9f055628a41a38351141a56744f8492f831218a454b48f986421fee369924a86cb1e74196819c844b13642a94189844a06244d282a9152d089652f8189044a28a49648295139a2a5cade89a4844b26941538264831b03640a8418994be26940c48a2911f2257c1b2892f134a0624514818d153e063c4bf8317052e099c0e58347141a205cacb8aa3139a1dbc1018395105a1fec112418da47a2834ad08c150319254e2f187de91f3297c4d28029002e062451488f912a524be4d28029002e254a47cd2cb06762834ad080fb024203640c6c345125d06264bf8029002e01f413381cb03f6497c1328a0d051e0a7415f89cd04060da40c4895f031a0de40bc8a6f01e203ec37288f9063647dcaae4189a4be283404395c1031206440c3928711f1570603e959f86723c62943ca7d125e03649434a5f934a567c1324a45948a01bc47c848b090e2a6c4c38a5eab3f567c53e8029002e007cae1823f25ba07ec08f811905ba1b64ae055c384ce2692ae0ca5f0d9a121454d55bf847e07e2acfc017003e2694acf81b52b7e01c2ad9c4d90e81567e4d28a292b3e56f44e695b3002e007c03881ab036204644af892f010e0d3c4f895c1280a2a6cae187730ef22a8c54f870b0da61cf2ae1c07d1e5a04cc78b55c180fa151c99655b38552098c0f195b2ab7b0a7c132559fab7a567c4d255bf84ca08fc133559f9452567c4f88343141a48f41a88a9eab7b269400b801f04ca0adc0388a29036224bcacb8345141956ee1c28764ab731dbcadbc7050e9956cead98029002e56d613281fcab67098c4d255b180fa0a3c14a8287139956be1be8662ab5b00a400b91e5a80a19440fd4a198e3a0d2c4ffca1913fd25360b3894c943327841a88a18a23f488c8f4825704a60f9c006812a926716e449949dba23e01c24dfd1e503a523865598a3b11c226fc4ed89d6956f1c243a64aaf956e2abaa9bc66d2a6d56ae38484f30e99569e36695a6a54b0de41d4418b830a4a940c555a9864e0b72ad3c3270dfd569619386cd2495568e98087ccab43005c00f8070ab3f10141f9832303c6097c133924b05521b5c3698634ab3b301c1a082f30d26492aacdc6d901c649d2accc3d907b9565e1be8c06ab2705440d89592ab2b06c426e559382aa036420183f3064a0b7460a86d909b9299e36982dc8977564c25c84bb14cd564e49184b7127d56462fc92e4909320dc4244943921e24cc3228942ab1f0edc1dc9540ab1b0cb43c892daa5b30e0c0398075020a4b6408e820b0619562e3658aee8eab1d540b98512ab130cbc18655878a0e56163ef8070ab0701cc2f38070ab03070c905557f80be00caabdc3ff0ccd539e2fe94e6aae7109c02f88cb07a6056423184faaa7f1e840df54c9864a0b621f2c3e522f1464e05690bc87cb0f940559130a2e3072401944fd80be217427e88ab07ce191a838c05900e93a9e22684be9a83012c9774d3f8a5e10c2683c5d90b0d) (ReplayFast.packedGroup 6 0x2a401d8db529f239249e688090f9e01fc09c8df29bfb04e46fe4e218ac218d26dfc6750c690d660a6807e85c70b8c1748359045a572a028c0831b7e36b402880831b7e02ac6ce4dbf9b7e38840558e1a9c7b01fcad183569c370b0c15f803b28523b0c70d8e069c4301446df82c3057e00eca148e831bfa386e09c849f257137b612180709bbb1f3490c93aa9b7f36fc0558dc5814e38ba6dfc0511b6b38840548e7a9b0b014c9814d81880218f2249c6f10925217e405885e9af710ac0b880969aef007401881f49ae710ac04c4c3d87d60fe431e4ac186ea220240ec6d72495201e34986a30b111f9602f88cb0d1b13ac1ec468ba5ae4f62275c6ed020e0c32258c3eb07f24f0212dc6eb29850146041805104b636b21acc03b2a46576212dc05101060b0c160803b076602a46c883591b7e17f412d8db515823664af4880510121eec3e7804900fe4b740a381191b09096e2fe8413057e0b0433b824d05660ae413583a304b63714404853910ba10c21acc08300a202a46c88d73057619b49128d9906b22b046da4359857e0b0415e824d05660ae4135838b04a648444038561260218dc38e835880a300eca7c8c3d0cee01447688ec7279a201440487f10f9e576403f8e59028e0504a3195ef1bb9014661e86790cee020c6bd841300a2109c2158e1b10ba51cc2588ac10862397c2948e6e89633b9477c82eb8a5210c2028cd7b082602a4029868d05d60b0c34582e9057e0b0401d83b3012648ac0ac826b0bfa096c40288071012200c41b87bb0fca217440e88a50c92192c6bb9429096212bc6c0859108620144275884b027204926c0cee50e923be26bbc2bf058217f412d8803114a20243e7803b07660b0c40287bb0d1a0bac34582e91aee393c72084af1afa164403f80510272212a6bdcd7b084e53e47798ac128e639a26bec41d26ed12c61df8431096213ac76e4d7b80a648ac13a8093070653e47798d7b158201147344d7ba9f2014c15d8d811c9247ac9f94c3da9f235ec1f583f9085618e431d8561187a37b439887370ebe38f46be8ed09c7b00ec71e94f91dda56b477d946325c614a40da8c789bdb18e42b0803b1bda38f61e0883b1c3720249e64ded80763b8c0a68eab00fd30f66bd83eb07f218ec2158c3d29f239246bb87310e6e1d7c6f68d7d9d8635f476b4ded815238f47278d7d8e92323a6bbd4f91c3602a46bb4d7b857635f475e8d7b1bd93af66be8053245609aca7c8ebcaa43550c15c4ebd857e0b0401d8ed11c5e17f412d81411afd2b9e029807d119a01b45734e1b80763b4475e8e2f279a050c6bfc8092a4135f6029922b04d6024c1c18c3d29f20b0c15d83b3015235f42048e1b285237b46c08d7f1aea104c24f813914dd386e15f82c100760ecc72485fd279a104c9d09223189e125444092209afb53e416182bb076635dca148ded1b0235f46bf8d750826053424b8a6e9bdb014c049816b24560e0c4669379073a0ae26e7c6cf0b1135de15d8e411aee373c5608e1b28ba21d46c1c42707b92b0616082bd158130f615f82bd049a0acc15c826b04ea09e41c58ded187a4f34403930106ae04e47034c3d849a0acc135827504f237b415c805305820af401d80a9187a024cae795691b060e8c39b8e1b0c6e4f342b088050fe2074a6c1c24d056609e413a82b905760afc15e8665245a579c1ce81ad05b24b5c6038caf0a72360aaf3c2bd07520c846224c3d857e0af41f583f90c764f0444088f91879573e15d95cf01f619940d48d77112d573e12682bb00f248b41ed845b1b9e50a41ce816b035a4b5c23a8e378dce22a26e7ce372b9e373a6f6c24d29f20aec15f82c11b0239248f58253245a20146f688372bc3113ca8855cd822a48b2724ced101523922adcc0fb26f156b616082bd242239a2ab6c0fb02414d1608193449527010454941d5807a0752a5fc039297d21ce20b8872a86b127ca1a533782664cdaa5dc40929754f2602093c8aad30974af34a19859a2862ab3c4992ad91d5691395ac802315143aa400f8022003a885c41b2215530633b94c0a9c30c84a7053cb80824fa2030c06127954f0612e93c0a70b00fc9c2466586f21992a8dc0432acd53a60229568956f0d9cadc436d86da2ada2ccc5b70b314dc6212951a95d71b2c5755311885a53a2459c5b7116547f68fe83c0a56f1e6c0c9460981fe4ada2bdc6090af549663769258a4bb1b2492e4dbfab9a36fa758c3f90c7537de2fe8258810b4dc40fb40838106027c04e8e7a81073ac4041931104ba027c76380851bed4f362fe95e89bef57646fb53119d6200ec1d982c305824f34204809b013e57b411f93112b9a17f4af4880510121eec3e7804900fe4b740a395e12bdf04647175311857e0b0415e866d2a6e0acc15c871d04d60e2c129931106b157b604f8ec7010a576472c55dd93760f02a37c7cf0bfa55ba758d5dd049a027c758805928dd579e204824d0cee01142c081f727a607e40e281c70c6e1cdcaf580232bcd57ae1ed85b1280a17aaaf3d5e700ed577601d83b305860b0402587b90f761f1c402809f2bba097403f809b025a051caf0867705760afc1608d7b1c5e094ca85826b2729577604f803b07660b0c160804b0f7620143dc87ef279a1024aee55e9857e0b0412c55dd857e0b04af485f50c065774ae655e98cee0b0415e86392782)))) (q (q (ReplayFast.packedGroup 6 0x40ac0999088ad570c8418656a99d0a37fc9178dd49ca3394c7289426ad4f15a454956a5838a071c2d856a3815242b29e7c49f279d5a8602f842707aa5a7e9fb821728bd589e6f096872c4d5a762fb9474ad3702dc22c56998a86128c45a54e78672539ab4bc05301215a5632c865b0bd5587e20883b32c3d5a4e209840f22815a46a4f90f4ad1f3634419568d8bf247f2b45c2d501d152ce24f85fd29665452b3dc26b293d3a1ea1480531d0e3a148f596872cc601c48ac90f5043a59eab44c89b08615a1e8f5935700e15a161ee9302ad07093c1ee5681a2a644e42c89154acff1bb43748510acfb078c074567b8082228ab3cc26f2cef17f40e193a0aceb164455345a1884e0f5446585a102de05acb39d35723d601e286dc72921b5535e20894d6ace31e2c1444ca98b0e047ca1386811a3632a41ee81a9119559be07082dd2cdb1b4c270566b8d4a1d9ab34ca7314c211ec558566780fa0edc21393f7119605bc96b8211042e599692c83d8acc7014cb3080452c3201c41db84271dda232c119940302de1a2ab30c045023e37b2654ccf519520a5c613965f84160942b2ec377074d5716ae28832acb7112caecd5d9077d596642c9514acaf01140298e5f023208cc121961925ae232ab2ac3c1246e184ab29c447077d59461c790d4ac9f113c807564d8bee10643e2564b8bee106440f56498f560eaab23d1e92acd533e39494ceac8b0dec3b256439fea35d47d956418bf22a7ab1fc5a707b10b0e19c82c2ac7b5154357563b838e157aa9dc4472a7558e62fb86108eaf1d5c38d56378cb60f62446c885111a22cab1ac519086158ce3a187aeac63451c20e962f9aea4162af8d5f1222958b683f91b5093e0fa2b15c3b707b958a6a4f80052221589e0029018abef0474afb5473838a07eaa04c49f281251cab12d1bf222646742c391b90d0208842b485911ac22bcc6135623aa2a438aa61d4c30861588684c909f206a17dcb0fcd7510aa5452b0ed24b2a35583e291960eac3720ec28a8614ac3301cc9dd83dcac2f15b4549561586f20e92b09c56d0aca426ab08d5c7242d29be24f8a6e995332a414a8cf4ac1f1194b00560d81f605f2b05c56d2bdd58260e09492ac0f0b1416481faac0b103c208913aa1ef15b42b290f6ac0720fc5145601807e113c43055ff858a0b2434c86ab0b0a07ea9cbc043022a02d407346c1878e0f24000804f07820efc2cb86c108924e5aafec24304660c32afdc26b0b7d57a613281f882eb05d4af455f981f60c32afbc2d51a5157d608a80b5021516fe2fc93ac800b15942fc85bf000a47f2af9d30d0ccd57c690b856d2b5557be2fb91fcabdb126409e83e8abd357340be55e7abc257664dd9514ab5756ac41d45bfa43e4c24a4943bd8b7e0ef2ae7c3d9020e05f2a56c3db117252b41ea55cb90ae4d3641a95e082eb01140298175269952fe0228243297d4d369a6830cab5b0a044694eed884e3bb2ad5c51523f1568e2fc81d10fea184aaaac26f0c95533e2fb94ceaa9b00340645523850205dc8ee549f8bf2527aa61d50910a907fe11a81fea93f527ca37459f8b3e48faa5fc2d503e9527e98493aca8e7057c27dc49f09f551be2b6860ea8bf232cad593f6a8a7113c7ef544f889e4072a06c141028e3f32a01c07d00a60114973409784f2025c1bc82b483e707cca2953f383ee4a1415c53d98032500a9d5c2c5059207f29bbc23d05aa07da980c07d076e017c46593f7080e48a428483d8a57342542b490cea40740642b48fdea1cb00ec09d90e52393486c03f511d80b6527a872c49921b704ec26050c9a09a15a483d4efba22a15a48dd4ef9a21a37148d64ef387de100431d4eed8dd61bb402f83d88473097433b85810482096c0fb82c504713b9620486372aaa18f2771c14d028e3f3a76ec43908b13b5e2098ed18a7210c2763c1471d87113c75ec07f1d634ad41df4eab807604e419c946f00fd3a0e13c816f012139ee03680789cdf4fdc13c82752a9a109c02f806d07b60f541e980790dd6474435691ea9cd344742b491c884734f6c11c827504f21a2c125c39d04960ae211cd22b012e0acc02d816f0471397e08c922c9cb34f9c95a93889c9f104c20790c89c93147429990e49c8343a484f8e1b8ad2385e0e18a929c0f01b49fb827904ea232c21383b700a601f402195cd245a4b9c08e947b09d62b9e37583d880db4fdc13c88cb084e53e4029824d04922b9c03683d507a61a8408391e095cf092412693f704f209d44658427076e53e4029807d25ce195c27583d90dd616345734dfd80a6010c6f9c3dd00e9372684b90db1b8b070ca274db5881250326d6c3eb1d61367620984309b3346ec83d85fd28e936362088d75893e1f123dcc4970bfa517a174c6772a9d0b9e24c849720f10b8e215805329410b0e24f815f02510b06029804324050aee08080fb1a51020e295853d238d014604182bb1b5a02ac04182bb00a2367412e8d9905d20b9c15f82c100760b0c03f87cf0fe620241718253279a1fdc4068272858704e46c642bb857602ac70d8dc485770144161803b07660aec73d825d1cb2381c09c807f297e1f3c024880925664f3476842bb85860afc160803b076636d415d807f0f9e1f1c40491e90f72096412993cd00920f9c135812b245610b470b42bb825a051c09c8dfd057637246ba93749b6b) (q (ReplayFast.packedGroup 6 0x1f2c41b93909ff3375c7924e8b85aa4e8a744c21d03a1394601d8f231baf0ce409c911f1cc931c610a821095ef017c1e94ad5807613742718447025a3af24ddc44b1f9d191e37086e30c8d0a6656a829913763fe4af0883d0fa200ec03f813320c126ee57b8ad5053231c487c8e891d1626ec2169311012a1a2c17b8e5f043a386cb5649bb95ee2b5414c8c7121f2452c8b38053260650a48ad85231bae0f6c8b093cb137636726ebcad505322bdc8a5942922b6397c029930322ce104c63890f91d123a2c1d983dd0476093c96b809104d6418424f967698e32bdc14c8ad5229650a4b31961922b6043408b8ff90a465804b338465227d2bde14c8ad52d46452a56ac29915ee2b5463895fb0076014ca148dd7085a48ac13596911ca2578441d883d10121f4403f81330b7e4122728c3b31fb23ecc90b85f92d1d375e01d8ec71fb2582c7fd4c7198e22b5414c8dd71ca23a1e465816b2ccd375e04a9311085a0114a14966325e6045c0ac8e872d525b3c700922f1bad394657b82992d262b54638803b285243dc41e88370fa2216403f81471ca143de2fc83b32bc23944b2188549ca354547fa4c7185322bdc56a803b01523f1caf0883d0fa201fc099903695ab0a6457b95e92bf600ec03e8053008650a498181191cbe39441db8eed11964fdc1ed92e70416161c87b92d707820c8c198883d0fa201fc09680e524b2098c56a8c711909394614c8af72bd257ec72f821d0232014c981942900760f742f0824f0bd245042168e5125e615b4131816b15aa321423a8c71890631c28a0d4292c0a587c87d915d2282485cb0b84652b89587ea1485f72bde15b487a961f209157ee029803b0152423c2b6921710762024af795fb215d57a6b0c95e8aa7700ec1e095570ac254eaaf4caf70152014c14c803b0bf24d8485582472c4a20ec41b880910b20a642fc804715ee00ec8fe95150ac242a4af4842b03825b4c91556258532011c01d83c10ac257a40e0903702725b5ab0cc1192cc52bde57b829921e2014c1d99217107620cc40495fb229a17dcb0c90a5285258c2b0cd0f128db00eca0ed217107a1f440a0807e95ef0a6457b933b9fe232a601d8ec695ef0a6473f8e7d2cae4294022803b15ee195c1ed9059229204bca364af7853239fc73e9657214a011402991372c322bdc8a3852708ca21cc82c4af7822a047414c8e7f1cfa595c852804500a600ec215809302ee0c34afe9059038a04bcaf4807f0ac2507227dc13900fd0a6699d80ab28520a647668ecf2366031c88996b50b0e46e42b4822127965b0441d8833237e589434087bf10a2107446585c319522bdc0ac848b090613ec83e56b581564cec14c8ecf1d9a50a4b5a91bf085a509c979824f02b2397cb6156b5853202ac99d80c7285246cc20e9113076641f4b14c49f2cf15876afa843988de1a5c21c961c818f50a48d98ecf1d9a00ecb3196cf2cae043408b91bf2036599c20e844f2bc24674419883908ca20fc3a283c9000e051c0635627826651d473255f1a03241ec91791b085334cec02980ab053257c4216922b04d6589c01d83c1107620f440487d100fe58a40a396b6ac530a6401d83c11076202499d8053015657c4216922b04d64bccb1393112d6a1674b1456b59cbe014c981816b07ba16fcb5a55f1ac4e00ec1e0883b0a2a50f4af8562780a600ec02296630232045c1e096db107a10b404a93110fa248ac03f826b2c4e04cc7048e0d2d9d5b6e01d83c1107620f428a87d1287a01fc0a3901c853315b499d942901565b6cb5c8e5b1cba443c14c842d284e4bcc12781591cbe41349178fde853315b4b5c803b0532514c7ef9557107a1f44408c14700fd0a66a14910f1cba396c029803b0766397c08c821d049e08ec96b80912d3a09ac3e38811053201fc1c5812d036d5b6e2b2933b00a602ac01d80452cc6046408b96db085a0254988922b04d6589caf0883d0fa201fc099907b1c123834b4356279bbe589ab33c0532cc20114a1483b71dda500cb3356db8aca158401d96df2aae20f43e8807f2676598c08c80ab028e4064b6d901cadbf4cecb3181190aca1584055844f289e4064b6dc24701564cecb318119008a09940fc81c12b573aac7dc533b81564cecb6d80a721a24254ad59216adb74cec05580a72db343442b69094a67702acb6d933b2db2029c01d95ef21a55b66055933b0aca029c86782470ac20114b6c56db80a602ac01d842d26765b6c0538e311c6a5b7c8678247078220f404a809324561f44140807f02ea5032b6fc03b2dbb17e49b056dba67610b40228053015615842b280a71c6238d486782472daa57a40e2809324560a040ba56d9807657a40e0903d26865b5e19c807f23e2540ab6ac03b1f9a578441e87d1281a01fa99dc0ab26754c36200844526195b4e1359492a597148496556d18672447a97cc54325f15b3e0299661284d5b3609c9058abf710b4afd922aad97405ca3a8fb8ad9302d40be56c7829e1382b62c1490e424b926bac4171ae95b0e8d9901b245e41f2b60cecf1d9a014ca139661222652360e1948cad7f014c8f6569da22a5a7482656bd8776071c01956bb858a03aab5cc56d0aca4442b5bc5bf1fbd5ad672d8e5d26ad17ee2fd849d0f895ace2dd8ba4ad63085c2d7547fa8fe03aab57c00707955ab6744935722c14226367858aa057) (ReplayFast.packedGroup 6 0xf5e02c83d6811300ecb6e96a91d16022401d96f92def32a4b7b56f99f523c442fc9486adef027c80c56efa87e11b41ec56a9adde3a2c04496a900765b74b7d872300765be401d8047047e4da422383bf2dee20eab7dc09f23795be60969590adef145492256a980765b7474580891f5217e401d96a91e4d5bd696992dca047053481156f1828e40ba816c14720595bbe745803b2d1a5bae2b6856500155b8e0ac8124a6c7046402181bf073a0a9c9b19416adbf183c1f08430ad5b00b400d80ecabf7010cb754ec7828e05348134e8b9d163b1c044803b2bf65ab404f91172c16470ab56c6712bf63a2c76380890c1a5b8cb5696deadc7027cb29cca9203d57eeafd8ec7013e3a2c126803b0e46534408c804300e2008402a96c12a76586c8ad910cabf719c47638e8b0112183412695fb2d5a5b8aafdc09f29a31c8c01d8ca91fbe15b4aaf544980760ecc2fb861125ca227409688372ca65342745cec71d16027c33880892892470c01d82712de951267638e8b289200ec04f86712a76456c13895faaa7745048d6544984820114838803b1d8e3a2c33887232dde053c08c936900f601c422385d9003e009400a83bf055620ec92185150a86131c2688611085e5122745c2411d8e0224b71953b048200ecb788e8b072e0adc135809f2deb375c84056f1813e5bc4b7756f38bee521ab78c723008a00ec0a79369088e0efc41d883d0a2a1f4403f81392c7241fab77c03b013e1c8cb77883b107a14543e8807f028e58e480e56ef8076027c1df95e1289e17dcb76d6a91f715ba6a0281faaa77090401d809f008a4db4a9d883d0fa201fc096814702723ee408c8071004234a416282d51c1a4e8aa9dd53b048200ec04f8723008a5b8c1df95e1088e5ba4b75c14f26d15ba6120803b1e435b9c7908fb8adcf04e47dc553b84824db4745c03b1d1620f43e8807f013e04e48404e8b8482011401d83c12bc2158412d809f1db2407c08c8e8b2a755b8e01d96df013e1c8c87b96e2adcb04e483b56e3807641dcb70c1391e415b7e01d90f7013e46bab0dc56d2c36485aa43c723028e4b92790c07f0f9e20a46eb833904d6521c1ad4ec781123c8476396df007620f43e8807f107614540a38f031e2e15b43918614adbf485caf08f029d8f3c841268089008a41c401d8ec71e2e3c2c78487230a72103c2188ff990ae23ac9224f218086093408c807100aa00847908ff92d83053c072941705e60c840df81b70a86060ab56c043023209340388021029e505c133824a9ff33c8401d96d3077e485c2258f4c9e43010c126811900e2009400f802120e201ec044803b1e4219c42ec801505563fe40a7924301ce14642a184c709a2111c217884f077e101c41b85f510b210c4b564ff980763fe4b6983be9ff300ec22596c11e4a17e4b544f218086093408c8071004241c4044803b1ff2053c0738447077e20f441b87d110b201fc09c8f2d1e463c84b6dc5392daf103c21848e991d210c27fcc03b1ff25b4e41e87d100fe5b0e09c814d1e493fe608c824d00760f04a9d8561058a096c9698ff8ad83112c7cd56b78e465952b5ac26705655ab60448f9100763c8cb54c72302724b92b51c83710b23b5ab49ced72d23215c475968f8e4658e28b3c7232489378637386e90f69314e97391ea811302243398c5322ce3782b21d63100f1459e01d96dd013e46ec01d809f0746456c8d4854724863b1c80c4de19bc20222744c5652bdd378601d96dd0ce6314c01d8fa722b6314c1d18f950a8e490c788814718a60e8c7ca854724863c44309c03b1d850226629964322ce18342c3803b0766027cb5c83c11bc215142a38e89107620242fc86130112107c2df910e9d1300ec1e08833107e44348d3910b232e0164744845b202a113c69b4e8980760f0441d87f30232010c74480709bc300ecb5c83c1107a1f4403f812d074658940df81bb02323784b478e592c3f04ec7dc4de180765ae41e0883d0fa201fc096860d2c3e1cd457781470f6a377c6f08387119a4e7ab47c03b078220f43e8807f025a06fc08c9657a02a04cc83b5167ac86459ab27c1471e15459e01d860d18a6037c1e0883b10121fccaf796dd1ea2459c7d3564398a60e8c01d823f056e09acb21809f2c9e0e8c11f82b704d600ec6eb907aac9f1594b275643874608fc15b826b0076590cb27c3c1107620f440487d100fe17e412b834d2ca9590e1d1823f056e09ac629803b0aca375c793563180b20f72b12d625037d4e1e13b938686b300ec1ac83c0ac3f587c270562581f606eab0fd58b0f6d585e3068266ac1346b472c901cac03103ca49c52f2b8e576a629cc53074619ec126860d273d184e41d8833107a14543e287d10c2612d403f51678bf24eb40e8826b043a4e2a629d60122ce0e8c33d939504d6090402290710a8e490c629809f0076375ca49807f2a33051c7dc5493808a00ec3e787c70f9620243e9883729260efc1e081c12c9e15840fd951928e205649cc5601a2ce19ec1d1939504d64504afdc09f0076375c83b507187b641c2af4c5612b8b58240fd555f8bf259528b3d1670a8e090433d83a300760adc1358ec724864e466eb8efea48704649215311a3d64e8a8b3c67b07463fe68a08ff8a2b70534aaf5141807643da89fc3bf06b320f43e883589ff300ec9ca826b1ff143de0a6906180fe))) (q (ReplayFast.packedGroup 6 0x40f2250c24d20e11126054872701120ecc36094f928c6381c08e8e4f0892393472582e321c60fa482344498e4e1b0412687d7008a00ecaf785612c0e00ecaf785630ad6456c04494f91c0e393ca31811d00a601f41d984a10862545428c884b08920efc41d8833107a145440495090fa258e424a807f0e3a0d3456a868f1bee0fb40e080ce88930224a31811d0076456c42585190bee53e47038e4f0766111c224868f00fe4b943e787c70e3e22ac404883f2a12191c9e6882a8d1f022409681390d1d212e71d82e325c11a3e9be8df510e9128601d95ef0ac615ac8ad85f7011253e47038e4f0766215c42e88550f9223ac40188352c9622ac41f807f2c720efc21b864702720d3438f93cd1bee1a3c0048a2909411f5e04494f91c0e393ca31811d076638ac71682e3218a0fa481d46c18112027c01d86c1077e20f43e887d68d83022404f884b0b3a3cd4338840f1c3a215c4208d951b22190412685b300763b8403f87cb106e0f042b18e2f0e3e10c423c86c09c5f00ecb708f189097022404f8f41049a1c9c02290711c9e3cd470e88570862210401d95ef22b6158c2b585f71b2a36441d995151c5e01fc97287c70f961c7cb268837077e1124415d48310560024755884a9c5f02247704e1d80761f243ebcee100fd1c9e01d87d7283a1c9c70e8ca91fbd387605487d78e4e51b4a7c808900761f5c90b856d107a57bc3e888111fad1f5e39380892d551c9ea3694f9049a00ec1d9922d023a1c9c054814100fe1f1c3e58837242e397472d82e32d3a443a393d22d023a381ca7c80810112183401d83b3051e387486990952db238c471a8e331c5e430c2fb921705c61064b2a80af1066433438f87270fae20fcb26846509360f1c2c9882a9c3b48b408e94f9011200ec70e92170ada20dcaf788591c9a392c17196229c3b022470394f91c9e0ecc70e8e1f05c65882a36d67b28da583cb3dd67b011200ecb5d92172dcb20f43e8934300fd5aeeb3d8089212959ee054967aac3309dcb0c568785965aeab3dc24d01121834b43809f1e5e099c338967b05653a268678e8921a55aae7e2803b2bc220f43e8807f026640d2b48c6eb0dce17c2b46c03b013e5b7479e56878076027c797960b1e8137f67038dfcacc70b1416481f4ac670874ae6561984f60c32b07c09b01523d2aae5c09f1e5d56e6adc8092aa4f3b8ca9354d1a64e17ac6b483bb298b156c2035327833a1bf436584e4a247011cb03802300b64c9a84bce59212d448644b82b69dc304e478c4edf858a5aaa75dc83728153ae641f87c69c3323443a64df180ba167a259c3392a060034092448d8f365012044c08900a6123425993f71be237be11f80451be512ce24680891bde0224a7c848d04d600ec2598ee1078220ec40496dd1dbd37c604494f9091a00ec2598eb8891b02240298e83091a093472f8e19265602441fa8ef11d765afc9dd940303524e542e7923f23d632a46f84ef1874619ec9ca4ebb891a02241268e5f2852448a70cc24d0112014c74194f92852183413a8ebb1de25afc9dd8e1907463bf49f18547224206ac8f592f307ea500a890c6910d361ba4b194efd808a1b9c2ee960723d5386675d80891de2014c9dd848d04ea09ac01d8dd71c3209340298e8329f247ac8908efd0ac257ba778c089091a3aec1268e5f2852183489183a3273d3aee0448275049a397c73780531d0650a4246867b22465afc9dd80452cc2176408681172c0e0c3476d8ef11d76583c6f85123807617e48fe856d222e448caf38feaa8930534b7253aba7c6539457686930ecd4d866eb8e0ca33f1ee4732c14d1cc944966eb8e08a0270ccc9a34fe390023712777c49f2b853b7e2df9124903f014c74194f9084e3bb49fb8e7b07aa09d435091ea891b12343b480890c1a207ca7c867d1dbe0f74a2e85871dc2346a76fc08929f2123401d88cb02d6599c75ccee12d190fa624f813907d1207e2468089103e37bea2e966307ba045cb33481f891a12ce2fb803b2bde4d84b7e448d891a0224a1494f91cde093472f884f1cb212cc80e9601202512ce390803b076617dcb1c92e5113222743e2883709660efa246c08929f200ecb46848d0482022401d856100a650a4a2e8e6f2cc658640228e83109e043408b96072242173c40f937b2d0e37bc75c8eef089e119443085391da9207e044848d2c32598c01d85f7103e02242468241008a581c8908fe31dbd44860298e8304b647ac13a93950352024276fc48d0112014c741945d285209042e791212656024491f83eb07ee06ac0d18edf298a5122890c0531d06011414f827503ee4eac8f5869128e13f8eb4882ea903f521cb76448d811253e404494291cde093472f884f103e3f8c2b69217107620dc28a88592242485c41b88591072219441988510ada00ecb0d91fd05d60f9c8cf944f08ca1494246876b09f144868da8fe98a725b7a7f1d11522423fa4ae582ea903f0224a14884f007657bc2b68fe3103e0baca68481f8e9200ecaf7856d0bee02241d9885710ba21543e488eb106a207c455947500fe58e41df84950c9604b438e844704d64cac1f584e5209d3f8e8878fe3270b572c76b52b5a7124ad49c24ee18ada15948924edf9dc23b7c8f55701916207eab7fc13920f55bf62b6800aadf7162c2f756f98dae51c2b54d21909853a2e120804520e1) (q (ReplayFast.packedGroup 6 0x1a3a3e9c7d3013e026c8a090ca9ea3093402190708fa7093433b825b013e0934021811900e219dc01d868f1bae09ac9ca92d322823afa347d14120ed022e1e584d100761a3c2b085790afe0f04419883d0fa61f4403f809f025a4d0cab4824d008619dc08c95fb00e21154010801f004a01240729417058a0be41ce8db5272a06dc206808a8d1f13449b18677081209341e5803b013e026c81e868f1bae09c438e94cd21a53b8633b86370c724f5415c82b30c0a0d946b485ea9c3b0bcc1464db78d8e1cfa347c03b0d1d0f2e26883cb1dc23e54021803b1f1602a479e8119029a01fc3e787c70f961f243f991e9106e215c1df84471e4e38746db821d047e3d44058d567038602c4a3f4db79b7236dc01d807125a63e7c15b4e1d9c3a19e42998fa89dc313441e58f8b1dc236e46db8043007604640a78e51036e38b49218159047e09242a194171f3a02c47938139093e4aea770c0a91e790f2e77083cb1efa3eae8a08f869efb02a478cd1411e71382e021939701da0b2c18643cb9dc200ec1e585611c160f021e5cee10076382c1df844708960f2c7c34e0b80765b4a1e5c24d0cee096c021811900e20124770907100764da4a4e9687025a382c03f825d0f8e1f2cad2883f106e17ac1df858f08963df420783ca9dc30934ab4867700764e9478c8561078220f43e8807f1dc2050479b4ee181523b8278cc40900763c6479b8f23261e5b847d58f8e9e3300ec0548f2f1e32070cb708eab0e3a53347a053cd86120a329d2d569049a010c08c807100420154b605363829e010c08c824d00e2008407282c52bf6115422b84092ad219dc12d8e0b28364d8c2698634a61f02a4902cf4b23933c8c8b3c1c31d55438e251814f2ba5431601d8faf829a4724392930e82bf057c7914fab8c064f927d2c7491a8d3e7e1358dd69b7b100427244d189a20b0c6de809f2371394608c96f52a15392e1ba82b69b7b093402182c300763e7c728809b1b7a0efc419809f107e41c47668ecf21a2467408c95b1029e442c9698e4a9f3f0b0c01d8f9f077e20f404f87d1235601fc09d907c9f3f0b0c225809f235539461268043058600ec04d8dbd077e20cc04f883f20e23b3476790d1233a04640a7910b2a16392e0df8543236536f612684472bf60b0c72544d185863e947c682c31ca209346de8dbb007602a479f95b11d1601249698f8122823e5cafd92430a86131c26884d31f3d394601d8e51077e20f441b87d110b201fc09682c31b7a36ec7c68fab01523cfc08c950b2c6a06fa7cfd2212c063e7a728c447049a010c1618f8d01523cfc9b4844b1ca13eae209840f1f5616747c04e898e4a1312728c14f1f2d392e04f90d09c6734b43eb4e2f87b60f4a716c119008601e4b1880709c5704549d14e1d8cda10c42098fa69c1701c496982b89b2b1a7c22c4d918cee4f6a393c421093e059ca7d42c38586022401d872729f23644744814100fe1f2c41b83c10aca5ae411f8dfd195240626c8c0a900765b7439394f90586022401d90e92bde584c11f8dfd117f32a47e94727858600ec39388bf028201fc3e588370782159404d8f8a917f02a4393c2c3011200ec39390cf0aca5b941e0482b808601d4a2380788e4f0b0c044968c8c8f4cb403f4449acc60acc15c8377112e550a161c2c3011211240298647281a3654360cca91f71191e0548ca901120b0c029926d1b2a3eba224c4490c8e026c04482c32da9191e161856b99523c2a224c0a90d8110de04f8f4085871c9c022824d0076112432382c329f2014ca31811d028201fc3e787cb0f9a145441b921907821584b0384372a765a3c6ca856b04b60b8c83b955b20f115ae33d915b235d10de3938045049a00ec32384490586014c0a0807f0f9620dc1e085612c0e0efc2b1856b10c61f1c3e788090a2a518c08e810d2b9a381ca7c83b31056364412d887505c6103423a962d279a5a3cb2684371b2a382c83c852708ca17ec2488885184222fc4e64d95807601fc3e391e90f9e20246eb93a50965364639384490586011401d8647028201fc3e58837049a0f042b0960710561f3c28a87c729f219ec6c8916723853646a31811d01120ecc2fb968f2c9a184476d84950e3a21d417183eb0aa22b52415d463023a381c1d98eb510ea0b8c206919907d241d2161c64708920b0c04d8d908587191c04d824d105619c432384491e4600ec0a0807f0f8e47a43e7880909660b0cb7081591f121c8c4188f909b2300ec0a0807f0f9620dcaed8f869097501437e86c903f520ae32384491056026c7c7482b8c8e026c2248647049a1c9c02290710076050403f87cb106e0f042b0882b08321f3c28a968f2c0e0efc3e3883f1b623e4433d8e5104d60adc1cc839f26d64e8c03a8115112e071491f81fb0b1e174c16b8ac5078e11ec5d8482b81363dea323c4490e4e02241d9864729f2518c703811d1c6238d486190d305c6106486683e920791f5e1869619056e1c7e1bd86628c8f11243238727007617e438f856123f91c7e0448e351c62093433880450e3e045408e87d72c3247cc90285f3056e015c0fd889728091c7e0448e351c62011401d80710046015c02a81fb05aa586438f47d7811238d47188671049a00ec08a811d00ce58642cf871f856e225c86a87230d1f5b8481e464788920224869808908923cdc01d82711bae) (ReplayFast.packedGroup 6 0x48ac215840d27ee0b04a2e83b329f20d8c10e8af31c8237ac45f8043020a11d40be83871a22386c84994312131344686390df2136127c23285fd03864e8468586451a2122fe45f8e1b2d5522fe86f8eef1fa50d8e1b1805301224fdc16094f91bfa01e407d8f1302420bd419583330b5e0abc3128c13117d1876029922b085602449fb82c128ba53e430e8e17043a2bcc6cc8043020a11d47109111222a4424a18910e9c43386c8cd91b108ca070c293887321922a4a70bc053245610ac160945d29f237f46548b688c3b433c8699095218643349e58465106620fca10436380a648ac21593f705825174161803b29f2385c1b1913f1bfa087405491bf222646748dc861d22265a9c8dc4e17a1ce434484e90eb21c2148cae44deba086386c81a4d9999fe36647ef92031c2d366601d83b3027e01fc3e387cb106e0f0477d85fd1b324f2c8879627219136666cc91b099ff425495c8e1696d30ecc80c8fdf203a4f2c2fe96cb10652cfe39b8ad48c3b00249e44363807604fc03f87cb106e02a488993cb23710b06a2e82c30076014ca7c82c1049a01e430e94291d0639bc08f8117109e0d8c13a8fe70ece2cfc33b9691268e47ac34c86ab0dfa35a41d185ed0572158431783c10f6620dc28c854710b210c47904b3f822e11d481d91eb0d5a1a646f58eb71dd61174227846519fd0d8e30e94291cde093403c811708ea014c7418185058216cc16194f901223bc40d481ab03461d949ca867706c6406c8189011205240cc23285231f490d8e01d83b321ee2dcc0998b1716ea2da429c8363167d2dce845938521192bde5b98b7d08fe2dd230ec24d00f20b04a2e82c3007653e48d5826b04ea48e430e8af71c4202a47bed40d1fbe418480e4e21807604fc03f87cf0f96202441b83bf01523df257bc6772d2209d421393470dde10ac135810d1c423f347eb8fcb1f8a3f446e284650a46201443184908c3b093433b969100a601d400e8079058253e403e809301f618740908af72025388672c86772d2209d4135803b07d60fe42139347066620443e787cb101220dc6e483c1286e388291cd2391d873b0c054901a9d8700ec09f8ec2a47342747ea90eb23833714400c8012bc146ae12680790582517402980911e2603ec33b812106563e5289fd01b01523f5287bd1bf236641f4871c5fd2c4d418603f91f11b8940ee37386eb0d221a74b7d40838a6a020a812c537234d3ede812813f025e3eda812d03b02663f2a7f3c69b24a53ea66038c3e9f2f0d4459e4f9584ce0aba63dd23918f5187607d867702420cac19982b90be618743188407087e14242384f1380a63c4a7bed44f1b8a514a790cebf256a377a789c091056e03ec788c32b02413b960a681411e71362e22a80b701cd2b6603f8dd706721f3c3e38087101247a4092c1250252003412cc3e704b118066548fe689a3134400382c3013e180456c4d89810e4e32300c2c30076361c300935320c246aa300cecf1d9a16cc0a78e2d1ca208fc9218587222615a4300813920f9361e654901a997704e40a0904489a30b0c01d8cbb0f9620dc1df84d108963e5a268c2c3000e16cc01d8cbb0f9620dc1e080df047e0efc2238f8d01523cfcafd84d0997701fc09c8f28982308c49ec4b87888e438a5a7c44f08964092249c53909251a3e29884928c8f2c645c385b91715170e10e85c2846308f4118830c8c0316cc2a3865123821bc45d345ff80fe022e8f89392800f17fc003808b2ded17fe003808b19523c42129c3c1077e15842238ee480a3027c04d8fcc800f001c0458051195200ec04f901504a644fa168c25d1c39094e225901480a332a434784092ad2001c1268677011600ec04f8fdf2dce01fc3e787cb101220dc9c983c1203a158430186350e3a3c82003c08b000e0142095c2cf169d014601d80512bc220f43e8864680a300ec786844b265a3af2003c08b0d1e00ec0038561078220f43e8883b10121fcc408857f0af215842049569049a19dc028803b051e361c6c48d8b1e064d6403f812d03a2070c0e9834906220b4412c82530bfe18041358203056608b431787f709ca1f0c219845c800f001c6548f0b01523c02003cca90cee093401d8f0b1efa3c3c2918007025606cc9ca826b272104ae2a38f170cee3c2c204803b025618d4200860309ca3c5422395011dad04ae33b8cba800f19dc12695691efa3c3c781803b18220f6c7848f13025a01fc77f87c70672127c8f4883f0256001c5144f13881252e465dc03b1e2530462f98c111a2656940e68cba9efb102401d84a30a862b54789c71d2dc23bfa108c211042a0c3270ec677048216049f982e898db0bd470e4ad9813e026c868468f81161a3c65482c3013e406a347c2c309a332a478943cb829a4092045c3cb01161f4c01d84d10796022c3478561078220ec3f98e2d043a08fc0e8800a8d1f1a3c3e9c09f0fa51a3e347803b013e43dc8d4468f8d1e00ec56c8447077e20f404f87d109f641ea56cc14f08120464afd80e9047e092492587fb296e50ea347c66d0cf2027c34787d38136433a347c09f0d1e46a401d844b077e20f43e8807f027641ea347c1191d963b248de91bb029e38b472882490552490c0db87010a863d4c8d8874915b2324c62f8779091232542698c6c811713441e5803b01161f4c2b083c1107a1f4403f809f0272))))) (q (q (q (ReplayFast.packedGroup 6 0x103640e87fb0c6d0f8e1b183e304ba1f9420688bf84ba0114b31946304f209d46fe95cd023a160433b825b06191036771815708b610323f2c3e32ad237f4204825d28c60d8c13c810500fa1f94215911d09461504aa182b9103f0f7409083b7064a101c30b81f68fcb0f8cab4946306c609e408284cb87ba5834465440d93762cca1f1c40d00a610ac049836304ea09ac082803b29f201f42658dfd07c6054440f840909460efc22384df0a060f741ec83b7298a16aa265c40d085644741b1827904d653e426583e316d232eca3d44cb8cee04141ed840d08560d8c13c94f900fa132c916854114de5484a7c827904ea10ac88e807d099648b408e8fe70a821d8425187e518aa563c28647e5a45a047433b94f900fa146445f87e494df10ac88e8e311c6a51ea3f2d4f91c9e1f9245fc4090c5e1364a6847e58086102433b8053012609e401d807d2b8e0f042b0825b0c6a529c1ff92e68a83128c2048541167d132e25184090cee09ac01d8151103e0f041df8561088e096c77084df09ca150430f87310e72534420382f1250d103602994f9020a0d8c13c840d1bfa360c049826b07c601f41ee8bc1076e132c3f282a50cf2154445f93b702fa054417b82d9187d22fe20484070c322b523f2d4f904d6014c04983e3081209e413a87e5299605f4914810707b11f961db8053012653e403e84070c0a16acae744cb820a0f740298093081253e41b1826b117e09e413a807d053e29bc200817d05ee0bfc08387e5245218d42649437099603ec4544a6f876e102401d840718aa181430f85190b560f6408393d709ca04b403f87cb0f9220dc42b93cb1b3a427a45fc8bf219d10361b1840d2b9a48b408e827904ea010c02994f914dd32ee8a08e3a96d3450471c4a6f80fa05f404983f525ce0c3470f8e4d22ce37d24ddc44f1375103633b810507b60d8c13c826b0076014ca7c83e3081a10240498b691dc20ae42b083c1106620f43e8807f14de4d049524a6f88121cdc31d85f514dd2da6029840d01260d8c13c960d06c6014c206809329f209ac1f181050cee0f6c13c807d00e200745b4855118aa1004252817d02a211bc17b8cbb099650dc4544cbb881218d4270857f08b9315620484070c3e2b525b4c29d00a6024ca7c826b07c6102433b873716d21004253863529aa17743d74b69a9f209ac1f18737003a102401d807d080e48842fa8a6f00fe1f2c41b83bf088e05442724a6fa446051c9d68fc4881b53e41b1826b04f20414537826b081a0f8e01d8ee307c601fc3e787cb101220dc6e493e718a929be01d8d910ac2207c1e0440d8cee09ac01d829d081a15440a8937d088e0efc40fc83b107a20243e8807f028e31547e2440d87f20fdc1f5881f0e6e18d4272857f0bba1174b3587ae86c70d8c029922b08564fdc16194f9081a02a48ce91b30a4e1194439907c881b10ac20683b321d6438465d904514de0034755436380a60d8c91583f907d64fdc08293c107b90d8e9fb810515a60d8c02980911bfa48b408e8b6904ce0acc157867b25492da6029922b085637f4ae680910cee0adc57bc37902f90d8e9fb810506c62b4e12683dc86c74fdc082836307b90f8e84b8fc486c74fdc029922b08560d8c048803b0cee3c4c15b83e315a60bdc1cf832d08ea1544054940d00fe1f2c41b83bf088e22a2569c37908560fe41f5803b075205f40a0810700fe1f2c41b83c1077e1584223863506ca1e8c45443e380a60244915842b0cee0adc1598f1307c64fdca7c8ad305ee0e7c196855115ee17ac2d886a90d2a11746244af787ee0fac01d85610c5e0f0456a952695a70de421583f907d600ec1d4817d020e2b4c31a8561078220f43e8807f028e49b2569c3650e6e1e8c22d88a8903f0fe41f5803b025a055c03f87370f963aec31a43e386f20c1c0be4363858632a489f42c189b20552082c2c1020a0d8c68894f9043a014c981942928ba00ec1d9881f15a637441f14ad380760ecc70d8dd31cda37ec8718e62903f50a4a7c8d991bce0f8a1b1c2c1020a207c02993031d06517401d83b329f201e456982750b5e0d8c0298e8304ea50a4a7c8d991bd12b4e08294290582207c03c811708ea014c03a801b023e4c0c741945d29f248ac04883eb07ee06a40d581a3056e2bdc5b4821b06c72b4c8f586990d562bbc1b14b69aaee16a4354869515de0b7c22e84df16d2342472c8cbd1a0239a2684cd090ad23f74b008fe09a133424689847f1a39340601d83b31cb232f42b4911921c6413a65eccbd16ee030c6804b6980760ecc5b496091cb217f483b9627234d2bde08b847500760ecc6cc8af71bd347ac6f3cee91c2a3bdc8718de895ef0b0c10d85a90d521a54577845d15ee137c81586792dfe408c81693852de1374670d8dd11cd639848718df89b33384c6f38ef521c63b9a569c6910d3a1b9c1b14105820a2b4c688c2a30536319267fc11500e52b4e5698105058237f4054826b28ba53e45e096ab04d600ec9e5883b107a20243e8807f028e31566e28fd6978343a484d91c11fa52b4e082826b0582517401d805329f201f4688821d05360a8467f899d18aa063c0cc819517822b4c03f80690f9e4b9c96c88091cba371476a4d11a9f25174160810504d637f4609c03b19523df245fd0d3212a18767f193ca86c7162460941058c3a02a4029809102b2) (q (ReplayFast.packedGroup 6 0x4fdc1359060997b01b485a900100f6314c8b58cbd00da014c915842b22ea04fc036917700fe1f1c41f9432997b01b48bb916b0b2210641358cbb8bfa55e46e2484390865962640c0a92171306605490ba937726440e689a690bf05447d447ed8826215c45284311dae4d9c28c853b0e8e1ed486042e181fe11d20d0d06d1b8a04cc6bf41119b8a217ca8a407b822201ec306806d18a6068403687ed28520b84b49900c85c35bcc170918a8fdb4004b79917c834309341d1867b273d04460368c53034243fc08890008b2b070c6fb411180da42d4088813f00fe1f2c3ed806d059e031405990688343068403d43358aa235620d0c06d01523f24306806d18a602a4b798147218219ec0a88267167101ee0368c53034250a403d900922f2461c170c147058301fc3e488572a2901eea14806d00f643fc800917520d2033e0e185fd028e127c19c957125ed01ee029806d0cee53e4a148e6f109e3a0c629824d00f609ac13a91eb00e2033c1708335028e01fc3e788091bae371482540cf80a63a0c13a91eb04d601b462994f90d164b5c18683f9058226eca86856108c6033c19a407b8cee093415b839d00f5033e0a3807f0f9e1f1c404883f0fda0f2400489bf1bae412a03dc2d90cee014c126806d2456024406782b71de20fac1fc92d700f601c40d2801b0436172431a871d0b2a5b847da4595828e01fc5a987c9059e215c76b9106834301b40d0859522f10686126867700a630640388f1304d601b462981a101523f248488c558bfa051c6bf93ac983301b46298c1903411fb66e290fc834319dc029824d00da42d487f9001027e044403f87cf0f9a20243f68dc504d648ac04882b7085605641c581a122e9306633b806d18a6093460c82f705ea02a47e49091028e01fc3e787c91012215c6e28ed704d644848604c53807200dc7ed4c19806a0b8c0368c19015242e47e490b3207217f41da96269833232c1ed956d1cf526fe0a382cf137e01fa609c59115292f8e11f946328ba014c9bd82750b9e033a5e0c42b22392dce020960a85c30e8c1704b6988ca1d246a74b4f87760fb41ff863b1b9e18e259fc0452cc52b4e2b494a494df0104a458dc4917f1194a0443c3906e0f0a3f2c2cf03a5032e168825d28ba0f7406593f68c03532403c43cb80a609e40488379056d04166408be30b723212063c13b10dd023e39887390c3e4b22036c06d011e397c7038ad30209023e161808f018e0f2c01d807f169e3ac21e5c1470795031e04782c329f22cfc161808f00da18040829463022e599c1ee80c70076014ca7c87e5117e29bc09c83391d56375c03f800d04d61f1c04891e92dc522fe11f946300a63a0ca1494f91de219ec2a382751dfa4f8a3f2c2c3011e01b4a3180c70076014ca7c83a3035229bc7cf80908c03023c0369429020a0b0ca7c8d870c020f749fb826b117e1f94818460180da53e4126808f0586180459fcca920611806161803b04ce180415782b904d619ec6eb8a6e8c030b0c1d18a6f22ce1802537cb731f7d023e0368105011e381c5698e5e85830fac16093da903f1a5c949408f80da0414047881f07b922fe01d95e1107620f441b88090fa2216403f9515026641446e29086903f232c0b5966727ee09ac01d94f9195222fc3f2c03b1bae3ec430e8fbc8d3b01ac629408f85a253e40478ca91fbe40740e195aa811f19dc03682d1049a014c7418105011e047c03580cf04d609d434e8ca90fc91a7612680cf04ea045c0298e8300fa0fd497391eb0d3a1a7c0e493a6819f014c04881a9056d023e036867705a2033c654827504d609340298e83285200eca7c8335074626ec170808f0fc90cd645f833500fe1f3c3e4880910ae207a4ddd39b2732151c0aa48bf9bae3f0240fced71b8a3faa19ac1391f623f0c7e08dc510be3b5a170c6f7066a0b8434986d327391f9601d8dd71b96373434544cb8746151c0df43e3827205347dd42c18c6a0a740db82c10379033e126805300e2006ca7c806d285204141ed86771d06024477882b702d60e740d68475019e0f8c186821b0ba632a401d88a9088e0efc41e88370fa2216403f84cb1dae04e47e044cb82723f0a1f1c6ad0d32117437e88a8819f1b9c60c88a880db033c03682c31d8601b41618ca91fa90d8eae6947c819f381c036836304f209d408282c307ba0934ae6922d023a033c0548ecd1d9e0c32067ce451c8e0c32065c23f117e3874022966328c609e413a805329f201f41ee8eed084e232c07d830d08920c940fb92290c46185c1ec881f260210fc238406d86c609e4036823f117e032c215911d04ba518c0908c0702a20cac1928c3e819701b411f8363117e518c082825d1c3a09e4265406d819601b41b1826b020a53e41ee8e0707c5032e06580530856447433b824d00da0d8c13c8275007653e403e80cf008648b408e87e50572550c2a08153104e243403f92e70f960c3441b940b04b51f960368363007602a4029842b012609e4135912526c2529a067c26b07c5032e33b824d00da0d8c13c827504d6014ca7c80cf0fca010cae6922d023a032c15c817d2a86024c39b8dac8fcb53e41b1826b07c601b2067c03b0152050403f87cf0f96202441b95db1df1032e03e840902fa024c1fa83f725ce0c3434e825b039218bc06580cf09c90f8e0548c1280db04141f1806d15a5) (ReplayFast.packedGroup 6 0xfd44268dd49b9f014c17e82fb28060a146e6c3f52455372e01a80ab00a6371401d842d245609ac6eb8dfe9b93017c21383d49b1347a46c4911e9b8b37140558e729b8b00d46ccc09f1b49361e02192129b0710a498e4d7984ba09042c081f69aeb01f416482cb076e55fa6a7c603081253626a3c11908b9351608c96869a230b2416285812921342601a82989a03128c272485f8156217a67fc2c7058a27dc674c343142532061a78bf298430d441a38cb090bf217c04f8c2090bf00d442f4c558fe2073a610c0a91b251f9601e87e4967f097459f4c1f869a540a59fc23f167d3066204943897c709f421686030cda19825b7c2c905960edc9d44b57876e0b2416580432751221e34c86ad08b121d65b7834b16ad217e0548e22909b010c97347ed807601fc75587c7001a591a3dcc40928321ce431b46dd8afe36d22fdc58f0b724b441ec4575a7ae1392293c55b0b5514868d78521236d13fe095921b0989139e2bf951e89632bccabb858d03f112461fb84e4891f09042c08ee088a3139c42b94d687970c94b3743c387861f2a13cc42b294108e63e188830ae9068629788e9271104fe19c859480f70c74113406d8f7221ac9654035a9f201b401a8eaf00f600d403694f91d5a0682065c40f086221644318855107e215c47585f908ca0f1c24885b50c1d01ee03d803500da53e405490be80f713fc01ac06d01963bb474b813f00f6032c7768035047e011403680531be608e4754413f84f210641da803528c601ec02995b12852032c77686dd28ba08fc02281cb00da0a3c6bc8ea11bb637cc291951510ae215442c949510c604fa13cc0cb00da3a7203dc0cb00da01ec71440cb806a518c03680cb022e599c0d08e95006a518c0659429022e599c170823f008a517403681a12c0e500c62a8e9f0bb2119453941a1806a518c08b966700a63a0c11f804523d62f8c6f9413f907e16cc1da83c5021a13a423285fb093628a417083c7091e013c2c98451109a221c3fe85750452307c2ec8c208197068409f8035047e0114a31806d183242cc46593f71c0e55b4135827901960cac1928333217a0f2c3f6829f10bd0f2e47588032bd250f20d0c13f00da0f2c0d08035047e01b460c90bd0a4e21d42588dfc8a4f032c01a41a180da149c60c90b9085606849959039117e3f2260cc0a9027d149e09f85f7076a01b4054951510aa35d481c413f8a4e00d411f804528c601b48b590b511964fdc703956d04d640040658325006e04fc8bc807f24d61f3c2b088092b89149e2938c1898ab598c12e95fe983301b474d9175085606849959069200222fe13580371bad21ce2d983dc8a4f01b485a806d0a4e11944399068806b01b4a7c80351d5e00d403688bf28523a8474e8eed1d2e395c60c88431d49306601c806d28523a847768e97076a093472f8ddb0bfa589c70248bf806a01b4714803500da01ee0548e9c806b01b4a7c80351d5a01ea27fc06d29f245ea12ac5f90ace5564218407b806a01b4a7c807b20160954a7c806d217e02a48bd407ba9f201b401a917b29f201b4054807b217d0b8e0a493891fca1f3203dd4f900da50a48c49073093e0ce499b403580da014c03e807b1caa0b8c74a83b727ee381c973826b006a371440487cf1bb201fc0998e0285c701b403e805305c6010c97383f5265609ac72a80391b8a20243e78043058a0b2c74d807f015204b49098e2685c701b472a8dd900da3a6c02982e31d3e52f41e5c0a91c4d0b8e1da806d1c0600f4871411188321d24292846509fd01ee03d825502220b8a1b1c13902550b8e03d82551c0e01b48598e0700da02a48b542558342010c70380531d06397c9ba88cd04924fd4b0e41a18856447417182f328f504ae01c807e822301ec0218e0700a653e408885b30b220f74684411180f6381c0298111245610ac0489479083217f412a838706f201b4095806d03423064126852308ca010c03680531bfa01d41e5867b0bc602a42a88d452182351c3b98ce884ab014c088922b085602440218e0729fe05f41ee824d2b9906861da90b520d2149c45f412b990245d2088c0431c0e014c13a827906c6093446683dd19fd01ee03d8c5500da04447ed806d200250a47ff900527ee5454135885710063712088c07b18aa044403690ff285243f488188cb2a2a056442b904b0fc25092088cc5500f604ac0298c55285201b408893f7012205648b6922f20cd044662a826b285201b401e8111034104ae2fe8053285200f40e1814700fe1f3c404825504d64fdc048919902b2340203dc12b00f6353c62a942900da210c881412b9a2201ee03d8c55078a0f746a7806d2852014c6c180910256400442190049b0716441e280531d0653e413a91eb0b5e01e414d8c628257014c62a8e8302d6233403c81a32992051c0954d4f9a9e01b403d8c552852401c8c2916f20de232c0ac922e9aff47c49d64d4f876a3154a14807b00da314c80391850bfa589c8374d138de2355243dc7e910f5344603690fe9a1301d45798d1f0552318a421c843286534069179074997b01c417a956c98ab01b462a9091015243fa62accbd1a024fdc135806d18a602a462a8fc89a0332f4036807b1a02014c0488159245610ac03680a91f9242e491790389a0309ac60c8d01015242ca680c4130b2232ea65ec06d18a642d4800813f197a))) (q (ReplayFast.packedGroup 6 0x7e412e829d0556309c375840d05ba4a1434984e5104e06d41cb83a31dbe3bdc3b08aaf1d8d10363758a25080a100c1f983fb020a16cc0708325058a0b5c08c882709be13943d195430e7a0c0435187d70b5504160708325058a532440e924b2b4a23e406c8691020a007c01483f3080606242728975081a08246138827054a0e5c10d811a881b25d408294c901b20c9440e818924961a44ad282c5055a0a9c20688cd055a0de41cb806f179925d607088f9020a0fcca6480d908061394192881d031210141fd924b0d2a1a5cad285b3058a25d415682a123c21c7c8eb497581b203841048827036a25d42dd8a8714c6293c23c8ef514e9082649d85bb120d0416192924b0d22497c10481051dbd2f36742889516f6061c5e64105820a0ab4153806f18c90416a6480d906f20e5c1bb832524961a5447c95a5103a16cc08285ad0b560edc4698be5182e0f442ae820c97cb0edc155866d0aba08341e88c610b663a1404d80de966f2cec2da8b368413532406e80d9064a2074ad280cd058a497c47c924b0d221a547be82091c7e041661382ab020a31442da85bb17c931466488b3b069a31427d2cbaf0b6e2c8a5b3cb5d16c61dc45b34105984e0aac0824e3f842638fa7bec301119a00c40128f7d04360a946134f7d806200941db85b3042e3bdc2d44c2b8b762612613cc271856358a71fc219041938ee494892508f624f26d9c72916792c2e5808b0a972b05340a08e3a961738fc04d8db296032c045858b9109ee2e82585c4f309e22e52580cb03160213bc585427580ba09d40484f139e263da605595169e2744a477ec09f1eb13bee02e80909def086c46785a71be53bd61e792fa9ddf0c9416e86d72b7d3bae0f9881c9dcf0b14466420d81ba4e3a104c20d0411342e1e2859108ca16bc1708d0a9dc3125c28e84529cab01e469d935b1ca93b3e30f87409d4f182c2034453829200dc229886e9d271be491386c70c6931562168053012a01cc03a8dd301fa5622412c23f1c59208e0f18e1e84130824019435783860ce441183570526315441247138e261d7a748c59d1ecd3a3603e842d242939361f894c68fab17f43ea4d61867241ba678c33920953316662834319e130b6281947898531a4c7264bef8d521a5422c4bbd984630b45f78bbd09e64a2a613cd61184e16d46144d618b7616e46b04e859d0a42742b490bc9d0b15942b390909c9b1a8c2c54e4b980e0df4725455d842615740e4495b839a002a3fac1d10fea47e2063c0c722be453c0548e8d2161186639886190e724b22309c16d02e657f2063c61322ae453c28e8497226a4194225803b018d184e8a791350c260a6474246138c263ff475391431d9e42c4748895b1d263a142048043029e04646c58059076e397c21393f71ba6024c105868b1c9a0ca4074924308ae131ca254ecf8152453a766c7e910a53a9e8a78ea71d093ade1bc83a69d4f184c7fe8e911d263a9c02180531d6e04646c28e5f22d2210c8b285e12776093cac1823b226a4b5c14c8ec3a5e63aee12f93da9d6f0f143098ffd1d223a4c758cd851cbe5a0ca1346138c2644d2753c0a921613a5e059803f02664904aab4613a0ca04cc3094e8da8523a1604f8f689c470a048ee4e2184060a4c1164e1f86461fea70ec20b1c3d31fe1628323061931d61bc81ad030131be3c68e38978b13a496f4bc3978631bc5e284f718fd2f0e63a8bc309de2f2263ac4f109e631d26b6ce1d1ada388467e4e1d8e8e388a703c7731c3937c62048e06846b08d46f8459f846a167a724c1a52c2914d629a8e489d070ed4a0346579aea195a2afc57d0abd37e61968df886271b141894d11808a34426a2c0431a8939ee254945698a700ec6294e6f82e65a62736c0552be90ba612e82e89c63217c7184e6b909a3b32453c41d114d13f620e84fc9cd30064a344e13882e384a731c6f11a3939862978ea69cab01e469d941703c60392727c05929591b761da964c8b47091c83845798af21b722afc1c70b46157a69ec3f90c6934ee00c93ae99c734ec671876f1a793936162832325ad391e0a6812a9c8b126428d8e4182ce37ea1d7c44f08963fcc04e83ae9c7319641c287609b2b374c14248879b2a221cafe4e2985464cc2713c377070606f2711cd6d1c4638863b98e209c471dac67d4e218ef235c270fc38309d538763b5877119e1385e15083292cb90f0e01d83c300fd3856151965e9c27119428d95db2802577a703c7372845201e403863487ab01641ea95d500e938162a2932481df03bc1ae4d7380a635ca411c339223e208c1ab4dff842615742d64dfd806a001a6fdc41f08ca4efc8294439887211d26fcc7a70bae1bea6fbc0ff079e516c2d6806700d6084c0194df5865a1b246f5c7a90df937a60da954307560ddc159431386260304169488d8dc615544464d958d2236526f3c1391bb7051c77f4dd9976a2ec43b88b9a81fb03ec07e80928abf18142af4dd58f0a19726e9d22b0706024a6e8c045288a01da6e2c4090e6e54a2081c441020602e2604c6cb0df9202e5f7829518111fa63f4880b267136ee1ba871a9b1f213442f80891b3121366e2809f109a36ec6cf8b3f1b36001c9e5883d0fa20d8c6c74dcb838600ec0038569137d21366e2803b01560ecc42f803528523a146ff8dcb1d1a014c03e82fd05f60a142fe922b2c4e) (q (ReplayFast.packedGroup 6 0x6326b3c0351aa337f47b94d498fa63cf2638c3251dbe3b9c63882b29a3f04b41e583e2905704b44158be50232006c6fe8cdb828204e481c4be5864a2f92644c1c503f1319e0a681391c1d318e1f683fd09bd2eb62f8832500ce048410681dd04cd20ae413811907c517c641585f1158a2eb41558035166204e49a18141255d2eb6192882b0c8d29d669b8edf0dda59fc5e18ee8905717c415582c50d221b5c5d68a7501b232244154a75855a0aac53a4bad8dae17c415682ab175a29d653a94c8975b1b5c07086cd0da61a542f882ad0556006c06e80d909c206d43d5954306022cc45d686710bde41c42d845f387e236f22f8c01b01c217c436986cd0dae318ca6480d918ce2dec27081b5175a09342f94c678be2318ca6480d90d220b14a858c6718c6532406c85f10dae1b34348801b058a336c1cc882a99b7550c64482a70be6550c1bd8d1f1bb2334e6fe91909913347c5984c6798c653242f88691058a319a643c37906f60e649504c67836a20ac1cc8552905723344154c63a3e60c942f8869105ae04841cb80571dbd2f961e581b5024117c62f883250c8f046416e45f1864a0b74323925f158a492c00d80e1006a05fc2f88bad02bb37f483790bb1ee635840ae43d387ae0f4c212858c8be30c94631823f17ca17c45b382b298c71bf41b287a909c12f9611f9691058a07bc41585f307321bf25d6c1390282410a5ccc13920dd25d637386e90f59191e192924b0c8e550c1bb897517322eb25f0c5810be52eb65629543064a492c68f940512ea006c5f28be1175a46440f785f297c31d045f04be5958a550c192924b1a3e50144ba837706f6006c5f285531bb12f96a0282b303de17cc8a091ca975b1d045d68be197662f1e392872323012eb63a091831b6646525ccc25d05652dfe986866296172dc45bf84b716e92bf682189af86722cb24bac325047e492a323c325249608fc00d86472d22390c01a809b1b71191e19282c5073220ac16e4559a4ee01ea0aec15d15f9006e2d995a7003510362d38603084a34dc331410597622eb4590401b92ea038419289af18ce006c36b82dd158a10342ac810516162e643238119104d2e66270926f0d46129ca7684de8c8f191c2428b990b722c6a585c6d7064a0b742d981190aae550c1808cda820b006c36b8c670b6619e4930801b0dae2b1420680e118ce1e84270879507460e642ac810517ca25d401a8067247e209c0bc8edf0dda59fc585455998ce0aac4d789750ab2006c08285b30aae47cc5bcc21900b216b258bcb170b722de22accbe10b72318a206c10500361b5c562832505ba033492f8c6701c20b145e387ab036a550c18085b300b2496c20692fb0d4a1aa421f926f0aa613943118584881b0dec18287ab0b6610342c286170c4230d49ac8552881b1eac2d986a30ab215f439e840d07d60fdc63bc4e50aa530d6222871b0d5d2f1e3d581b52a860dec33283250dae0b740668ac5020a16cc07091f30aa6154425183dd076e108c775851707e610141e784e50c42103200dd25f020a2f9463382ab135e25d400d85b301c20b140c4801527b2322406e80d905ae07e4b5e8031038a34dc6438bc7036a1eac3328c5123e52f1e1558c77178e12146694bc78ee22f1c2428b84978f0aac6a48665012230d45e38123010e3cb26a4c3a3112e1e842708b949a6f1ba41bd8ede99130c9416e869118ce0aac08295bf038a3b7c1cb812098cf006c4ba810517ca0acc0f78325184e07740f68189182e319c10c8a99041a0b7408282d70d2e006c4ba8be5056607bc60b8c2701c23df40da8ef51a6e352423c8d5098cf1bac08285b3064a3b7c1cb806702422f9e06696bd041a0edc2d64be5935e25d414e82a516ce2f9c2dc8c8896cf0ddc37582171dbd26be192810500362d9c5f28c850dae0b7406689af1362319c0f94d1f872e209a66dd3df0cda1612633c06718cd2f964ba801b020a07740f782ab03122a745d38c171f62006c92f8cdb250a0d346b34975847e041200dc105047e006a44ac8951a3d1036152837b07323a1200dcbe5081a041400d81dd055630ac4ba8fb180ce0832615cc2b156125d64ba8f7d864a0482777cec71e6602a47b64ec781364aaa59bc09f1e65006e0828b370036011c7774b378ac204149ec801517ca25d420685b301c20c9416281f92d7a00c459b812105ae3b1c3d5954306f619946284ec783f2071461386eb0891314615287ab2a86154c2a883dd060a4d6473d84231b6a145c33e8df72be52cde082856103f207145f28975081a497c62886652a860c141bd837708922cdc5b3c0d923b52cde2b0801501224f64b5e81f901c20b145b38b372cda3b1a5b3c0310b6616346fb866d16ce14442688bc3028242e25b3c511160213448c58b6720d93b1e2d98b3726fa39349ac84df08123a16333867c966f209c59b4b6786722d9a628c9750ac2038416288970dd61a446138ac50f4213845ca8b3697cb15840828c17055629d600a91f287c7051c1f14a63864a0b1416e869114c647aa4bac105072e158419289750556046453a4bcd962e16ec5be4a7585ba1a4476f8a63838a56fa527c2dd0d2e02e24bac1050ac2309c1cb86eb1dbe085c15981ed0432071420685b3064a046477b82dd0d2e1a542d480b9148910362b0810501c20c9400f801700520fcc2018a250412) (ReplayFast.packedGroup 6 0x2c360f1825e935f06340a5801b24be2c3458b80e11666138459a8b3d096e26bc82d4b0d81c2052c0c6801b011a2ccc5868b3b090a2cd458bc5f316712c36ad283250d9a0b74485890d16520a4c58681d900ca083257ec06716612bde35b86bd176d29d618e82030455293e5b18b09112a0644acf4943949e250c531cbb7090a2e7a4a1d40514c62e845a18b9d0ed62dd40638293166a2e6c4a18b1a94c7121425b8b09177222543b684f31f3635ec8e34a4f97062d045c68b8f0eda031c5b88b3305262e2458c894383c6179c12849238eee1db45dc490386723c7246dcb1716f9225658480871691028e03385f08143028c44a80a1014a433a44acf8b015a3cf2051d0ab1ec6028c8a4482ba19a42a40528f3a8be706d4b2445f1979a2dda2aecb9d172e16ec58d448f912a346a0a5c14b003606d41d587a30f56023469b80e1064a04b441385f30922198c24793ed292e102431d449187d612420a5c12d011a34dc00d80e102960eac41384e11c9a4df439b87a10cc6123e1328139091e236c0a09036891f0504823440b8a464b8213ac2d7019a0374162820d2d7a0ff41ff958f1869052e08c8d1e827b04f40a5932d04ea029480a4275a65a04d4052907682973fcc09a905a827b09d499680a5029604f47d942758296587a10ac3eb07de144a0e4c32500360e9476f86910c8d023669b801b24be0384192837716ce59741d28edf036a06a40d786ed0dce59fc0e48283050a023410a8c671602123c708421589c239343d0865c83930c9400d8377074a06a40bfc283289a0a120aec3252992492c10686950391056e0d48af680d70ddc10a8ede803717c40338a630be2056c1f883ed07e60fac0c6882b0036497c192820d00d6492c03781dd038a0574152922b02fe09d20aecd3705660ddc5b3865d006a0a32035ca6305ae497c0c68897064a056c1f585f1058a1a449bc817f00d6038436984e10d9a0fcc1f6820d1dd620ac00d806f023215740ae85eb0cee102a44bc325019a293a0bfc1a902fd01ae48187ab0732056c1f683f3064a17c403381b502420334775806b00de0fac44b82b318e22d9c376825b2b31225e48187a90f56056c1f683f3064a17c403381b502420334775820d24be063401a817f00de20ac00d82c503ba492c34888971c7e17ac0ae490382b60fb41f985f1036a497c0c6803502fe01bc415801b2a86154c1bb840912062eb46f44903855609d659683391205056e0ad818d1056006c92f8275074600d40bf815c84eb056c531818d1056006c92f866502320572139c9231275056e0c6815b0be220ac5318273055a19ec13a490f8ee22eea13ac32524961a5434b80e111f2569406680dd00ce046483895432a820c0413a8e3b22e120365ce8b9f0faf1dac5d0427587f6100c49d892309ca321a139c32502b6492c34b869114c6038440e88f92b4a03740c6882b0be2006c92f82c504e60e8c44b803500de019c0bf815d20e217acaa08b67042638ecb5a820d080a18d20aec03502b9018e03184252c7d09ce332832502b6492c34b8a6301c223e406e818d105617c400d827304ea020448787d7101a0e5c0378cd320e255044a185511a02154a406c80d14c5250e5808511000e462a487ca6306f6203608c95428faf2ecc3b58bb484eb09cc2f88665064a056c92586950d2e1a44531881d11f2569406e818d1056006c16282751a6e3b7c1cb803500de359c40690712bd637642a8954108521f5c200851684eb199418082752a8606d44068b9b0eee2eca406c0071ef109ce192815b24961a44ad28a63031a20ac49e893b121e2d24415818d02b656943328b09010e497c5b1801b067209ca0adca75101a0634070882b280a056c4a18bb0901b2034070882b031a29d4a02815b128612145c4480d81c2006c415818d14ea1994a02815b101a250c1928a6305ae36f44958b9d17062c0c23d8b910dda243c5a1808704e5250e1558b3505562cec2428b32921f033406e829d06ee31c2406c0e124be20ac0c68a75280a056c247c33908932d645b1848516b9056e53a94050cca0c94070882b031a298c16b8dbd0396033406e85f100360a3c92f82c5036a019caa1803500de0c141af837b06ee056cb5e820d03ba1124628855320e2123c9ac84e50e7a1a9497d8903067220345b1490384e62bec0438b28901b2d6423d8b5a84e700d46fe8f1e82b7245c49d89071206243c96a82bf0dbe0c7410195c1045e1fdc406881904e6056c4a18f270b9e24da53ac32501c220ac0c68a6305ae36f406680dd0be2006c92f83a300de019c53a87ab089224dc019444981ba07740f081c50892096c6b3809b15f929d65318db3064a0384415818d05ae36f42f883a300ce033401a817f00de0e6400d82c51246083477581dd038a34dc44b86ed2cfe2c0453a867b1b71248e4918485125536ce2f880dd064a01bc0338db301c220ac0c682d71b7a37ac7074db3858a1b9cad385dd112e174c0e28db31911383e19282d71b7a0b145c5893b173a083423c81c517261bb444b4deb8be2019c0c6882b0f5224ec10681dd167536f6492958f125211ec23c893d1bd624b26dcc25b1dd136ce14e821a94c70c9416e869701721b5c36686910be20634a64882b01c20b14037806b00ce04841cb8a6323d60a740ee923f1dea38ec0198923127611ec493418d835e)))) (q (q (ReplayFast.packedGroup 6 0x12de1bc83772d2d123e055917888930a6468b4433a15602a48a4440da1f25bac87644058ace44ba050c0a1214e02ac86543f1814e02a473f435f880a307213ac40307fa00ca0e4c0071ddd06360548f3282cb08cc6444161a02a02ac7f9414b87e6101431e40a1814e028206ec3ed07fe18f2051c0a90156027c79840a181524512034cc3d042a36042894065836a1eac1d6401b864a006c0328301074a01a408c8233299101a6034801b064a019418083a50232006c192806506020e940da8d1e811b13cc1b995b680d30c9400d806506020e9c3b483a5035e06a40da925f01c201a404680a301422d6457f8b8317162c6435989a5117a23444af8b8f0f2a2e22050c3250036019418083a5035e06d4051808d00d20e9c0d4925f01ba1e5405040dd8ed20384224871d15ee061438380dd16062e745d08b1b06d60c744d288bd118a23443fe874d29be19042f688cb050e38845a140dd8e0e0afc38e8af701c2138419284b7090a2c245dc8b230dc213cc4af88d511ae236443c888f10fe1cac23c853f16762e4ca4b8b7d02ca03740a592fb086610fc44285130ac610ac789414b878a0f3c2cc8bae81bb454417080a511963e4a051c08d064a006c0328301074a06bc0da83a701c228343d08b8901432ec42428b9a811b0c9400d806506020e94366864680d316ccad38069064a006c0328301074a06bc0d481b501c205745b38efb011a0464942408d8aba1384206827506bd01a6192801b00ca0c041d286d70c8d019605085b32b4e02842d9818d112e052c0e48379011a34dc00d80e1064a058403280dd07d60fcc1f683f100d23bac04c815d0146198c2f984e10aba08542068275161e2c9457c8b19103212dc0438f9281470c942d5858d0d2a083416e40698296225c0c680a100360194051832502960634a4b8afc80cb16cc192825100d2019403781d9020b247c490803281bb0584050818d029607241bc8305011a006c07082c501ba17cc27081050aba17c40338091081a09d45878b2515f22c643bb84b7010e06447cd92e91e7109d62dd8ba9168a2c145c284b7010e09d2206cb8b176e2d2444a8b23096e09d61498f5e82bb05747d28ba682bb057458e85b5163d05762dc85bb174504160c6816101c2037405085b3112e052c0e483051a6e497c192810502ba103403383250dae0b7440e81e101c209d2206c93b1266241a1e8c3f52af5057636b82c524b6155c9ef83b707a20f3c3278eeb080630d2082c3250dae0b74a4b801b02c202842d9818d0296236c93093df2a5217ba06ec0a1031a052c046832501ba1b5c206881c81bb052c0c680a1020a16cc1928c17091e0374925869500ce16b41db815c81bb052c0c680a1091e305c08285b303920de40468d37064a037416e8be50d2a16ac2d68425079e198c2008517024206d41cd92df0ab903760b080a10b66225c0e48305011a34dc92f80e100ce0372247c2090311037616b80dd058a09d4b5e80311bfe16346fb83cd16fd0586050818d0296023400d80e1064a1b4c3fd92850fae0584206848f0aba038400d814b031a028419287fb250a1f5c0b0808d0da6103424782730975123e06e85b303b20194037848f04e62f9a25dc08d0392052c44b818d01421b4c19287fb250a006c3eb8161081a305c08280dd0b660de469b925f00ce5af40488be7023200c45278df7174a14442dd8bbc881b16cc0f4810524b6155c2d5840d24c1058600d92850f4217ba050c32502c21b4c050879d0df9028600d81610fae4a140c6814b03920de4182808d1a6e0b1425d894325d21e8406e83250ff61b4c0708a632d2e02841239071173626bc41582150a224bec35286a9087e22d426f85b10e8616042f54a638bda234c2d180a0935f06442428afe9287006c0b085ef25091f5e0da87a3075512ee0a5818d02c24a1400d8b9d09761da42f7c119075512ee0a5818d011a058400d84bb018e1e845d844bb96762d2407088230bdd05965c28ba7090a2e5a0b0c4bb02ca06340a58d3701c2058450689230fae2e7240ccb2709e62be22f7c29316460d7e2428b1882c312ec070925f1a6e02340e4835f06f2052c0c68325135e059440c801b128617bc08c924b04d20eac35887ad0cea09442708449141a2c1c5318aff171e2e2c0b08b18960f2c0c5ce8b1b02c22e82531c4b721b214ec8d44a0d94c62e324a1c4bb031a03840b284e1029607241bc808d1a6e006c19281210736250a2f7c0e1060a07740c6827304ea046402c83ab0f5a078c0ee818d01c21384192949706f217b42f78511141a19d41324a0da38a45048c245ef86f20c14070954105c21aa421f8a0d1ae622d413a85b100ce17bc05045ed89d20b8458044bb82ca0c944d79497031a052c0e48379060a34dc00d925f01c20b1436695a505ba07b40ee81e30dfa4ba43d395a720e217b41708b01097517b61bc8305141a144413a954100ce1aa421f95490bd912ee27084bb21ae029c8a844bb897609d40338b0a897712ec495481996822d0c2428b49168e1e9ca024165935e06340a581c906f2023469b801b24be06d42f983ab0ed21ea45a3832501c20d7ca4b8bb302ca2d7c5828bab170a2e9c57b8161163a01bc5bb416586be2ecc35d8bb116c22c1c5da8161161a2c820b0c2bf0dbe080c18e89a5117a234440c95b729be05840b2826f206d) (q (ReplayFast.packedGroup 6 0xd5416687231e7e3ccc018801d007601fc3e588370d423cbc40b8a3d0ed628c451a862503f6141c50f46a19e663cc41c7834b1402007401293cb1e7a205c51e876b14624b1451a43379e862bec798838f07560cdcacf8a00866f3d0c57d8f31071e0eac4f38af70e4a3ce479983fd07da0eec1dc8337007638f4096814709ca3c0422b9405249a1a8257ecf4315f63cc41c783ab13311a863508a3495f73d0c57b87231e7e3ccc1db8f3507fe0fb41dd8afb0c7619b433b8f410b523cf42c889a895f7097479780072796070c2b4883d24221f441aa812a95ef3ccc1fe83bb15ee26cc1618f3f04ba3cbc01d80072796070c2d98569107a26fc55083590fa23c042c48f39025604b4a1d4af9876e3cd41ff83ed077618ec33686771e823cf42d4859115552bde7a18f3107562b461c78a38959f2bec19d8b2c8a131424aa84a93840e19142cb4a7581b25322148c2030522089a531c29f2455293e2b095be941b01641ed8076935f1e443b0495fa58e3cc24adc0a51e7d250e200943b28c900161368004926716441378cba8b4701142d1491f8ac24fb2483c907206e02ac81e4907a07a00d495748dbaa66048246cd2d90125235614c80a2916b14bc2258895015640da44ac03b0276126443740978c06152c2a984290cd64c7202dd22b00b60acc04b8230910b2c8414b8b6c89af135c98b487f865a1bea3d4c32d0f52302243cc37b25f9217e1c193b490b70e0cafc47fb864e1b3404295a48fcb1b2cace411b858a006c183830b2992046c98947638d9a56a216fc6cd064e0b7a084c1092a391d0e38992890c75190e0a980e687c311941f383e10a461d0c43b84f90c865454a5883c68e87216ca8a423b8476015c02a9672847701cc03a823b23d51c1e4268e9a8dff134c22c46ab8c9e00d46c7864f0d562cfc73580351b5e1f943a146ab8c9e1aac2d98035000e1fea355c6ab0c9e00d43fd86ff109a36bc72d8ec90c3b09c430e46ff8e0e1fea355c7fb0ec61c1c4268e6b1da6193c59f8e5b038600fc355869905fa0bc440c8ec90b121bfc2b48a930312087461385ad076e2d5c6a78ddf1cb23afa40cc0350fe316cc00347078c9e1fc442f80350e0d1fc6044864e8ec71d8c32780350fe21fec044884d1d8a36bc72d88190ad2001a40cc8191bbe0b2c6a2812d088e0f0a40cd4351c111fee32780351b323a6a3f8c64f006a2cfc7358d8f0fcb1fec32747639c62217c04d864f006a36ba3a1c09b1c611c1e718809b1b5d1ab60d6809284af2134759403f807e00d412b428d8b6e256a12bc7431b5e095c3b18e6a84af095c3a186ad1b5e09c401f82fb0e0e0bf4146869905e219dc33c8ec90df63b643788c3884af1d0c6d786ad007e09c412b8e5b2726201441b96171cd619dc45a8ec884af17f459f823f1cd61aa42b0860f1132488c12b83391c111d8e40c803e8e87363c01f46ad8e0e3b4c426860d007e0a3c3b18d8e8d431dac51e45d18d6629d43b582c98ffe231c4d2403f9b3e00fc38382fd05e20b2438388791da600fc2e886ad1b923acc20c83b5048e396c73e80a71c6250a476296291c1117462e886a08d5b0bf417885e70593373c128403f8e0e193c44282c9109a1834340887f0d5a21343a187e5007e57bc2b086a88fcb21343a18b73014a366a3a1c0a51b491ab6209884d0c1a217c14c94291d3e380ca8a8523093e215436e88511d2a0f6cab946a9808a581a164c7070e86193c16487e51b5e0bec769888505fa0a1413786ad0d511f960408d9e8d5b1c1c7698d111d36396c0e1920b100a1fc422781c301761a6435682c50fca073422e8c96910b193c43c88851bbd0b2634082c91d9122166cf80a71cbe38c243cc0ab0c9d0b2e16282cb1b0d193e6cf8e7d109a183432747438e0e1d0c73e884d0c1a1a042d98879110a39f4426860d04c91d0e0558742910b0b1c1628bdd17b60d0c1a58bdf120e236243fcead053202946e047438e0e3b4c43f8e6b0bee235444288db0e860b1c1628895068a320244ac2c7058a2c441a18b128e8739ac3538699025a22543a1814f1bbe00dc97248db91aa0e347184885910a235643c88d511b6241e3d387991819236e43c887f0e0e1a0446a85b30d4e1a6416382c511b22c54606879f0e86136c60248d98ed20bec17882c7058a1e543d087ab074a30cc6018bfb185e30941a4948f164a22f40d288d112be2efa46ac2fb05e223543d387ab074a0b1c16288d917e62fdc5fc834d1622122c0d78ace91b30d2c1aa8bff18022c4c0d7848b15a1235616382c517ea0d2c5fe487f8e0e3b4c43c867510fe3b2245ad3cb1d35225616382c5262a221616382c5068e0d445f9487f8e0e19d4350869905fa0bec178826f050a2f645f6862517d616d437f8bf090f31c1c17e82fb05e21a0c306884d1da639f476c828504de0e9c1c78be8905701bc45442c98c1a213416482c5043a088472d804524e207d2383c7070e5739ac39587631b3e363c6d78819813638c43fdc0891d351d8e01a864e8e57549405586a88e0f1834336884d1b3e10b4029922b1d3609ac01d91248d53342474d464f853239ca323c26d1b5d14de29985372169014632380511e01191e02880a91e1517c638d92868bdf4f442c545ed9f2202a47a1456386ee0a941d6455782b25a5a25dc37b0ec50fc61f88e25015638d20b2c04502c9) (ReplayFast.packedGroup 6 0x4354053809b018e00d42f64c17859e483a609c9e7181b0d2c5004c0389aa036c22d4bdd93320d1c4d94b4f933223961a18990839f1bac18283090dd20a0c333400d801a073a05ec8e5121a02f44c84ad39806031c56980351ef2027c8be4ad3981a2f7460180c7003a00941db803b169e37cc01a8cd3043a08fc04f8fad1f0a2b4c7ab4b4f981a300c35580c7004a4acc26883f507fe19b469683bb003a00941db8df3244a4a645a74c0d9806031c2d98007180600d40634b4f8cc20a6c5a74bdd9952407c1db802517ba16ccb424bdd980637f406347ef87fa1a4c5ee43578672070c1ab8297052a073c88f87ee980702ac76c8edb22fa300c01283f5013a3e4404994bd1ba605ac8408159236e4d5c24f8e5f2b86407a602c09d1f21300e60180ab22f9300e60180ab013a3b6c76c91bd1f225b3ca469116980702ac1478685076e0eec2d491a1237a59d48e14c018686286a5ffca5d17f629925fec01d004a561a5fdc3b9076e122c23f88f12a82295a5fcc6cf0b092fde960948122152fd6225892497e702740634bf1923a28041a68a3897db10ac03e84ab1d4d2fae08a806083db07740f6803297d301647174b6599da0a54651487590ea0d0c1a88b6496572cac7cb8b2e97cf051c0954137893204dc7304be58a86490a5efc5331d112f7620486a50e624ec25edc0e92d3603925ecc2f505ba53a2175c41105d52f36813852920412efe0a392a920052ef60a08ee29777271492d865c97731e7443f4baf889e40525d6d133175709b47bb4ba99aa23d8a5d3cc8b191e1dc463c4ba58b1a4f7c0fd455b8b5a16bc2ad875d0852198a5d1d5a501d52e5e2c4825d0b09214e1d988529727259c9524b15865e2c525c7c70b0d8e1e1439e4b8d89b64ef25c2c329055a4b325c1c7a106422dfe152965c96fb27743bc89d88f0f52fc01695f685131e1c1444b7781fe03ec28b431b863608ac40a831296eb0ddc15083ac96e33fc40a7914496c70cb437e412182420c0c1d44b6183ce161a5afc62f26bd2d7620994c296b71ad43794b59808639525a4c329054e0e9a5a3c1af26252d1619482a707492d0619083a4966708141164b318d9237e2594d43f07b12c9e365887e964b051c94f482181e620824ebc321074d044e089801a939317641ee49c58cba085c33148e791ce27144e48483130e275a344cdff0b5a0eec01945778c0619a432e415b81f6056a2b9c5730d1215da591c04103a12c7e136912e963b021c06f4b1986962caa57ccc3b052a317a57bcaf915ed2c5e2bc8e8c962b082c42d4b138aca557a588cd551aae1de46764b0d9be219d45864b0f813a3c8a586c4e729752c2e0b59592914b22946be4b0984422b4a583c71d14112c0e6ae8d5f0ef233ca112c1b104492bee30d862d080d2be657c8c5d0ed6316a57cc7730ede324257bcc9518be1de46494579894a100c1fb85788d4314bc6ce4337866e1a82439c3a5262648221e0c321065207ea19bc0011e6e0cdc2b088730782037415580ab1e610f06439856100023ccc018801d1b2e364c57e862907560ab400381f9078121ce2b080011e660ffc1f68d971b2618e431a8afd0756001c12e83c18ad23cba19bcf371e6600ec1ff83bb00560fd46cb8d93078220f43e8833710e64ff4772807e90e73ccc1db8f350776028c6fe86770cda3d042d48c12866f3ccc01d83c1106e216441d87bf076e3cd479b840f10e60cdc3128431014637f457c86790cda3d0c7a0877726c921ce1db8f35081e0eec1dc8d971b262bf43678f430d5e1cc4a698f38866f3cdc00083ff07da007401283b70c7602ac79881c9054e21cc03a408f86a227da000c08f1e5e070c19b8f3300820f0441e87d1000201fc1a79210866f3ccc0478f2f000215b42b48f3f1e7a0cdc33a86771e860e3c7984337811e3cbc799856d1e7e15a42b0800107fe0fb46cb8d930c6a2bf47a1838f000e3cc2047caf7011e097419b4af795ee1584799800100760f0441b885916062bec7988f37066e0ae41db8f35081e19e431084311e861dec57c4b038ac23ccc01d83c1107a1f4401781e9133a264403f806f025a239469480bd1e012bee14b896895ef00043508afb07fe0fb4018801d16062bdc12e940f03f92c0e57d83ff07da00c400e93c11e62091c1c781fb1e861b4c6df4afb87fe0fb46cb8d930d422bec9e08f31071e3d0c57e8dbe95f7364c6cb8f3d15f6097457bcf3115ee0e3c7a14afb87fe0fb41dd8031003a0ee41db89a703f2506431e929912a226a42da89b095ef3cc479e83b71e6a0ffc1f683bb1b2e364c57e86350cd63d042d4828704de16444e846a1811e0cde2688f32811f028c79b4001811e3cfc4cc83371e623ccc1db8f350776287c51886a1145617646838f3d0b0a079c3648971146a487cb6e85b91132000423993c48d43023c79f8337143e28c4799856d0aca3cf42f185e70b9e2bdc51a8971145a190418e82050b2e224c3ff822a866f0b0c799408f93320edc79a83bb011e0cdc57d8f410d4219d4518408f87fa0fb41dc802b07ea365c6c9808f1e722c0c5108b058da21162581c44b1e652bfeace807695f73ccc1fe83ed00560fd46cb8d9315f6023c78c4afd8e5a1ccc9434afb866e19ac5184af79e623d04143826f13811a862d48f3d0b2228b219bcaf715f62bf419b8f431e620e3c1d5834b1402))) (q (ReplayFast.packedGroup 6 0x2eae1ff83ed0c76176c06e4b8391860ca42b1835d074e091c1ae837b06ee00941bc83f501322e0c12f89ac97070eec1db86690c524a544d489b7131e19145d648c3918626144f9c62912d1230e2b1835d15a6262c4c28669118626243b58777131a25f41bd87650a0225e496d832b0906238a461c56306ba261433485cd065a260c1d3965d2b1a2e0c4b5898d0c8a44ca2b1c8c30ac626041ae912f15a60e3c4c283291461230e4c0835d225e2b4c46189f30c520e3c4cc49f3918627cc06e8bab24ba35ca5d5cad313662664568c779136127ce461898106ba44bc5698ad10ac6230c4f9833115a62eac6378a350eee289a637c7790ef62a225d5cad31186158c31289f306620c8c4c0835d225e0eec1dc838f0e4a28d44f3917f0ed60d541a58a3d123a280426a86db249927ce4c0835d225e2b4c1c789709187158c00e8025259d158e4f9898106ba44bc5698563071e230c3148969133226a46c08e17251e463c4c78645136d230e569898106ba44bc1c788c314612c7e23d8a22918726041ae83a706ea3584509456393e626041ae912f15a60ffc1f685631a0e18ec31a8c8111860c046dc8b8291870d741d345639b26158c32c898106ba44bc8bb88c313bf00946e645639302158c6c9917713e60d748978ea31d4a0f4470a89df2d9e02b485d49dfa25e230e0528f728df727744ef876b13b1158e4f9898106ba2b4c01283f50ac62c7c64389710df637243498c6f12d6230c6c34b1f93e626041ae912f17060e9a461cea31d4a00c4012896b0436230c58f8f729707260c01283f506ee0dec1bc896b131a0f4404c86451755158e4f9898106ba44bc569802507ea42ec1c98971075a4b342b1837907a225ac04c8d1e93e70eec1db92990b5a085c4b5898106ba00941fa8b1f24563dca4c0cda513e6373c31489b11b4a373c31489810b660d741dd83b71bb216ec5c189a91bd3194c2d44b838c4218a45698deb0ee637a46fc898317060f443424b83865200c400e8b8303fa38526fcc3bb076e16b46fbc2f5246937ae1dd83b7155a4a644c64de987760edc516929912e137663108ad307760edc54a85a90b5a194c17a8301154a0e9c3b98a2a9b9f36941db85b3077626044f98dcf1bb216a432a85ad043a00c400e80251ded37661db8aa90b762a544e48a489b9f27cc6d289810b662b4c6e78aa915fe2aac4c1876b251e2ab26e7c3bb076e16a41dd83b72532194c4c4898b0ed626324f9c5b307760edc4f985ad05ea1c026e4c98b0ede26326e0c38f06a243b455081cd131527ce6d2898113e618a44d449f38b6626045698aab13e62ab43b79233145927ce4c08aab0b660d744f9958d145927ce458835113e536fe280846e9b4b16cc4c083bb076e2a9c2d682f51a0e36926dcc1e704a134a66948ab0930326042d983ff07da3a4c6dc4dbd8b6e26126dcc9811b4b2ac43788ad29b2f1ba438592869303365c2d983b713020f746bd4d9b94a60d444f44d819c2e4a3c1e84d7b9af6291a4c0c9f11b2e16cc1db89810b6e36024c0c5b3003a00944c085b52b0a26226cbc5b306ba2b4c01283f50c4a18846cb8d731b4a262c4c4876b131a366c3424da58b660edc1ee8da49b6703047ed4da58b7229426cbc35d1b2e497431086250b1e2b4c1ff83f51b4a199c70b8af69b4b00941fa8d9b8cb248ac7894d9994a2294c3b58a549b2f16cc6c9c35d0d09363e5be89c0990f321c4c54d87a456347a6b9c3bb00620074a7a8ce98d9216221aec3b706ba0eec67485a9191235cc1db83dd149135ce6748d729b030f745234d7b8b6a29426b9c035192d357e018801d1162354692e81f49a6f2ac45538d298b72261268fd18f04e23dca683c3ff07da4a5c37d86c90c69340617886990df533a61ae866d076e334e1ee8a4c992f0edc64b859122d632ee04f8f6a992f45ec64ac09f1eed2bfe57f8aaa992326c44d485b912d132268bb809f1acd321e4b8877913112bfe5548779145922e650f8a510ef2294a1aec67715a60ffc1fe83f506ba0be418286e70dd234b47578abb15621d243b887731d422a1451892f1035a0ea23adc5c900e914de3888ce886bb0ffc1f693c106ba43fc1ff83ed2782027c01a8f4686bb2b4c1ae83f507da0a3c35583bb07fe00ac3ad93330a6e19dc2a98a848a6f14dc8b9853d216d1d6e1ae828f0d5619dc1ff83ed077218d42bf929d0eb62b4c00e8025049a22e464085dd15fd22e6126801d004a01c419581208eb72b4c1fe801d077200941fa83b7049a22e45ef8551190201c4aa095430cca1d6c28b4c81956a2ac43bc8a3098e300941fa829d245522e62ee88b90df92f7e5ef8a8486bb0a3c355867707fe0fb400e83b9004a0d7431a857f253a0934038811908ba31c40aa8bbf127131c61fe83ed2b2a1fba5efcab50eee2ac21aec3f507da0a3c35583bb07fe00ac9998677278248f401c8c5b00fe1f3490c87cf105224e438e8ad3003a00bc0aa835d13ee33a41ad833920d241ac5ef8447023203aa1aec71d15a60b3493395a506ba1c2c633cabb0ee62ac262fc9ef0eea27f262ecabb0ede2ad262dc14d027241aa628c33902492dd61948b74987b294423f8a4098730ff41fa958f0a2d30d603880870cca258a60ec20f0b612b4e5698c2f183930ce36981fa94c700941fa8a62985f027c2f68035184b02ac0634c1d95a6) (q (ReplayFast.packedGroup 6 0x15cc1ff83fd07720c141bd83750e364a722b9c2d3045e17642b1821d06ba037400e8025074e0cac03b422f8ac6087463382d30cd20d7406e8df7045e15ccaa989de8ae70a1c5d689cf1372073487f80a51e8d0c261698669007e03741178563043a0d7456983fd07da00ac1fa86290c42361c47c89bb1cae43fc8828619075637dc8808533004a09bc4d1898f035a0ddc0bf42f585a619a406e835d065a0bd4314965d13be2eb44c742f581ba0cb42b1821d003a00c4169803f0dce0c24943884b0d9a2cc4334835d074e59741ba89df175a273c4dc82f513790c2606e835d0ae50b4e06e83ff07da0b4c31a857f16c60c222b9c32d07fe0ff4ac68dbb074d0c261ff83ed05a618d42bf858101ba08bc1ae8ad307722f7c36187c10ae60c2494e457395a62f7c1d5924b036a15ca3e0c0dd0ac608741ae801d004a0bec6e683ac86130ffc1fa8305061234b4757828504de2752361c0dd06ba0be4178832b06424a1c2b9cad317be007401792bf01ca1fbc1f1893885a726b406e836506ba03746fb8563043a18bc12d89810c1a0ffc1f683bb0062007401583f5076e17ac71d85b129560ddcb2e89d705e20c3c1e0933313ee2a641dc81cd0d8615cc88088890f820b4c05d844d14c21b4422f4e3b8ac60874317825b01ba0d741ff83ed0776007401583f5005e0dec38589d7074e319c178832b26664ef40758a9913ee23ec53081cd1b65384600e8dc9804a0edc6f94d8780620074ad040dd81ba26641ae825f01ba08bc2b18d87052627026c3cd8703de0ffc6e483ed0c6a373c06e8d8703de28ac2b18981039618342b98a2d11121ffca028a35063a53da6e7c3bb076e19546b44dc981ba37226c3c563043a0d74018801d1b0e18bc9404d878ac6087456983ff07da00c400e8d8703f6319c3128e931901361e1ae825e9757177403b42f5839a33c2172c33920d108be06e856313020d741ff83ed225e373c6c386350cd244a411781cb05ca28ac0e689e72b4a358401283f51c990b961ae8981225e0ffc6e783ed1b0e18d433482e506ee0dd44ef8baa85cb373c6c3835d130244bc1ff83ed0c6a08bc2b1866913ae0e9c17a828513be2eb44e781cd137108be1ae8dcf2252158c10e8031003a00941fa90ed03f608bc1e089d72cba0de404c8efc845f373c4c080dd0ac61834515857311121ffc114c22f05ca08a26c3c0dd1b0e37244cc4d879b9e158c10e835d006200746c3862903f243b447c89ba9b0f0d747398e7707560fd41f683bb07fe00ac9998dcf15a6361c1d3837b06ea38426c3c031003a0cb419083c11b0e43b2708c3ff004a0fd41d3965d06f2198c04c8baa9b9f373c310862f1359373e1ae8981225e037456989f31b9e3844312899c9c232b4c06e898106ba44bc4f98a4d1b9f0d744c0912f15a617742ec8bdf0ac608741ae83ab003a00946e6c1b500e127ce50f8dc10bba320206ec98106ba2b4c1c589f31c2244bc06e8dc1190217745264dc18bb2175c45c40dd8ac6087400e803101ba07ec0e58e1113e6260418b860d045e1fe4a0288711c8615cc55040dd9c220d7456989f301ba158c10e8dc11c7656947218abf1b9e205c6e68a1a9c9b027c0498f589c872b4c3bc83471bb238fe40b8a169c772b4c4fd876f068e27f440b89e29c5f38bc5638775151938be3bd876f152138963bd877d157d31be6378abf0efa2a32708c2970ac527ce4c0835d15a627cc6dbc38f225d27ce1ae8ad31b6e27cc16286d31c224a1c3858e219c4226c43148ab09c431dcc6e789b69c230e3c73b49f386ba2b4c4f98563043a319c6db835d15a60ffc1f683bb00560fd45c1838f1cee43b49998d87a2560ee42988d87160a00741dc802f076e03ac076954103622a245ff8df988f629b26c3d12b08b6361c7f64db78ac608741ae8ad307fe0fb41dd801d077200ac1fa802f0dce1b1c0ce940503260bc4633933308b203ac1c7912b1fda43b46c3c44d059e27aa633c031003a16040fd48c3918625f24f9c38f1ce5230e3ba89851a4226322b1cd870ac6230c0ce940505e20cc44b68db7068625ba2b1c8c31b0e27cc2b18ad307fe0fb41dd83b9076e319c6fc8d2123b20e1431c85eb29b64fec4118e030efa2a142808a7308f6383e37f8a609c07285c1a189f89bf32b4c2b188c318ce37e470189890bce2942701c773131a179c52a4df987fe0fb431c8dcf1561319e4618d8715a618846338d870ac618341dc86e90e161c1c94e48c39186158c4b88a310bce287a6e4c62914611bfe36886fe9b0f230c2b18ad31b92361c6f5cc810bce22e26eccac30ede2afa6e4c8c30ac62b4c64389851a0f178c4b949f39186158c1ae8ad3004a0fd4683897112d627cc4c58dc90ef626144be86691ea637624f9cd07130a341c4f94dd981322eb26dbc6e707fe0fb41dd802b07ea1c449998db69b9f1de43b98ac70c522aea6b0cad3147228d43b58777147a3d4c5134d079186158c1ae8ad31ac2341c6c38d8f13be2eb26c3c3ff07da17942ef8634975b2eb4138826f1eb1358691e8d6115a60d744618d869b9b0ce482a4d93866206726c3ce1f1b0e18a46c98a309b4b021c7ac4d93871e415419c8a129b0f2d3c4ca4d61848e158a5d5cf5922664154138833913792e0e1c783912141230e2b1835d11862e0c5d5824704bd341e1ff83ed07ea19a433085cb0c69) (ReplayFast.packedGroup 6 0x1c4462f834314162cc63ba8a1c954b2a945298c2b15692a964f980dd15a6273c04747c193e6153414480c101ba2b4c55287c11b0e2cc46338a989b0f32046438cf115421de454e4cf18bb6161a552c3bb09b22a948448c9194fe1df454e4aa5966229fc3ba8b8f15491f064f98ad30f822a843bc8a99153a319e5238c2b876e2f1e2f183dc8f83030406e8ad3166232041f287c117571c8c55f47c195a603744f98b31043a0a243bc87c1136527ce06080dd15a60eec5d58bc70b16161c36789f2978f153414480c1178e30ac51c84d909b6289c5108c6712e225446484c67818228ac06082890a9a30ac51c84db144213645138c91175603046158a390512153426c8a2718ce279c0e680dd0d8e1cf43888cf11401319e06080dd15a61b4cad2873d146a1c2c3b88a3c985703746158bc7818228c25d5c0c101ba2b4c6338a39139e03045d58ad31902361ca028bc69b0f00c400e91e498cf2eac2a682890182136426d8a27144228c40608031003a319c2428a3524aa5c02633c0c118ce32462428a3498cf178c50f4bab8a9a0a2406080dd15a60eec5d584d90d9e1cf451385850e1628f43b88a310bae28d25d5c0c101ba2b4c1dd801d004a319c640925d0d9256745d5858498cf030451c80dd18572b4c4e7c72307c9153606080dd0a9a273c3a08a388bd317a450f4bdd8f52288a5e3cad3006200744f98a1f0bd207ea2a6c0dd15a62f1c2a647a987720edc6df454d81ba1d043d4854d051129d67128a8d036229d447f4b7d95a62afc3b98ac701820eec018801d077207e40fa86d7249a2f7450d454d93662b4c55f8773158e389454680c1190200941fa87c1055215341c2865904163d4c049828a8a9b2b4c0608c810f820aa455f8773158e3894546802507ea2df42a681a72456259414a8da48a9b03045d6800112ca14142a647c195a62afc3b98ac71c4a2a340608c8101ba29d447f81b1175a1f045be800112ca0e1c07d850503011f0614f87c0975b00941fa8093245619647a94a75821a26024efcc8114ea260415482688f531ea44ef8bf92b4a2fe45d689fb01ba2cc4550898b039a30ac199870114a630d62f18ab498570ee46158c338d961162615c8ff003a00bc5348ba31b652cc61dd8b3097f3037456983bb07722fe40f786c913f616142eb8c5d180349346004bf980620074a0281fb175b141c5294b318d92162a4efc9b30f5303743a042898f520a224e7c0dd178e2b4a000c18f010e00023d4c0c1123a2b4c2bf87a9127a1dcc4a289390dd21c2c01f9287102e1b4c48c834312291ea6060891d0afe037456987a9125a1dd45c789448f53030448e857f256e237c269892507fa0fb41dc83b7264e0bdc97d847d125115fe56983fd07da00741dc802f128213943bc893d0fca5014365857381ca1172144c0dd15a61d045e3894081830a244e780c1035a06cc1178573102e24e44b18a1302463c7c04e8087135a415414e89d48ae7273c06081b5051203741dc83b70ae61d042a184d308de298447d847d14e515ce4e780c105120374569857303660fb41fe84e50f52158e5588abb0ed62ad2060c28915a6158c59889df0afe03045428abb09b61db455a457f851203742bf8ad28183273c2b181a507fa0fd459889df0a2606bc144814f0ec62a144b188fb14c227dc55d80c109e64012598c2890ac603745698bdf0e82136c5428ab1090a29824efc0dd171e0cb41f6828915a60ff460484dd0ae5158e59889cf05120374569801d005e2a142b180e501da277c3f286d10e7a1c2c5d645639662273c2b1801d004a00bc19081132776505a5d6cabb17331dc45584b3187fa2cc406e83ed0e82137c5b1c6d107721172598c28915a62f7c3b18939156a0d544fb49df95a6007401780e501da06d43f28bde939f0a244e789ac909700c400e832d1095273e1d58c710ac616cc0e449bd806200743678c3293030074012807091130ffc1fa871f86ee1c7a3f7c01d004a01ca361cc390aa10a2614485630d860eaa3e0c6590d051b0e2d9802507ea0a9491581c88d5b0aac1d542898ac60374144832d0b9a1ab4155958d2cba0f4434146ad8ac60a242f186e7007e0074356839726411ab62b182890b9a0cb4ac6965d13be263c1e88bac85131ab456986c313be08bc1bb89b113461dc41448659136d1b0e356856315a600740128f13055a19c41cb89b1051237344d142898ee21ddc4db828913651ab615580dd04c9186628292488ac70374569856307ca186415586ad065a4a5c39189b28d5b158c30c82ab054a00941fa922b01ba4a9c35689b119221b0c4db86fb87760edc6f446c381ba158c3568619055625a456983bb0ed61dc44d989a32b6624345cc85bb17f2269a356c3bb076e4a646c082ad0cfd158e30c89ad18e20a7415380dd15a61ab42b18ab50e463dd404f91788ac70ffc1dd83f5076e158c55385a90cc61c2c5c7873d0d9e0d72356c619135a0a744ea8c71054e00740128c351ee518661db801d004a3c4c4ef8e171be515fe3a08573978e2ad22b1cdbd1a522a64364887e86bb30ac54c40dd81ba158c184c21d1c210bd60d7807085a70b4c17a8a910ed62a3217ac7710eee2b1a169cabf15861db4544422f804a0fd435640dd86120bd4169866901ba0d74569822f06420e9cb2e837b13be2eb437d422f81ba0c24169803f045e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c42f18a52826302645638131155622c4529850713f62a84018801d131607ec14641318b9a1bea07ac5e315450266569877b013203d471781311c721c5c1a38a0a81eb02641a98e430afe186453a8c2b1b9e29543d48e390d261c0c38b959d258625cc51f8a4711de29045018a49062e081435e80f50dca10d415f83610489186656983bb07721b242eb8bbf18b902661a98e4315a602645be857f1866186462e8c2b14a918661ff83f5076e1ea430c8f530c2a1c0c54d888d0b8e175c3304a9b87ea2ff461585d3153522363208a4d12e628fc5238a411406194c35e8435057e22345244c338a0e295430a8693258629325becad30ef62df204cce4315a61dec04c8b7d9c5e04c44f88cdb186629fc2ebcb7d0bad336e56981310bc6290a619c56112fa00c400e88b10df607ec4f7828d1501026604c8c328aff0ee43658a970afe11622ebd25d0bae35ca619ca751c852efe9268347142529d6a02808e81330d4c7218c2b1242390c6158a7501312df63128bf8952f0ee426a8c32813300941fa80990716270c000895694eb390c6158025003a06c403949f387760edc524929512e51cee04982868d4f08045698c8107760edc2d88aff040e08146c78c87070a38a230ac387152d117636c845e8513298406189f681bb1cf451840c181820a240a381391f69030606e80c1051204b400e802f01da1f94072433f8d961172098cab50ef62a1206ed40501830a2406e80c10d4e03040988615067e27cc16286d31b2d18560608ad30ef2030414480dd1b6d0306144812d01ba03045f880c1146a04c45528d970da629d219fccdb14e904c614480c115a60cfc51a8a3d0ed628e430a813116fa2efa098c0c1067e18544f38a3515a628f43b58a391b260a24096801d005e134c07681308c2b2b4c060833f146a28f43b58a3919b6185219fcad3051203746d982890d4e0376144812d01820374569801d005e205c6c9833f164a1c442a6873b01da27cc4e7433f95a6030440b8d93051204b406e801d005e28d451e876b14721c442a6873b13ce03b419f4d939b264c126dbc34514352c966ec87790ee62b1a30ac0c115a60b143698d97147a1dc4513828907720edc5df8b250c2a134c2a188ed144211bc23e8a2299b703742a6828901822b4c3a082c50da6365c017812d003a36dc51e8771144e134c073811919b536de16286d31b2e36ce3b98345143929d6144812d01822b4c00e802f076e29d407680e50da218245be84d317061df46c98d51950a3246374870b007e4a1a5c1ca2308fe289a5bec289025a007401780ed15a31b441dc845894eb030406e89f313ce0cfe3a0813195a603041448a75147a1dc451384d31442030c1a48a0127f61c4401283f51f6a0cfc098895501323f24783854302ce4012552c03f146129d61a48817140127ce56983b90ee627cc368845c93e703743a08289025a2b4c1fe83ed09be27cc1c8834f068a3f244fe89e30a8649224f9c9df102e0d144f180c31409277e53580c313f9273e1a789f88d4f0d1450b46158da651c22a6c6d3248d0a2606080dd15a600c400e82890a9a27cc35389df139e185453a84d91b261ba43858aa5151236ec01f928724de26f40fe824104c92a9656980c1051215344f986a713be273c30a8a7509b2364c38586e90efa2a1401f9287137a179c5214a75806200746408deb1b8207ea30ac9cf13be27cc06e83bb14ea1614367861513f20d4455f461581ba2b4c4ef80c114ea0eec2c286cf19020f944f98c6f2476158435383b70ef21dcc4d98a69158e079c37d8615190e2eb457f88990b7220fc8b78f7308f6414a53ac9cf13be1a9c4f9854d0512030406e8ad3006200740fd81fd154a29d43be83bb076e4a6426c8c91150a2a0415485b51b6d2a964e786a7006200740fe81fb13be27cc2a6828901ba2b4c55284d9151236ec1548264954b1a9c00e89cf006207ec4ef81fd018203745698a7599020aa434349cf93be27cc2a68289018203745698bab19020f9439189ce94c70eecaeb49cf939e2b4c4ef80c101ba0a242a689f317562b446438c6f19021a9c55f8b7d0ee607bc5638aa1175a16ec95349cf95a22b4c4f989df01ba0a242a68bab018232043538031003a16cc55286d703f2273c53a8b8314c607224e7cad3051227cc4ef80c101ba15345d589cf19012b4606e8ad313be0a242a689f317561a9c0f18ad113652a9614486a7004a2b149dd49df8d4e0374018801d154a277c600d6e917f30eec36485d70b09277e4f9854d0512037456989df09b22e3c39e49df8d4e27cca0289de954b50144f889f3043a2a9435389df8f82023c5fc47c1806200746a881fc8d4f1a9cad286a713e6153414480c101ba2b4c3e087791756277c4d94bab97562b4a3e0c6a713e6153414480dd15a61f045d5c4d90da649e46c947c195a603740608c8117560f92353c0c101ba2b4c3538db319020f945d586a70f8215846d982890a9a2b4c4f98c6f09aa1b6c1dd83b90ef21dcc4fd8c01158d36f65428dbb8efa2ac26d9cad313e61a9c144854d09b2136c6d2877d13f2364c1a18e3e9b4b2974544848908f623dcac78a6c9b27364c54887731511364e3be87751585361e4be877513192a966c989848e7b2aec3ba8a848d4f2a9436382890a9a13644f980dd15a6361c353873c9b0f1b1c3739287171e) (q (ReplayFast.packedGroup 6 0x2640798a350eee289c07a85508357059c48340f581322b4c51a8777144e03d44f38315057a089c51e85010a0a288c4aa8c0d01ee026451a86df15a632041138a3d07760ee438b924d291238e432086531b1e2bfc1b7820705de2244a75847b14561b5451040f5844e026451e8ad307760ee4a028a350eee289c07a81ab249a2fc20d5c09901e6501451a8ad30eee289c07a83fd07da1b6463b40f58132089c51e80f5144228d43d48b1e81eb0ee407184d508b903ce04c80f3045e06ac5138a3101ea0a2e1998a1f0bc61c0207aca3111da03d42438a2081eb03d450f41ab844e02641178a3d01e61ea451181ab048a28840d8828a835708bc04c80f3048a28841138a3d0f52288c06083fd07da007401283f5005e247427284bd052250143ef81ab13ce03b42d9809301863c3404e80071fe50a46510828b88fa23b2117c0f3044e0ff41f6822f048a06cc27281b3005e00740da80e707c61d8c4a28915102e0d2c48c422f81e6089c11782fb06f60dd421a8a1d0d9a0d2c4fe422f845e03cc19683a6845f089c1178abb072e03cc196828b29e226ba145c22f01e60ffc1f683f5076e0a2c14e86610b8e18d4079828b054e212c133428b851603cca0287c0851703cc19695a5051606bc60483fd07da007401782908517089c145422f81e60cb411383fd07da00c400e802f0bae0aac15687fb045e0a2c604829181d613740aa428b8516205c4db422f85560e5c0d7831a81e703cc569822f17be158c0d9881712720d34509422f95a60a443bb822f01e60e5c15589a303660c6e603828b921a0d344ca40f3845e2b4c14887770dbe089c04c83bb004a320451e8a27051623b418f831b14020afc0798d61070e141430a86410cb2194c338866d2566060c3498d8f15fe16140788369040e28ac177889129d503ce04c829115a61ddc513828b11da0c6c50082bf063e089c51e822f051e1b7c4aa80f306d615c4353836b01e60afc18f8c81051e1b7c17787fd0bca17c64b882a91331179618f86f1045915c664086410cb2194c6c78aff010e54d218dc227013228f492485010906288a145cad305221ddc04c8a27044e28f40d88817051508be1138099045e28f440b8099045e2b4c1488777144e089c51e828b036223b42418bdc851702645f8422f95a60a443bb802507ea0c6c2b8822f05a62f7c49681a512ba024c93d8a0b1396021c4818293251e25f2117c6df044e06b40d981b5120a251449c891911be0dac145822f057e0c7c07986410ca6244449a8087040e20844078893052653ac48689091262176c3128b608ae3089c2f281b30ae225122f2cad3102e0b4a18dd25f063517361ba89d68637089c1a68a1d06f6275c1aa89e2851706d400e802514bd08be1bd822f036a007401286590516082c03841238246021c6ed4291844e026451a8ac306f60a4419083a7013228d41488321058a089c561837b0dd22b4c00e831b036606bc5ef82ad27450c6e1138ac3127a205c1a68a168523026451a8ad313f20c6c14881b30aaa2f7a18dc9f9013228d41138ac306f62b4c00e802506362f7c947934f074d15c61bd91de863706cc148c3551279089e113809915a60a443b58a350e8e158c169831b15a61dac1d58555855626c218dcad30ed606cc49e834d24be285a148cad3044e1d1c169809907fa0fb400e802f14720a4418d85550ae206cc27289410b2f039c1f1457195a6089c3a3856305a6026451c8571257e0aac4d9457195a6089c3a382d306360ff41f68c768aab0ff41fa81b500362ddc2a8431b852200740128311063658ac039443587fe0ff418283750be10c6e5698747044e0a441888563003a0094ac14311877222ba148c22715a61d1c2b182910622179c6cc431195a6089c3a3962b1b310a46708898b044e2afc4fd86b9062a026451c8ad30e8e158c2d98291154207346cc85cf15561554a7b87f70ff2222c4388a93116615c44ee86410c1a0a943414291844e2b4c3a385630bb23662113cad3051a089c148824514c2501418d89fb0d8a48cc6fa85b30622294a18dcad3044e0a441228a610d7a0a349198df50b662934188c5070ba62b4c55a86e10e0a27dc54c8985154e0af40e68555040a0c44ac78a73086a1f0c44187230ae10c464fb831b11f50a4655a876d1509089e14692a314a6175c633828d25462b4c3b682271486091451f422795a61db4146832d0dc20ee41db8a43246616cc2e685e5149225cc102940513d20af418881cd044e290497d958f185a03c4477895706260dcc4094227839a0c441028ad30eda290c14887ff08fa089c477828f0be50a464498a9316fe270a146c099146204c66158a1e81332b4c04c87470ede2c9462e8c2b14a502661c58ad301322b1c0988c81157e0a3455082910b6616d437d8afe852302645638ad3026231bc1c58abf06320a3455088b90f5229e464083b9076e186432c85971b1e224c3ff848308f60f7447f8a690bce22bc64389fb039a0a4230cc099158e2b4c0988c6f157e1ea453c83b92912286c241847b11fe29a4457834313f5165e64086410cb2194c6c78aff040e165a146c38b02620a341b045c5803a009403a457f8b8a1bea1b0c8b915a50a360988ad3071632041db89c88263026409885d7156904c604c81311569091600e83b9005e1f943658c09152e0c9c2b941318132) (ReplayFast.packedGroup 6 0xfc49818547036215fe1f18920886b23649154371807e156410e807b004a0fd44f983710c8219144e187ef162a1cea1b8c01d004a01cc2ac820700f60eec1db929506d2287c3a383ff004a0fd41978371086a48ac3338f67013e453221ac32f1c2a0d444f481e313390dc614a899d138638540f18d9a840f140400e802500f601cc01f83f5040e4a6c04981a907e22c52103c501003a009403d83690ab21d1c194807307760edc94a821d07fe0fd433386810b76480403287ab0f4e1c143b4803f13e629444e182070c8a0dc446b888f29d6291c2bf8583086916ee280832900ca1eac180857f80f60074012807307fa0fb41d28b472606248427183e286e319141b8455986d20edc2ac83dd14a915661b483b707ba01943c9878d003a009403983b714a2290c2428a3f0c1230f2280c3692c550dce1b981990336289a1b9c8ed033e23da1b4c3690bce01ec4ce80650cea00948f6826886d3179c52943619b2a0a1a193cabf16b62a8218dd1290ada452a177c319072a20b446086f30d661ad455040f1951e0e52047cd95245501ee03d808f055a026433d807b047e023c03d82ad013219e415183f5004a48ac07884d11911026604c80651471089e0328227158d03c600e807b011e0aa415183f5004a48ac15683bb076e4a5410e962b00e603c41778cf10cf20d82177c0f107fe0fb431e8d7b05de2bfc56940f187fe0fb4078863d05de026414542ef8ce627cc2688c96839300d4268418787fe0fb41dd80f10d92079c0e4408f876e0eec03d81870b664a641ff83ed047e2ad4553808f156216d454c85870b1218ec36b82a7053727dc1a88a30811f01ec55a823f003a00bc526806f125e26b41538ba314620b7c04741c98c7616120c3c07b049a0ffc1f681870c6a072403d89ad030e2ad454c829b13aa0edc1dd929907ea0ffc33080252456347c1538a312dd6078c04742eda31e08fcb7541c9806a13448c6418780f6093455a83bb135a0a9c5cb8a310dae023a0b4c7d31a9202a47c5407b930201ec0328169074638442d9828f030e1b9c355831b0391061e03d80651c2219ec0c3958f150a29cc23f8ab0830f563c0b4818700f60194708867b0b661da41478797006a2ac455d82ef063a1acc4d2870501f622f44628c7511a21ff4274822d05da1d3218bcac314f611ec53542ef80ca1da45398ab11576258c35989a50e0a0dcc27b8e191179080e1a8834713c505a603d80651c2219ec15b81870b661da414783bb076e05a43d791d914622ac455383170d662694102928282d30a3c03d80651c2219ec101878f0dce1aac1dd83b90dea1abc1ff83fd02d10afe2d98a3115760d9c2e285d3154e081492b818f0676258a101c3bb00f6019470886f5077219ec3d9924d057e0eec03d80651c221bd41dc924d140200945f8834b0406279a15fc0650dea00941a3835106a6278c48c8203ab4a2b1496e41879c2201ec032867b130906064b6835112e103dea8d818081e745cc04f8f6e81e30eec674407b87760edc4c580f1154203dc0c3807b001616dc5558ab50b5219cc079407b830e03c4550807b157e262c0e695a713f5061e03d8abf186a171207bc0f100f62afc018801d03f60c9c36680f70dfa19ec55a41699c961c6a07bc07b157e00c4078801d2b4e07ea078c07b157e0ffc1f683bb0d9203c407b8b970b0a51dc6af40f781e201ec55f80250bba47b2078c07b157e1b241dd801d004a16242ee807480f7262c07b807b01e227741018ab50ed20a3c1dd83b70ce619e433d95770b0a161c55586b1039616e42ac89a481e301ec07b8031003a2ad433c829f0cf6298c0fa858680f7026451c8615013228e41138ac706f61ba407b898b063a1b7c14783bb006200944ee80f3040652243b08a1b0d260afc1b48ab50bde0aac2bf81cb1aee086c5558edf0b7203c48fb807a81ef262c18e86df0dde0a3c55085bb0c322774101865915a60264079822714722b1c1bd8765291213a450d82bf06d226cc1558bdf1ea614044b28a79010e03dc24187bd05de11ec47f87eb0ffa29a40b4807b18060c440c381cd16a519664c5861913ba080c55085bb0cb118664c58619040a2aac6e78ab48c332a844c585bb0c3219663b489cd118a1ff418e828f0459186604c8a390c2b0a744d945e5807a26fa2ebc2cb1ca10b4e17f82d2886b0dec21a45c78f262eb22b8c48517f5158e05a8bea87a701641e94509807e33fa282c0372de502363b6808c81f303e444b427f8f4656ca11ac27f046913563638bb8897b10fc284445d86f659c2032c71d00c9032e29180ca82eb397c0ba406780ce1a721b7c0372c4d0c7e01b9486862b00dcb62405d80ba448a169c2f72ddd0a4609c87ec81eb2cfc91240f380ca026451c8ab5055a19c4708406595a6019418f80f30eee268a079cad30522019407a8bdf01e60b4c18a832b0aaa4b3218fc0f515a60a440328bdf01e61ab2032c0f501e60c7c18a832b0aa20dbc15592cd00ca0de461c436f81ea03cc18a82272a8a26da18ac31f062a0dae00e8025076e560c1ee431f844e2aec07a80f306f60ea41138abb01ea0c844fb834b102e284a18dc02507ea0cacadc4315949a0a4407a80f315a617145c28d98857b0a941d5429181ea0cb4079822707520dec1ba940513fa0d2c50e428d937625a2117c203040a274207ac28d15a6))) (q (ReplayFast.packedGroup 6 0x563c0bf408d8402061c00e802500e2563c046817f92f211fc4be411b876e19d41ee408d852e0c7410082270d6602643b48187003a0094038807500ca01ec17786c90b66173c2ec89a5118a1ff4149808d150229fc1b694f7039a0ddc0e5811b13dd023604c8769044e1acc36485b3134a23143fe8187003a009403a80650bb2173c33a820105de0c7403d8293011a081411581cb02fe098c4d3417f8396026403287950dde089c3b4807b039a05fc1328990811b089c04c808d13a10bbe1008187003a0094038958f170508be23f8a228403089c3598187003a0094038958f01321da403a8065076e14643d5879313920f742d986750cde173c100822f063a269446287fd052e288c5158a2d29ee07344f3831108f62882117c2270d6602643b4818700ca01ec1d8898312f225c44c6829506321c141b3896b0de622f44688ab70e960a1c27a8d0907ca2d742334201844e02643b48187040225c44c6836705de063c4a38347067625ba100c2270d6602643b4807b063a269446287fd045a0804117422781321da40c3801d004a01d403283b71316089c3d287ab157e28e41ee89c9063a0a5c2d985cf0df60c9a113c187003a009403883b9151a089c08c958f14f211fc23c8abf067e29a2113ca8d030e026400e802500e20194113878d157e563c23f8a78844f2a341138a39033e061c4c5829700f60ff41fa8ac7080a041c28690a8844f061c00e802500e201ec1958227074a2a3404c80650f2a2b1c2028187131601ec1fe802507ea0ddc6e9837913ba144c4b28293010e3d82113ca8d013201943ca8ac7080a061c00e802500e20ff41f683f5035206bc289894109c6420a04cc187003a0094038807b01320cac11344678dc60edc8b58e990b26119c3e1436d93961eac4e0408d8ed201946e78a2d0f2a1e9c5568aa90d66269445e88d1011a2584274836d0676283a274c4e909de16ec538440589d213cc27789650b7629e20bfc261134626c44db89cd117a2344046817f12950afe15f840507c90afe2b4856d22c105fe1bc801d005e0c8492582d9074a392436c811301cd01960328187003a0ee40128071115e061c00e802502fe563c038417facd2061c03295a7058a156404c86e107760ee436686af0ed205fc1ff83fd130a29cc5308479150a1e3c15f871a8bab11ec539455980ca061c14d8558844f4b6c113455980ca0c8403d83a50606006c365429b803a0094038811700350606224913082ff061c4c28ab5030e080c14989d506ee301c509817f069a24e20bfc187040601ec00e80250dbd01960c3807b07fe00941fa806504062ad44fb834b03020a4c509817f13a906060c3898482ff0dd440b833b012605fc4e2828680cb061c03d801d004a01944c5896d03020d541a586e48303061c0c080658baa0194558422f866208ba032c6c900f6175414d8065156a15642d989a5118a1ff418e8187003a0094116875b040a2a9a37dc8c515561ff459940658ed232045ef8065044e0dec3d48a790dea120c47f46f5836a47fa372c90912de0dd436fcb4700e11b5e01d946a830306044c546cb830e2602364c01d030e37222eac18705361406364801d004a01d403885dd15dd0a6e0c38031003a07ec1ff83ed0c6a0a6a103c3ff003a00ac01283f5005e0edc4e286890cb9080e4c282971461061e03d82070baa082c2808203030e0ddc01289f70696284c19d817e8d8b4a642ef43618b66334a0c3c1870a02081c3624331804a0fd41b04187830e1834103829b80f609a44d64203840e26b40c3860d00f6078c1344187840e0ffc1f683310c6a18ec0c38323292d061e1f6820707fe0cc42808065053618d40c3820286631b2c14d850100ca081c198832304071ebc40b82028d971754105807b0dad080e1018c1285370a6c2ea820b00f60ca436b807b040e0ffc1f6825f0c750a6e2ea820b040e01ec1ff83ed0536079c31d86cb06521b5e36f8d168d970fb410383ff0536079c31d850100ca1754105807b0dc2345c12186ca8537081c28080650dae1b841ff83ed0c6a175403d829a8dc31b9c37487ae8537082c14d8031003a07f468b83230d951b5e1ff820707da18d42ea820b00f60ca436b95e50dbf0a6475486ca8daf0ca41ff820707da18d42ea820b00f60fd4696929b0d9739ac01283f501260a6496b9131232645e2362c9ad0537078c14d46b99562177e55385b51531061e2ef81868bab081c1ff83f50d72198410783bb076e16b42ea8a4c8d73081c35c89d48d7f026c85246b98d060fd4012922b00f61ae435f809f040e01ec5538a4d07ea009491583ff07da0edc1378f5b1eb216447b185e10c6a2a647b2856d048e3d1235fc3f5004a48ac35ec27104de3d7235cc6a70d634534356c09d1f1d1a9e04f80ab1ecd1a768a682711eb91a0e1dd83b7183919664ea82951461186604f8f5a8c2b027c7b14501956a081e280820714a517be51389cb000225722b8cbff0ae212242438a888ae323dc2b888fc86d317bc479836911e117be2f78369090229722f7ca6d090e295a1b8c5ef06e229b42458a768bdf23dc47e847f11e5041e1fe83b907ea0edc23792fb020e144a2e2c20b2aa516ee1dc83b7020e11da2acc6bf0d6627e21b8c48309022a221b4c47d08f223da103c369076e0f7410385590e8e019403d801d004a0dc437387b100e6) (q (ReplayFast.packedGroup 6 0x24920cdc191032e0de404680c100ca0ee40dc899f0da2351a0cbc08d07fa06441ba837b06f20fd4181815b00ca0ee41db83ab0f460afc2898477132a24345e189a3032e41020c8c15b003a019401281910f461bd490483a68323056c00e802510e6056c0608065032229740cd8a6b04560af41d3422b87420cb4569877114c9066e046819118c60304492815b00ca00943c594db074e52f4115813c832306440cd826084570074017935c8337019400e808d004a00bc1db811901ca01c447c824707b906465b1806482ff1cbc413415b80ca05fc3d0839907461e740c88b4518e2056c19b8ec709a237f4317835c82b701940bf87a10f462a140cb815a832301940bf87a11359056e060808d124a05fc03287a30f160ff41fa83b70336064446f89050c1214340ad417f851e019435582790da2365c11582ab136e05fc0328ad30ee20d942aa822a82ff08ac155817f134508ae0bf8ad3059208ac5cc8a8485930a3c355806504f21b446cb8aba84f3030413c8a6084ff1b1c6cb417f84fe05fa14dc06505130ee437f427f80ca0ee437f8279855603044cf422795a201920bfc0c100ca05861dc8e0e811b019400e83b9005e09e40bf828f02c21aac04684d904fe0a6c17794e12a862c14075408d82fe0a3c0b086ab011a09e403280c1003a009452e84db01b61d04177920907510586046806501820ee40b0417f811a09e403280c107720eac0b0c7a3044e2972046c27900ca03040b0808d02fe0eaa046c08d02c20304032817f8f4205fa046c06504f20a3c35582c905de0a2404683a885df0ffc1f683bb00560fd4182933302a50b260b0806501820bbc164839906f61d0426d8a6a85df0a2404642c982c209e403280c107720ea43c5822714d5058603283b9044e019406082c902c22b4a164c0c100ca0af63d08a608513146413c80650182036c14482bd14d614641fe83f50cca550c289895906ea0644279904114090a263c5954481b7036c14442bf860a0bec57e826482ff2aec3c5817e857b1e745ff427984f20192144c6d1024109e60d781b307720d942b882278da2136c22c417f94c22aec3858b8c82c31dc41b28a6482430ee426d845e818305fc10e801d004a03040328121182a01c2090c06501824a14223801d005e039c08dc11500350306090844700ca007401780c118c603b408d8161177a1e8493f890c82c30584090811b003a05fc10e83b9004a0edc03a8071022e4a8c97d8df915110586032811b0f42007422380c10242318c0bf821d07fa0ee401283f5076e01c40d4811725f6143c96f411b803a111c01780c101da04846318065004a24e41448a85032e12e408d901502c23f3c6f18de5013e2f341ce82791e1903060608227035e0542113c17f043a2602060c0650242030408dc7a10235030600e802f088e03ac0d7832b00ca0ffc1f683bb005600941fa80c10cca0ea41d58093060a0bec0a9933309a104860328121036613640a94121888e019400e802f02424a1411380e70606006a090c01d02fe08742238025005e03b403880650f460cac0da8120851b0874018801d03ea0eec14686cf0b1618844d6429b80ca06cc26c815684530c4c40a8228844f4a143d1801d005e538490e81b501cd081e1dd83b91a6e0d7437582010d9e4942102c489120211ecac78a7a84030eec1db82070b5105fe1ff83bb07ea0edc0bf876904020814113829b05421984126929885372224985422780ca117434182bd0b8a275414d8227057a0fd4012826b24561a0c03289ad04ca18bc2ef825f048e458c7d380a523750af615389ac85372aec3228aa684570d94032422780ca0d945584205840205fc3b48065055a2544113820514a2179c33f86291361089e10083bb076e4a540bf87691b0201940bf820104560ab43b48447044e176c310867e844f00fc0328d9712a20ab419487690062007401783a7044e0c0c11681fd003649d407392bf0ae109860129302845b49cc032422b80ca0ab42238031003a1b3c369928f044e49cc0fe4227855a1da419483f5004a59749158df70756007412895830bce06d408c81af14aa318c3b8813d125908161dd83b7252a3602100c06507760ee4102898d0dd21c2c113897d130a00fc35786c70401089e102898d06f605fc3b4801d004a01c40da9542840b26140bf876900ca08144be822713121d1c11581b50912238a115c01d004a08ac03892690d8508ae01283f5057a48aa113cc2b12e508163b88989130a341c26a4201890a26220c3cafd04c105fe0328ad30f421e8c08dc79d150a12145584099aa62368404f8e7e811b0ca44c0407b852e067c8534065830e0074012807500ca0edc5e38065030e00740128075076e27240468187003a0094038958f14ee26240bf82270132019401883b9153a16dc03d81cb03f622bc1008a65045211e43fb8a89111623443d587930b3228d45618465156d01ee0c3808d00ca007401280750132046c03d8269136108060c3807b05260a5c4ec8a3506ee0a6c5a0417f811a01940c3801d004a01d404c822d023601ec018898315521e9c28085e3145a2a54ad38297057e07ec206408d80ca061c00e802500ea026411680712b1e089c3b486b3040202340bf8205045508b61db85cf07b9081618e82050b720b24116422b950211fc538417f8402061c00e802500e2) (ReplayFast.packedGroup 6 0xeec1dc8ad30e6a1cbc06d85090d5e02fc26d86e70dda030c078834f13da11fc4fc40f1927a11fc49440c393de0d3c49640bf95a603c437386ed017e030c5ff40f181e2041c3768e36820f0194028872f0e6a0eec1dc85090d5d03c606d805100ca1cd400e83b9005e136c2b940db80ca0144397873507760ee416286af0dda0be43738a6706e20ff41f68c15251902f638586c727b901ee105833080a301ec03280db00a202f4363810701e22b4a083c21d011a01943b48d931a4249fc15740bd80a2036c01f807b00ca365c07880bd011a2b4c37c8d9281e319ec184405181b600fc03d808d00ca007401283b700a2365c07189711b0e2b4c33d8df281c700fc0328d97011a0eec1db82a90546254494a8d9307a22b4c33c867b0b0a269c4d8898f135226dc2da864505da4732028c0db00f6023402885f0817b19dc3a0405180ca1b4c36386d101c601444f5848513f10146078805100ca1b4c00e86d1005e4bd2028c0650da2007401786d301e203ac06d807b011a00941fa8107037e0aa4151922b017a0142083c34f121103c607180650d8e1b4406d807b01e22624242897681e3019436386d1055202fc4d840e3811a019451380e301e20dcc0ca892d06fe305450589ef011a0d0c51340f181b601ec03280f113de03dc36886c71b4903de0468a27007e01941dd83b91b2e2a441b380f70d5e1c440bf40f181b600fc03d808d00ca1b4c6cb80f10cf219dc56988b11b2503c606d80650da60234513807b0e8200fc6cb8a9106ce0a3c1dd83b70ed219cc33d87990b0a16a45448a7f01e22a0207bca27051e0eec37586e701822a045448ad3063219e433d83950b0a20b453f88c10325038e04680db00f6019401283f50126038c07b93fb0bdd03de0328711011a25741fa8025012600c400e81bb037a30544d182a9053e49fc3148b5f03f6272c33d8b1d14fd038e071882702a624b2071ca0b011a289c03281bb045a06f206dc08d146201ec07b828f0d5608ac569808d01b6019498d871101c604840838ad1140e11e4502412180f603dc14786ab04562b4c04680db00ca4c6c38880e30f6a1b1c1a28343024224e2071c065051e1aac1158ad3011a1ed43638a2714160d0c4f78345125a3054071810706d108b660a834313dd03de032807b051e1aac1158ad301b61c2c4bd822d01ee2982116c22d011a054c0de811902a908b6032807b051e1aac6cb86d304562b4c04680db0e1625ec00e802f01da06ec13f40f780ca01ec14786ab1b2e1b4c1158ad301b61c2c4bd801d004a00bc1c3822d0ece4acc07b80ed04f209fe5de893884f30094032870b070e1d9c959808d2c4a060a07bc01d005e09fc07b8156845b08b4032807b051e1aac6cb86d304562b4c06d870b12f61e1400e802f0a1609e41bf828b02ae03ac05f8e0285170074017827f83464bd213cc01d005e03b41f1893d08f624a2116c06500f60a3c355822b15a6023406d870b12f61e145138a35090a2882115c08d00ca037413f822a81b702340328de115f901ee046807b01b628c20c8c08d00ca19649fd8a1281b702340c88ad300f6378403280db0a122bf2090c9f7182a038c47d848714c1036e13289ad00f70644569807b00ca1e6411689b101b62b442b840db81b602fa078c31901e2064a071c0e30241064604680650ed20644115927f133209864d1877d136108ae6de8a3083231da404680650d8e06444a8924f01b906460328769011a0644101822b24fe09820c8c0650d8e193c6cb819084c302344cc419180ca1b1c04680c10ed200740128261032201c2130c6c707760ee432786af0e221da439e826124fe5694472899484c32544018801d24fe53d2115c295052e230c4b54227851601c20cfc08d1461066e01d9590832f1bbc04680651b26065c6cb877d154905fe1a18a0a82b715c405fcbff2b1e02fa061ca8908f229da05fc4851bf101ee032807b017e1b443638570817f056c046807b06e606fc71880651b2e02fc46f8107090224a205fc0bf011a01ec1b981bf1c6201941f883bb0772030a0adc0bf011a01ec1b981bf1c6201941dd83b9125a2e54061c17f0d5d02fe046807b06e606fc718806515a602fc513892d0186065c6cb873d12a225f448382971579030e496808d037e0074017942b177902fe569808d00f606fc1b98065003a00bc05f822701ce056c36386d30186364a0adc7751c6201940ad8d970ec6251453589df033502fe046807b037e0dcc0328ad111da247400e802f01ce288425c80bf1f9d066e25c8fce8187007401780ed1b761df46908a65127a27e44ec84b901860a547f94197811a01946a88d9283271ad42da86f2832302340328ad30322364c5528d968323064c032415b811a01946dd8c911b25030637386e91b2501ee032807b0232563c56883e31252249423c892c80f70304037808d00ca209c48e892d12120a5c0cf807b21422b445fa40c180620074012802f0182209c08240c180620074012802f02320f8c082408d80ca0ffc1f683bb0062007401583f5011a056c0c88303060a0bec1bc81970336097c132862f266603040dc801b03f60464037857e818300ac1dd83ff03220c1417d83f507da0194046815b0336099499980c10fae08aa0cdc08d004a056c00e80c100ca066c3eb80730456134c1b58a6084572b4400e802f0b2e)))) (q (q (ReplayFast.packedGroup 6 0x155a0ddc03d059e0d5a0cfc499032d06660208b08832f112c297886e832b215c4019580832719d49f64191888655920b0c6030cee10b45f18d2d0b360582090c12105d1063e25193b8830f070c2fc94a30b7d05fe0a6881a82c30004301842d00fa102458b93fc82b71ca430883df2d1104c634b84ac824310b433486031af209f412e82410cc60ac4385878b24cd041e10785cb24b503de3ed954c81e3100448f40e38daa4d4206ed12d05323d8206dc0db2256113c7f940db889611347f640d7864607a440e40c38186035c055809d216a0a6479b40d78186429446a90a08187026c05480a71eba342489440c18002084c10c8032817f00041c28210811b00dc408407b82ce14946fd406580ae086a028c09b1eb900c644c889d0a2a20fc433885d28424d9423f8430805f00d4893402b85ee4cd2012c2f9060a0e9a00ed499246e51ba000c02b00a200040328c2b003a009495b8072800303040008a51018202fc03d8ad30ee600bc1028a6a805f0304000802b007e01ec02880651b2e346451f847b14810006028802b00f601941db83dd003a0094ac182252b1e02fc569802f000200c418b8773127a0d1450b8e210a9900c6028802b00f601941db83dd003a0094ac18225017e2b4c06187730409000601880010119030e4e7893c811b0194015803f1b2e1b4c02880d700f60edc1ee801d004a560c11280bf120a0d3c4a7403180ca00ac01f8d970da63484028807b076e0f7400e80252b06089405f89b9069e2442000c0bf00ca00ac1db805107ba179c01f8d97137a1b4c2e780250062348410d85c70dd2007403d9583044a023400091eb0702254c61f402f80a200ac03d8065076e0f7400e80252b06089405f803f15a600bc53289250ee629ac06b8d210b8e365c4ac89c70da6021c0768de6817f02340158051026228d4032801d004a030cac1958f144611ec05f40c3ac56023450f40bf85122882015c08d1462019405f80c31562036c2d9807b15a6023400e802b004a00bc1db87731576365c17882fd0d561a241478203135a36e435c40db8b660eec1db86990d9e1b1410340c3817e16cc03d805100ca007401292b717fa01ca05fc08d1462014403d8ad3017e2ac43b98abb018229843d485d481830a6c02840bf817e27dc03d8051011a019412292b714c223ec0608a99149a141c1018985039a08a2060c06500a24adc47d807b048a298436386e7017e27dc04683bb0772497410189850d5608a435781cb051a18bc61440bf80f62b4c028808d00ca0b143698d9714622aec3b9848d156101ee03280510f3e1e6c061807b0da6041c06080bf01ba0c643b480e306ce03c41ca80db01ed041e2c783bb0b6634a435c81e90b1103c641688c1017e037418c806500a21e7c3b486f30d6e0582060c07b00ca01443cf808d0181038e02880650f121e7c55d407b80a201943c4879f15760194028879f01c60234101828f07ea0ffc3c480c30b1e197403d865881c7038c08380f081ef03dc5094107817e0d9c06e831900a201943cf8769076e284c07b8395105a23041b0948e81ef063c1bf896281e30144032879f13ed038e05f805100ca1e7c1a189f681bb0144032879b0f3e2ac2061c05100ca1e6c3cf8ab1017e014403287890f3e1da41dd83b7154e2aec10083670b6603744fb948f117a234407180c3058e0bf450985b10e1225fa061c06500a21e7c4fb87890dd602fc1ff83bb07720fd435786cf135a0d0c509819127f6198c34180c281c702fc02880650f3e14da06ec06500a21e7c3c482010b6602fc55d83670dd60c643b4808d07760ee41db82c50da61abc38187110e5e284c06e88bd118e2344417874b01b619046b4865881bb1bcc35b923114c1036e1ca8345033224e460a88fa818700c400e81fb0dd60144032879f011a0adc32781868183080c41189ac817f023403280510f3e28c2028c08d00ca02fc0608ad301861e6451a808d017e0304569806500a21cbc39a8a2707760ee401f86af0dda08ba060c08d017e0194061803f0182364c51a8d970da2056a060c0650d8e0302061c0bf033d030604680bf032e28d43b480c100ca00740128b8f01ba254411340c1817e0144046806507fe0fb41dd802b07ea1cdc39c8ad3032e030451a93331a0200fc35585e9040502fe028808d00ca0ffc1fe83ed07760ee401583f5017e1da4060838f0d564ccc06184df0da2365c3578d930e22501461f80e304c9030e01583bb07fe014404680bf01820fd41f68065071e1aac999822b0ed200c400e80c301b603c45d58d930e1649bcada40f180ca00c400e802512a22fe40fd8c152b0622c206dc0c300560eec1ff8051011a02fc06083f507da01941c786ab26661da41dc826901b609845a786c70d5e1c444ca40c380560eec1ff8051011a02fc06083f507da01941c786ab266608ac3b480c301b6038c6c980f1055226c45a788170efa282a078c0651a4202347ca40e380560eec1ff8051011a02fc06083f507da01941c8838f0d564ccc11583b90d8e2e3c3578c5f0e220d0c59880f681b756945d540c380560eec1ff8051011a02fc06083f507da01941c786ab266608ac3b48031003a030c4de8d971802364a061c02b07760ffc028808d017e03041fa83ed00ca0e3c355933304561da4018801d055225440718bab0d9e07f205fc05100ca) (q (ReplayFast.packedGroup 6 0x3d1c0e18039072a40fc969939504d6375c78f4395806a3c1c0a3807f0f9e202478f82598672096499b437380f600d401e84f4801b00340644229814e43349178fcc80f701ec334822906e50c76054831c86e7097c4138153167108a603d837300fa10b4114805305fe0bec04982c902f90dce01e83c50597257c99e80ad041d03be4088ff280f701ec01e86690c0603bc1658f1306e6180c33482cb1e2602ac01d8f1d0a9a3d7a1b9c14f08120464055803b1e3a3d1409c83630f961b5c41b8561077e18d422394110547387c07440ef854601ec1ca8f13015632a4958407b807a19a4301807b05963db401e86030cd201ec16580ef1f550b2e021807d085a014c9798d2d057a2c2c72f40ef823200f433486030812053c16582291eba36c47a58f6d1e462c34020813906c61b5c7c887cf0f9615841c78829106e18d41df871d088e03ba03dc07b05470f8c0aa866904be2ce203dc03d00f6137c7b6407b89de1024334860304be18e4028c5610dad00f602885810cd2091c688825b007a097416894c105660ddc13f403d813e01440408f13048e14dc2c08509207e007c11d860308120d74151807a802700f40e1833906e602cc0094051813e01422a6c14d033d0b660218e2a80a31534028811da2e643fc83482e5029a04ac6c487c680a301442a68ec680a3014414786ab010219a416c814f0a9a3a74126811d008604642eb936d27462a2c0db42d980a2153420486030aaa0a8c7378c07002e007c9bf90ff20020b9416c82cf13c115568ba900117ee41a22a6c05101021fc229bc09d0d7d01460408f1300a208ee04e9141228901460408d9f0476027402890a4847702046cf8099047614240a78b0d00f702748a3905900f6031a11dc4090102367c04c86690c0610a41518e6f0a86005c12f823b1b8a18e42e485dd091a37dc5418bf28a130584040850199523c4a03dc49f00f5058604e8ff08243058409044f58b66001c7b6400390d6000cb2341ab8e9e1eb20b1c163035513be0a396e689d33c8c9328f8b0de23e4226fc60d0e0e08a226bd3ff0451014673f84d721e24ffc02844d7839608a402843619d7228a2193c361064d13568268e45221d12b605b84ac89731c2c3c4873e891b1984948828288ff11fc97e4131855604c439f448586b25944852405d838e011c03e805d2d7a07ec10680d101aa0daa0eec8a1085a34b4023807d00ba12140ee82d50002083406880b7016a03541b586af28ce169491f448583f612046ff8dd4890307ec6ff8c2688ff0c0492d929088f744bc14c8f6288f30464a82446784ba08fc02280f51be60be4a164461828e408a047c053011d117eb67869b2d9e0bb4a14869f0959063e08c818e88b3115ca3244338c0619ac32e440d86c21aba203c25d0cda180c07a823f0d221a6c69694b50e7e36b21aec4090cd60d72202c455029e4bfa1ffc13506724bda1fed50f0e660cda1fcc49921b50fd6302963a87db17f4aaa41938a8e19d40c9837107f2068c97940c181821a221f2c3871c450f46059813501910eee01a8f4e8773053c2eb8be4876f3d841648f668763112c7af418f831e20c40a78d8b02da4bea1d6c72d0f5d05be0b79696872b1834426822887231d74331438d84d65a5a1c0c5f923c5004e00983e72add0dfe00a8df286e704d405981c306721eec3f192f686e31cdc4ba8b0c86db0464b3e941086d75a2ca54436188520d821b4c38729550d9e1ac8b6a80d7008c02a806b03e90d86255860b053508a621686030cd20584696822886bb180c9f54359871a0e4406343579e8e00d4876433f9eea00d4898433788520aac193433196ea0eb41bc8ae8864f10a4696920d0535083e107831d006a027c79a431d841e02ac85141ed9da21c8c7fc40318bee103c2b3803123c5000600081ec863300045f6431780022bea189c00109ad0c4600093b28613000442f410980020422182c00111b50bbe0009532841b000410642ed80023a32164c0011a9d019e000806683e700040f942c78002500a15fc0011b690af600092e68557000438642a38002536214fc00108c107ae00081ea8537000420341e580020792019c00100650a262fc85bf2612478a116c7510a95086610e8e1a842314d486e420f841e08b4108420f841e08640e4803b04ba08fc14d866d05120aca14dcdfd0b6608fc01a825d013e3d046f78049002a4bbc2b08841051b20d4ae842198186086401d80a300a610b4915828984d609166eb890684330914144803b014602ac02990af051a210442b829b08664bbc0048219120d0a6e02982470b02573476b80c70a8219d49f683f9052f374c0be8092851b00ec3e4807f051704e44834289815642bc8538291120d09fe11f825d008a16046bc937702364e8a13cc23f006a097433b858129820acc0b291f484c3051c1154245815632a47e3422faad61802114c0010cd21024746857904be532a107c20f045a083c1148dfd279620f43e88363120d0476000824d0c0619b40218d4f0852007c0148071022a0474b0c88cf1c6508b601a92ac845715a436b4229806a572a113c0ab044b22d4853421b8896540469f420f841e070c051821100a6010448380ab0433375c755826b29fa42ba109c56906b1084605590a0841f02ac84742078fd2214a102c49f1c81080e38c83408403003caf641cd84d6) (ReplayFast.packedGroup 6 0xf41ca8f7b0136430a11bc09d1e95086604e8f0a823b031c8a290c5228d02c68d491bd218a46c2030c219016216740308f13023a08ec7a5411d823a084e8a48137813a3e2a08ec22b02723c8c04e905880c302c410c811d0b3a0a3c355813700c2084c2778259046e3e2a12cc03b00fe1f2c41b95e104563f7a11bd1b120f6059caf84213a0d240048ba9513245d047605882190b3a04747a58f8b1f0e084c7b6411d816208642ce811d0aaa08da11dc09d21e108de058811d1e25067e2b495dd05d502c604f82190b3a02c45728f13015615e2058c09f043202c4306884d0b3a04dc12c40618cda109402c8603059239bc01380170052067c08b816d00c1067e9bf8d2d119a38ccb0c8ef6826f1094301866d1a5a01640218119029e40fc9bf8237282e009c01680b50b2d02c610c809f0162067c11d859d029a2b9401d8136833f37f40cf82519e9a121c792419f829a00ec6fe81378456067c78d40b18432027c7a38f1f1ede01641b187cd24321f1c8f487cf0fe600e424c813b0a5e04dc25f8f07088e010c08c903f043a02c211dc0ab1ebd086601e821902c1003616781470019086601e8261007a08ec884919b22d615a40e185e5201e086423c423b807a08ec01e82cb013e0944654821d08f23c22165c03d1975050e0a18eb484c316cc1308dfd22d509862d98dfd197509467bf8e1b1ed508ee04f8f488453496c32f416182c24c8c89b4161815618620a1c09f1b55016e696805a807b050c11d842d02c200f41e28045006a0b1c02983f107fd050e11d842d00a6024c0ac8dd305960edc04a807d02c200f41f88143059205f417b82ff04a20b6411480a704c108a68528229120d050e21a80a721e245248a29129028608aa21ad095219e4294a4690b487ff0f7421a42cb806a08ee0b0803d078a08ec1db82cb0cda097411f82b3057201ac71a809b1b6101ae11f804500d637ba11dc3b702c200f40b4823b07fe3cdc0a0822b1ed90ffe0b083b7047600f40b48ec70ad24d0c36b43b782c20f141ca42cb8a6e0b2a11dcf4b013642520b0c161076e08ec21682c700a65b3c9158e9d1c1a09ac21c423b8476156c1db83ff02c23c4c01d8045007a0f146548f0b0232053c2ac84de87ff02742ad8f1300760edc2cc9058847705842038f13076e3eac0b084071e26058420383b70475085e2a28216876f0584306884d076e10b401a80532d9e48ac13580ab1cee10e470043b78b0a156c789803b0156027c20783b71e0a04640a78f1d067204e403f87cf0f8e1f2440491e910ae04949b78430876f02ac04f84090c82051c78e8051018e0ffc7b083b70946150c7378a15180e264c508862915a90ffe24f83fe80a301441ae458582c2101c78980ab0aff027c8a08f5e87ff0bac42b87e107fd156e0b0803d078a119c11f8478842f10a4301866b1b061d4421982171c4e0a0a001c499089614bc0cb8003097d0eee8349175245e4002130d059228e48bc7f841bb84c2417a0b0c161085a014c915826b077600f41e2855b0b3616142778c53037615fc6eb858a8b3744a421c90588ab70eec0b0842d25e6056401e83c50ab616161ee8d848ab710b4029922b04d602ac629855b028e166c5f385850f9e0f9c40493ac8b37375c824458591764154115905e8ab73fb426acfd91f663fdc243c13904550eee01a8161807a180c0b0866d090e0eec26a411d823a37f4a24803b04562b6482644d58232010c14786ab078a0f7498180791a76015410e82490ab61614a0b814f09aa443483b80390b3304e456c44d5829a135401c812b0f8e20fc8858ad920f10eee2438161007a19b4301809f0776359a21cc03b1bad0eee08c828f0d560f141ee930300f2015410e82490ab610e468684651ee2386c1dd455b885234b411b88cd085209ec2ad45978232010c33685d7036e0c241b493f08ab7156c94840f7859e2f9c2f280f70f9516167b68f8b1c363d2a243c5850b2e0582062c0c9090e03122cbc03d04b3359c1478c531bce09641ab8ca91e050966115807f1e0e3c7c3e781c3101209622c4cdfd22ed16162c2809f09dd161604f804b007a0ed42bf85850b12162e826826120d1162602583b51952004c87f45858016004c83d457fa0323f7c11590008377002c80c81bb20f5058601e81611e26027c0558f630af33d149e5883d0fa215ce1b18f1c8ae31264791416182c23c4a2acc2cd01ca0f7469d4161807a05842aa8f8b1e96084c7c34555813a43c48a282132291058601e8f13078a05840218119029e0f7403c8d3b26b6505a0b0c03b02c23e2c7ae8f4b1e1608842b48c1682c302740b090f104c24522284c63306c30aac93342d18386179203dc773176900f6334807b0b02091c688825b007a097416894c1056609ec13f403d80f6091c334858104b6344401e83c506c20b2c216809527fe014c91593bb0126374c42d81750656116c5de815709eb22141b9c0db17110d8603d8247007a3444334858104b65b3c789864106e640fc00f80492a7a0b3401d84df01563c748a081391ebe01fc1b083b689bf3d7479183391bae04e414a8e3c86e701ec123803d1a2219a42c0825b2d9e3c4c123803b0ad602ac78e8f05089e578405981331d2e20e4086874527760324166953c80f70f141b9807b072b02a4107407b80f60a3c3558035049a00f433488191b52))) (q (ReplayFast.packedGroup 6 0x34b416a816900ca50fc81f416985aa0b14a1f82d7008e0764afe81e3022a4e5c31c83f3016a0c442ac40658422014416280652b4e0b5421286031a5a0b6418681690b4e309a032c05104220b1416a84250c0634b40ba802d016a0c34a3395fd0b4e01920bac07d00a2084416a82c5084a180c696943f008e00cc52283c503b205d2108c4250c0603ec1e982f30706118c1e98603084a0e0c07d821100b2388c1ff43d380a210943018d2d063b0f4c11982431c16221c02c804706390f4e023960703f600b40e280e52bee5102108c4250c0603ec10882f307060f4c231c119036e102e1cd965d06f652aa1f7d65d0cc50f4e212821100a2011c02c846307de18dc0fe802d2d5a0394295806f07a50fbe212821100b2118c41383ef00de2dea1f7c4250c064a44028804701d22f6c5ac89870da20f3c31a83ef09f2152c2058b91173a120c56544f9884a0e0c3ae84de88c7180c1c18e2300a2011c0fd80712d5a562c4138395897e05a21c1c3870706198a1b5c14d027242121b4c875169a2d541a38b4a84230144306884d084a180c696804704220164afe831d816a4d1408a82bb02150846306884d084a180c6968051008e07ec01681c5008e0844afb839484230aecafb830c82f30534b2b40fb80a2101c0a9821102f203ea108c425063905e60bc805104ba19b410883690c6d084653392852a9503ee0bc8bbd08c61094301866d1a5a0a3c355805104ba157c1088583008a016411f8bd903ea0b4c1b5830d0ab603ec07f83d908b60acc32d8c0709f2152c58091751952405a2add2eb00a10dae028823f00b201149a742d380a208fc118c25d0cda0ae2108c05104ba08fc0fb4179884a0c740288463084a180c3368d2d051e1aac12e823102f2084416a9343287e242c0f9421180a2097414786ab084a180c3368d2d0462011c072878729d251020bcc05104ba0a3c35584250c0619b46968231008e118c9e9937707e64d0c01a943f078a2914019817b02f203ec108836b05a60aec57581d9097e1622231c051080e118a2accedd0215155601481f48a9b2cf458c8b2c8a6f1d442a287b48a571b4476e450b9ab235543b98cec89d719b413d94ab0ea6498a25fcb212d662ec2231c56f051e1aac028825d0cda157c2128603104e054c18e8c0708c612fc2c184eb008a016411f845b09f250540fa89672df249d4a2182b1126e0c9c0f983ef020658dc26f44f9884a180c696802d00520c9c1f7862d0eae58f2275c05104ba209c0a9840b0a962cd225fc463097d137e212865d079e145a25fc66d00a2097431b823f27e5118e02884250ade0c740a988270c0619b4696828f0d5609740238463046212fc26f8059047e1e1c2b183c5072a5864014938289bf014412e828f0d561094301866d1a5a0c74118804712ce05e4a1f830708da0b4c07d82bb0422190c0f98aeb1276249c24188dc897f05ec25f4231808e008401680b5046207d416a830d2c324e0a25fc28f0d561e1c1e2840b0a9624aa231c051008e109418e81530c0619b4696828f0d5609749e9937707e650fc2318a4500660f1418680fb057607640384463816a30421e2c047148a0e5218ec05104ba0c721cac30d268a39b21b4c25d0b0607a493a82b8867b551ca8d9306863b19b413d94ab06f60ad2108c4250c0619b4696821104f60da2108c4eb287e468a041c083042108ee7f8813520b1089e40b95af06790746301866b11424cba0cbc1730eba14420bec139209104be055913c81df142c1ec406188c613e2028c0ef014e03bc0308051006a416409790f102fa16748a4822b01de029c0288061006a44a2077c19702fa018403e82c900a210b497980ef02b238245ab8ec5245e377a0cbc05100c2065c84a910d2852413488790ff037704ec01d81d0832f05f42ce805100c2065c0dd8227291a433a113c0410b3a50a4a4691a920f646c409d81d19bba01fa0ddc06100a200e4029842d24563e7c83441978b3a00d48a4914520b244a409d822a82fb014401e910900c200e4029842d24563e7c83a40ef80fa3bb42ce8053006a10b40be4051807a018402880ab0c1a213401a90ef01de00d42ce8e5300a610b403e817da5e60c7491540ef806a43b401d90490a9a43ca028c0a900c200d403e839500a250a4164822680a302ac1ca8061047616740298035085a03bc8548225215615a49e5883b106e1fcc42c82eb185e01440498dd3028e05f459196331f8d03be01c8eed0b3a18344268053006a10b403e92f324560c74077915922a6417c24f813b032d03be01c8569279606ec41d883d0fe61f440e880ee863b306425e831c81df00d40778b23043a397a0e8c039027601fa0ddd3cb10761fcc2b48039006a07440dd821d1cbe3eca1cac061015600e40298035085a48ac7cf9054863b1024301937107b24ccca77825f29b908ee0308035063a18344268061007a02ac21692f302b250a401a913b20ae39e49178eb11fdd01861ca80612686137c1ca84bf078a08ec1ca852b0b3a08ac7c5452b8136137e0308395268601841ca90b5047642542ce822b219d12fe04d8f4a886b026c7c343ff8a6e4cf44af43c5872a01841dbcec71ed90e5611d859d00c2027c1ca80a900763cbc79e890727d220f43e88362872b027c030818c86cf14f429591a485970eac2a8836684c300f40b0423b80c2) (q (ReplayFast.packedGroup 6 0x114121832500e104161d5840b169103fe314862706c207da04bc0fb084a0144301866b1a5a025c022805905ae08cc03791a30cae03fc1a881051b3e4ba2082c09701f6011c3358051008a0b5c197806f00b2468c1a883730e66299c577853724b20554301866b084a1cb40288045044e01641f18c3f03ae04121b9c66b0c0618d431b8e0507e649640f243518cae0f1216bc051008a025c21286030cd634b402380fb0d5205a408b82d725d2006ca3942d7808e05540288045084a180c3358d2d01f6011c04b816908c60b5c3998aef063b0f8c25f821285af016435484250c0619ac6968e05058a1d8c1ca87af24b21d4c03191ea858b180c21281bf87c603541b44169977a055c0b4888500563c420b4c45b06e5025e21286030cd634b402380fb00a2025c399804500b201c41218233058a118c0aa8169037e26d43c594aa837f1ccc335860302d206fc4da878929550b16301866b084a025c028804500b201c41218d2d01f60b143c582d707490b161e2823304860164212809327ee374c16394612bfa38742a591cf0cb6539204bc4250c0619ac696804701f60144a8786350c6e0fcc022805900e201cc121823303ca025c231848d034e0b140aa81b8858b180c3358051048608cc24681a7058a05540db430999a232e41a58cfa858b1e5c94d8662834f0e0c57a409780a2075c02c81e5008a2dbc11982430cd610943018097034e0b145a2879105af0ddc33142c58c0619ac69680510f661d4c1e295fd0202024a0d3c7b70f5a1d4c5a24097884a180c3358d2d012e152c184875109bd057620583a680cb01945a8815d25be0f3c2884165823a0794595411d927e244c1a8891a81b314cc294809f1f25035640b95af180d034659e8b2d068e2cba034c11d2251019681791911cb2472a023c0d90232019433580691162014416a82d701b200fc07d855f084a180c06886290c4e499c34d870b05561c3c388807d003e00a4042930302ca48c402388a9063a475496f8667136a144a023c047004e039c0d381b308fa0c341c4826b132e0b12068c06900a2011c06a80d1081b016403881d903c6052c01940d580a201a416a82d701b2019433580fb039e016406a8548839f06e475b81be81ab19ac01f855f084a180c1be81a5084a0df401f81b701aa17340e786ae863b2964543848911e9069619d817302da073c18686af08d2018a0bacb1b173e2e745d0855d0ba22d0a06ac42508d212a41ec86530a2d034e9a48b2c80d30364032866b00a204642ad80690c524d549188b8c80d30c74032866b01b2156c0ba80510232034c9aa923106820354206928f034a01a42c2d2df18fa310c1a58c4c81ab06cc62340d380b20364981831d00ca19ac328855b025a05d402880470232180c07d80d508c600fc2af84250c563c4c0698e27081a4a3c33391d51152158e2238558881b06f419d817325be0fba069c047036615243ae840d01a648c40f28341147627fc6129348881b03ac36d8e7b004e10322adc051008e036408c860301f6035423180e9088e156ca24809f2d85156e789855980763af2283d081112a46ba27cc80d0957248c4878bb6863b0ffc06c417580a2036408c860301f60354032866b007e0c7460383ff048657f41d3951b246211f40de816d02e911f60d385630a910ffe02c903e839f12ac3ab40ef884a194c07740d9839e036216ccb031c0e356c3b78cee81b3019406c80fb05b20eb646583c486fb1bb457342d980a20b5402c80950789036606c81cf81f601642128dd30789036630180fb00a203540a9831c81ab109477681ce812b00fc21293f7012a1954346406580a2011c301806500b20ffc81f80d501a20b6206ac3ff0c06109406c8383023203ec179840b037a016481f80650ab2156c06a85070a921d7427c8663040609ac162837d0de233e21bec6f1198e0d0c66e42c5818e02ac16240d58c06109494883cf05f634b4028855f0ea6198c1be83ad15da24bc36380d50b0a16241a58ce715c211f4675458995b632cc23e8cb48b0b332c56e847d19990eb61d680b70af2079456b8c8b090631ca2bcca110adf28bc1a189f48ab7180c21280d9070603ec02c80651c4604b4109cf130007000c10943ad875a4fbc3d7455980b24c0c0a94175a5be2e341f740d980b201440328603008e05d406880d905b201c20bac05101f6180c1ff81750a57011c2128d2d08c6016481f9303046612341e78e6d2bfa221c6a2417580a2011c21286031a5a0ffc2318065180e016407d81a5207e59841198283091a2bd40ba44b9986e0a5462c4175897207940ba8c588973284450a8a2f052a274a001c0ab22a6000c82f426d84da239a231cd752d9d0ffe0a9806487df0fbc6628cd887df0fbc1a8834b199d0fbe6578347196d0f4e64e8ca7069632621e2c0a307fd0e5631a863707e60002162d081087245f2108c0950d1505d66228343189d02c60589176819b033406acc2119920d0c66f40cd99f216d467b4065884a180c69680510abe084416282d700ca0c0c94883832b5a0e5405b80d5019a1abc3ac866306ee06dc02c82d702ea510c0f1863f079e532c28b854b18910e560288211084a180c02c8065070656b402382d9207e05d6413817485b307640f1803307e618e20bad5a7072905a60dc81b70f4612e41f7406584220b1402884250c06) (ReplayFast.packedGroup 6 0x1abc000923d080600a401380450812180cb3080e10c72045426c84d306da1114533846b03f657f494883cf149504569218a670af1038631789aa812b000403e80d1078a011c04a866b00a20d742c180450a8e046a06ac52322590256000807d01a2014402384090c06035404a863d01c2078c08a815f818e3094602411580a21d540688a3b11c2205c4ff8a15052a27941a58a3681c301440238409000201f420180d5012a00a402c804503f601c451280e109c9035606883c4812b014400084250c0602540f7862501aa15bc4ff409580a2160c37c802901a2016404a81e9188e205c1a0833b2b2e301c51d86a50606031c612847115f225248db84f713410256b308045207e5052000c0d1084a01641be8051008e10242af860326664e0425384a52aca18d400083c5052e0bdc04a4001808e1024301842500b20df4028855f26664e0425384a52aca18f41ae9359008a59843808001008e080c1ae86db099a131c22b836907de019e07c813900cd03e629c84ee81eb594c8be40d1884a01641be8051008a011c204855f0c0619b412e8035047e2cfc07a93d32a6e03e46e282b102f6160c39893330aa21abc013802902be5864a0a811501a1057e022802903ea52fc192815103160a2c49b415d87820eac73783a681f3102421286030cda09749e98d2d0e3e37142c183a9047a157c178832126b2306400b855481d722c432881f68107020c07580f9204a43320aac16302be3cda0a5cbd517a61dac5e8411d822e006ca7491ea80cb35540328d56823706243db40fb87061d7428b40ef884a11a4254850f2702143400f80ee8107020c29090d481f314b428f90ca81d714f429a852921ad025e5cd8bb10efa2db203ad1730a3e45d2033c1471f85011e02880fb008e160c02c80eb00ce19ac312862102aa0f8c03a966105ba025c1d383750a99025e028858300b201d4b3082dd0abe188c1f181550c421894335803f084a0df430180f9012e01bc8d181030239025e0e781b7034a152203ac0510c461884312866b00b20eac04b96f900ea03e6028804503ea00a407c409780b20114038807584860572033c425008e01442c18045031203ac02c837d0ac203ec301809724ea1c7c0859661074e052c0d78117036a019c08d95fc80cf01142c1818900b201d403383e302d1019e212805906fa019c0b294e88297014402c810b008a10941be84630ac201c40f381db023657f40aa83e31216116c0848f13075e2b245c584831701025e02380eb012e052a0c4caef00b2302c038409782aa01442c180592cc20b742128603012e1094301862f037d052e0758051008a011c07d8bbd02ae06240c8824303b6052c182419188b613d20c4c15700b2014402284250c0601c4121814b03d6040c1ec81a7075905960ef86310c5e06ac0b2416988b609ca0b2c42500b20df40228b6f00660644a1c414b87c624da08dc60d109a3c8438340eb80b20144022804701d6052c08d81e900e1052e075842500b20df40288045008e160c07d855f0c06052c33586250c420eac08c8463207e59849818bdb25364a3c1d392bf0cce0dd48ea81970b09052e2128059008a160c301871f02160464b308bdb1c9214aa085c045074a4c4c6f640eb80b20144022804701f603ac0f481e100e240fc106807d078903ae02c8051008a011c085814b02ca188c3108153023203e401380eb24620d04623416580a2011c0858045084a054c08c81650c5a05a493e82ab2462009c075416980a20114212805906fa042c3018047029653a40a9846301f640fc0b2848d0b1e18b4605821d023204b42b085370e5a05a401384ad287105a602280eb088e084c1de8f1282cb0164085860300a2011c0a5842501aa311a0a5c1e7207e054a085c05900a2011c2c180fb021618943c3814b02bb02541e2414b80a2011408c8bda821701440238425008a160c5ed81190216180c04b410b8c0618bc06a8105904e0da2080c7b7045a1eba07cd4390406311a068c46b0215025e06a8c3e80cb1dac6ac4047808e0554082805101f601640228097008e01940ae822714ce0b7404a814b0d2e0f1406881d9006603e405c830302020e9c0db40d1878a014411382dd0d26299c0228071022e006c1f1834101a105760288065020a03ec02c8045012e011c0fb81fd048600b4328809507c6047491e80d304261bc459d40d3984a034a08ec54d180e0dd40b24065820a0164028804701f60f8c0328763044e0b5c0f18095031208241094065808e0f8c08286290c56014402c809700ca0574489893f023a497c1a5891682bb50e40f28443040602e41b483031691025621280931ba60252032c04707c60414314862b00a203ec02c8045012e072c038807503f600a43ef829f2872080c1b483ab065659740d485f302ea12ac0324105808e055402c804700a2041431b815d044e299a0aec10500a203ec04b84250c0605a412180d5187e05741d5410580b2014402280470c06041411381e314ce01c407c8394820b014402c8045012e011c07d84250c0605a41218105058a0f8c06a82ef1226245c1a1891a85df18cc02881d7084a0794a1c8443026202e45e0810105de06dc1e24169884a01641be8051008a025c02380fb00e205a43ef846306390b5e0288059008a00060f1800101f201c214fc059084a194c14f83d8844f))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac013805101fe005c03e842d059205a402d862900a603ec70b922a80b70004306803d04ae005c028802700b6062200bc0ff0812009c02881070592005c014810927a60572084c60d007a000412b806b00a218841ee8164820f00f400080ff0812014408393d302c1041e306803d0002095c03580ff0e62009c25d86210212041c6fb925b0506197a083c60d007a000412b806b01fe1cc401384bb0c420144070810708f2119a07fc0270c1a00f4000825700a2054402d814b00a2183401e800104ae01ac013815100b610b403e81690312189c07f845f06520cc20c4c42d0c0634b4b6783aa82d31884316818880b710b4301866d04ba09f402d4151807a00040b081510852009c00080510c0619b412e871f1a5a011411f840700c648743308dff03e90596301857d0b0618b4525832682a300f40008161004e0144301866d04ba08fc203810727b607dc38f921c820f014411f804504ba19b4013860d007a000412b806b0212536c90e81f51bfe197c0a1806281c3041c150865e804f0384306803d0002095c035802705920f744cd86291495009e07081650c1a00f4000825700d60144013804502d201f4a14805302a2548c097818b17820fc4afe418b885203fc61384811bfe14240fc4169807a0004013816082a322c492a86c703ee1cfc3198318804f059401e800100a219b412e8035047e56fc0fb8dff1162309c01340e18c1a00f4000825700d6038492a816500a2180c0a8840927a605a403e842d05da0c4c04a84cf031618a469680972d9e06949a1850b06ce083a0c5c03d0002183412b806b00a2102417684cf247a01f4301842d062630fc022824300a6076453382751ba6024c92196c882a3183401e800104ae01ac070925500a2180c0a881970c5202540b0842d1a5a5b3c2a7818a832f0544306803d0002095c03580e124aa01443018169085a02540cb860d007a000412b80510316189c22f8083034a31ea0cbc54f08be5b3c3138d2c831710b4306803d0002095c02886031a5a5b3c04181a50a1505a601e800102c20546070823f00a1038602881650c1a00f4000825700d6038431480fa81c305a40b2860d007a000412b806b00a2180c0c580e100fa10b46968197012a06944e294ab0cba16b414086950d46017439f831302a23edc04b41a5a9b60e1c1c28ae8832f10b4028860d007a000412b806b11624a5ca9e82f7052d064602288b1252e54f419980708317183401e800104ae014430180e1085a34b4b6740e181c205a6118805082cb183401e800104ae01ac02886030afa160c310862d02d210a4193807d02ca041c330820b047e12320b2c6030c1a00f4000825700d6188431680510afa160c0b4832700fa05940b041698002183401e825700d618840b4862d02c20626301842d05da11fc5dd41698c1a00f4000825700d61884028862f25c50596000860d007a095ca0f806a82c754f4b30414ba8520eaa082c153020904be097919a8237359467a87791ac5045610790c28227011462a410986020dec1bb822881831c7c69683a1042102de0608dff016e505207ec0530126374c03e804505ee0c2c07e831103ae4e8a07ac8b107ba19443ef8dd081df10b430196cf08be18ac696406b80a201140358001007a03bc07a8e7901563ad207dc04506fd03d61ee8c5481df01ac070c00104c103461c78308808f11040234095984a4682035c00100a2180c336825d1b5a18dc696857d008a08fc15c80630cc237fc2d68b7903ea0c1c1ee801b2885018e028825d000201aa023c10908ed009e003916e80031674306804700020b2403e8027109a1aac3838e090c8e10e2013c04700020b2402880950e6e109491e87310e72009c03e84a300b20df42af86af08d2515426d84d308aa143c03189671726299c61f825d0789018e3018425000201641be8047012a1cc439c80510abe1abc23484a308120b24013945509a603bc07d850f00c601148f5861300e102560238001059201f420480512a6e0f14023840900a254dc00082c900fa01645049661012a085c0d18830812b39bc2a1840900a254dc164807d0eaa0e9c519815e80030144022860d01a2000417f82fb05fa213435582c716de3b147048daf0c8e060c141894c80030344212805906fa014402280470812157c3018001012a1ce439b873126661abc1d58027005259841d3840b0c4218a40fe92750226053c08a40958002034402c842500a2180c04a83ab0cd61c7c08540958002109402c837d00a20114023855f012a0d746e2858303ce4d6417a8df0812b0144022842500b20df4231804700020344204809518320b6c92f966124660e9cb2e8303081603842f992bf00e213942ba8447015609b427440e180b20114212837d08c62b54789409580020344212805906fa014402280470812157c30184a7094a4d64ab2863d0c6a48cc04a85f3098e54bc038409580a2011c000855f084a01641be9359094e1294ab2804524660344b3083a7060602541bc965d29c621e423184e10db2115c0708c2501e9038627c806702960f4c0438de6812b1294022814f035e133405c840d0db50006068800100fa0f14212805906fa011c04a873900a2157c39886af000200a4013804501c2188431481fd03f20c8c2028a66822b115407340e1884a01641be8047012a1ce4028855f0e62) (q (ReplayFast.packedGroup 6 0x1d94389875f0e860c0c31a86a50d261a8c0f881e703be0afc2178059006640fc05c4051811e0004028402b84ba4b8a013c001005602f4013805d019a057a034d33f2cc101766fb80012bca16bc1c5884f0dde22c443f858302c23c4c0af805d043a025c03480b10d5a1af42c88caa812f036405280ab012d0296218885d0f7e21a42e087830b221c94b4080a51f3102f6000802b004e213c12e839d072e18dc2b080bd01a6035c8e191bd1f2245f42c8804b00764f1a06bc045047e37cc6e3936a81a7009c015825d0c6e00042c1887f019b5914060c3dd1a46349c3b58d24817b0e5c1ce8143008a025611f80168057009c015808f04ba0004143842f1e26057c6b68ab30eca4f84389875f06021c542d7829b0c6202540f18c27012e0e3c4058293193d0256789809501a2025e8ac90c522a50256066811a811f489c07a405d808a54f46f9402b804e000431b92e300561d949f083872b760bcc78984b900ba035c623405d808a00044278df30046505408c81bd0a320174037c69d0b3501762b08431051a215a015d2e301d635b40638001050e12e2013c001005659149198059004e0974143805d2cc24b7c2a483a706ea01bc0f183d300ca309435e91c280df01140e58071207e06bc09e817480bb00ac013825d008a01640f381ef25be1524b308071207e0e9c0d78375027a2d42013c04500b2000401592331b5a18dc1be858307aa152402e823f2baa035c037802707b2496476e92f480bb0114000964500e206bc08e8375072e01741b580d280bb13e4a2490830a520192015c02b0002014412e828725be15245888b65018d0146913803d0ca222c4022805903f6163437c870107b21a5c17b8470807b0fac69e402ba5be152463c4017823a4e8a000c60d0c0601440008017007a1604334857b04ae017403e842d046a34b4041808f012a00ac39983370c662f0418681ff002a089c0fb402b807a000400b80510b0219a42bd860d04ae01740418095012e048421687510866180c6c1808f1a5a553c05e802b16ce2d14a9e810a817b1d4411a934b17820c3204bc75100fa180c2a28171116e08541fe40958106005c02e80010c1a00f412b86690c0610b469684d700a2048403e857b012a04541d583590aa602f40a98827012e2dac29d91a0812f180c0a98827165e025c31986c7064d02f600b80510002183401e825700ba048404a83ab0c0619a4041808f085a34b426b823517820c340298227180e041204ac05d2852020a047c42d05020e42041c01700ba0004306803d04ae19a4301842d1a5a0144090857b0b02020c38f808f012a1ccc39687a30f3a1abc05e83a526260ca419081f70c660bb421d843f1151025600b80510002183401e825700ba04842c0808f0cd2180c21680830e3e34b426b954f017a0e945a28b41065a54f42a5809503a102f630180170cd2023c000860d007a095c02e842d0182020a047c0170cd2017404180510002183401e825702420622041c01700ba0004306803d04ae19a4301842d1a5a135c0288581011e014c1238083017a0256b4a922a8107005c02e80010c1a00f412b86690c0610b469684d700a2020c07f854b008a10cc3da85d318a9020e047801700ba0004306803d04ae19a4301842d1a5a135c0288121046a01f42c08045048e03fc04181150a9e0694a55828106b2315c3198509055607ec9de833d02ae2ef4165408f80a2005c02e842d0c060004306803d04ae19a469684d7046a553c04788a101de040437b80fd0619023e02880170cd2553c301805d085a34b411a80010c1a00f412b8581011e014c022824700e203f41f2922b061a0cccb4a408f80a2005c334805d0002183401e82570242023c6b68094811f017400b8669085a15dc02886030002183401e82571a5a174c089405d800200f402e8603002e014420493c102c1017601e800100ba0582023c035011d006600c804681d7489c07540e38dda038a083c053277503fe16396ce81f715f41fa40e18c82342a05bc97526510216204933280d710843ea405d80ba014400b858104ba0ba46bc8d9109d6005c0288d790b0219a4120825b05d24a14306803d0002095c13f406385c6403a02ec03d00020b4c0b0405b8622060a00bc03d0002018c00b860d007a000412b806b00ba1e2c02d866b00a2180c21688a11a5a2eec32e8dff008a5b3c1e083a480bb005c3358603010a10b4696805100ba183401e800104ae2284b6795fd00a601f403580450e6e024c07e831102a607647d4405d816e01740428051002e19ac301860d007a000412b806b00b61cb4399812f00a6011461384811bfe07e40ee947100e1017605b860d007a000412b806b002e19ac02886030dce1e140228085085a22844e2865d1bfe16b40fd805d0ec502de3018001002e19ac306803d04ae01ac316862f00a21cb439b808500fa10b445082ed00a6117c69688812aca054c22181f3187d0216000803d00c7058402dc05104ba183401e800104ae01ac00b87330cd6180c02d878b073e018c9ed865d295637fc150808480c7005c02d860d007a000412b806b0f1619ac3018bbb085a050c00b860d007a000412b806b0f16180c3358bbb07f603840288045073e0e6412e872d2aca018c9b580b70cbd016e028825d002e19ac971402787560ca403781ce802f183401e800104ae) (ReplayFast.packedGroup 6 0x53c82a81391769033655c836f20a9030612e8743191d00ce00087690036009c3a48529006a00cc89540bdac8a56ec15a4027804e006c000917b007641fc24f8dd702720ce4135807f0f8e47a42ab8128804f02ac01340b9896e0e9a013c01b0002009c01a914c804f006c3b48001004e02e40128041033e01c48b18e8f0d5602f472f814f0232093c58596972cba06da05ecca91ff502e600d8001004a01c487d800119523fec72f8d850466091ca2f83dc80e300d400d40278002009401a802722a9009601a91328037006c0128071012f3e2404e9146812b32b4b228c9e80e3009400d80710e92107404a80970d7a01962fe80652b01025e3b4809d1b5e000c7a5409580e21d24012801b0ed21aac00180950812000412f82870d7a1d0c61d4095803600943b486ab000643c489483b300e210748a28497010b1af4b3b4071804a006c00086b080bb027c7b0402580360004353802500e2017203bcd592c8a33b2038c1951dad0176012800100361a9c04f803d9dae215c3e48572804b006c3b4860d109a000c04f80ab1e89006e02e87f100ba00f400d8025236208ac09c9078804b00f402e801b004a472401e805d0036009420e874900cd009600091bb045604e483f401b80021da414786ab0006006c2048071007a4454887800b0e92009202ec03d0ed20a3c35580031eda45d4000917b0e92108403390fe807b01742d9800700ee000402e87690a5232543a4809f007a0004ab08ab90bfa55f424f8f1e80bb000400d8769051e1aac001805d010a025404b80b9013e3e7205cc03b2d464fa204bc09f1f41025604f8f4e810b00ec01583b305d62154042809f0bfa363478d4085813e3d5202ec05d00ef027c7b8405d8ed210240388c950e92027c02e40718e261d7c944880680bb3dcc3b480258de235bc91987010ca231b415b401b80361da414786ab000600948ba91a7221e4b7c392814d089613fa012c01b0ed20a3c3558003004a01743a4841d218a3e1c88680678bfa09c49c98065915a192a02ec0250036014600090c52359009600d8769051e1aac0019173004a43fa01ed6452b764e52019c7250a92355c9448d588037000404f801b1ee23e847c9803b0826086a00dc09f0ed20a3c3558003003600ec0138f4d0057067c00340278076596a00dc01b01e6009601c8fae8037027c1ab40038056057c022802b0036009408c80030e621ce40a78d8b01321abcab281c70f720db426992430782073a001c0250232006c034802b00ba2b0404a881f00060b542a483a70606073cacd8c488007046403480270a92000a013c2472a7a4eea001c00125122abc5d38ecf0c66009c21780591e264b7c9818d5519ae330c1e691d30692000a013c13105350096012801b007a01a40158001050e009c5608033250a134c26c81ad036a01440328c9b1796048c65840658692337466a848915bd01465668bb109122e22019c001251201a49428ac1081201145578ba70c3e01940eb8051099e136c0d7829b085e0164019810311510196022953d00e206bc028c07b00ce0142013c025003600f420480690056000494480770992009c53382270646007c032402780ee136401384d31e26021465c8349247a3342042c38f069e4ac42278cc0804b006c01e806900560004944862f247a025c94280250172021426c8b39188a0d2462740858e62559439c862f17b21604000857d0b56186c5578085085e01640f58103087a20ac1eb40b9808a07d40118071035e06d403d80f900a1025e3178001050e01dc25c8f1309b24ac4013823b2bce4e148ae403d803601a40158001050e4a2404a809704864b7c2a4803d103e0e9c181837908e235646518bcf1a86021c27b8fa104de3d82058c09f1ebd025e034804500024a2404b85eb20e200f494296a503f5025e034804500024a2496f8549007a4a14a9e81fb00e216340d78c2708c22e6a04ac01b00d20004944862f0a922e9a02ec01b00ba01a60348095048e0674a028162812b49540c84069808a1604317925d252e22c4034407b9736335c1a48cc280ef142c03b877d0eea35ba03bc50b19fa1dc467c40658002016400a842f0c3e0a6a02ec001251200f2015c25d008a00040158397047e01749e682b280bb0e5c1ce809480a32ec43b88bb4807b4b7c2a4850a804f2ec403d8b6c8037000400d858100a2102431a87130c0a100401e82e902be091c013805d0bd635b46fb85b080bb0114a02953d2cc201c46049595264d014600d800105d20a1c028964502be091c96f854900ba328c1498c2280bb152496f8f1300ba34546518d5900ca174c3228d5280bb4554862915c80a3006c174858100020a1c0af824725be152458894f3280a54f4b30903f1812338c5b280da804f0f6c02c8be9008a091c03b8be1023e578c8e8401b804e102400080512c8a017400d815f004a029404b8b27018102962048401094e1294ab286348037014402e8001004e02946fb840900b20114b3083a7060602c403881af036a006c27084e3174a47bc1fb83d88163079c0eb803d0c6a0d7c2939664814b37dc00084091b5a18dc779863b0afa4f7c303809701c601641ec409789ba06cc272405d80a20e7402e83dd04ba011411f91fb08f2505202ec25d00a236b41cb805925ba0df408e40518056057c0138409000201446b68ab30dd2))) (q (ReplayFast.packedGroup 6 0x2148784033806644a2078c08301f203c42a3873712ea02747b68daf1f1e3e2479183b3161a04b40a78f0b089e0f0c1b785610bea4fb207cc0f10a8e102439b8975013a3db46d78f8b01f2029456a40f99eda3c8c2438f4a81e3020c356809d1f0e3db40198f8881db03b48aa40ef9ece038c8314091812209acb588d5317ae13cc278864d25da5082076cffb1dc2457200cced91db646dc8be91a10106470c8de85910332445c022800300fa014c06996611be608745798233119235ac96b856117ae024c9ed84f703ca075c00c8d4a80e71cdc2048ad501e21b5a028cf5d02ce4162004c05100120602028c009018e014407680c31e2603bc743826918ca0f6c03940ef9e26014c07785472252449c07c80d508ca31e413493bb05c2350a07cd127076a014c73b86ab225e01cc02280ff2cc237cc89982330bee164482a92d7071a4f3a039d12f00e643b2077d129082244ac24b851d1cce05fa076c00900a203b414c803b013e3c7409c82c081db002414c83b300a23d7420f83e920b1015604f8e9117510026004848f0156002402880ed22fa01547b680c31d3a151c0518e8701fe45ac239917b076a17dc07782471cbe4004079c36f20d103be743916b076a3a7407f917b00a659840228e9b22ee37cc2c8823315e64b5c6a9969717ae09ac2769318814743fc01c80e320d101ce2b380f280ab0204789800980120a64051800901da014461285470a4602f2004c44900120a641e2400985323014076829900a203bc39580990012091c00e809d0ad500762a3924300aa40fa004c09d1e96002402c859d07b63e3c98185f7003a3c2a004c09d0ada00ec0b0841700e6485c36b883b10661fcc41f83c90012074c1aa961a81df0a6404e80ee81e7161c07940ef9f16159444f86d681db03b4077848e81eb02b44ad40ef853203b468b401d889e0072076c0ab01da0a64077805081db03b4028917322d6125c78980c301ea43fc01c96411cc903d68b58e9d01fe45ec36e87c72712400408c8d85020e0f72076c0ab01d903ce1318c8281db014407680f3053203d207bc2210fe903d604e8f4b1f0e15b436b813b1e4503ce395805922e63a7478990ff0186109c46580391ba605640b59069027648bc03f90010f9e1f1c72f8e4f0fe647a410e9177024e159c9b940ed81da0a64077c09d1f0e112c28d88951e4503b67898e870185039602f842728be5a7cb328a44817b099463c4077a4b201dc076406380c6465a04bc46515e235342448d2a812b46a4171901880ef47bc072407388ca3dea038c14701ed015602b805525d101b6029807280cf02747c3405180a2019c04f80dc80cf02ac028406187f2520c2614051a2ea0a6404b402b84be18da013c02b004e006c02890cd014e451a028c0a9003600ac01380ab215100ae013802b00a2026c01a8f8880a302a4015c01b004e433404f80351e75009e028802b08120184296802700361da400080670e920eac1ac806d00ee026c03840778ed233f43b293e10e2602f2038c76906b20eac7ae8071000233cc3b295bb070e5a5a036c4090ed200043a18cfc80cf00040364051806a009c030802b00a2006c00080950e921da40aa817b00ce097404d920480cf10243a18bc880a3009c00d806680570184296801b0ed2153c028802a80db029c8a6405180ee01840138051006a10d2028c05107660514392806c80ef0184013801b0ed2153c00080670a5a1da4894917b07261d2403b4095813600d47c74067806a0eda030c02700361da400090d30e92018485284850129018600d8027216a1da400090d30e92018420e85250002434c077825d212a019c01a8f3681df102407940718ed21542030c00121a6432c019c3b30076467a013c01b004e0a3c294876907560e3c2a88cec80570eac1ac8cec804f006c000802b006a009c05484110a52083c218842700be1d24208852910aa018427e885104d6163c469950707b100ae038801b006603bc05480a300761d2420485290ed2027c079825d00563cba079c0010e860cd2077c01b01522cda038c52900361da4000854f00e21d246ac807727c24a2466b83471aad01c600d800100e200d40134071803600ce00080a9086d009e05490ae8037009c00d917500e241e400091b5228e00ec09c807f0f9e2024a73401b804e006c0558033007600d4075d05d01c704e419c8dd700fe09ac3e787c72d2e20248f481590249036673384c081a30ce41034033806a44b2013c02700661d243b48001071e025205ed28905e60344a4b8634812b0a3c13780952b7602f206bd0ff019b09bc03240bd99fa37dc147826f2aa632b205cc0b922d617f41378e83114902e6213805f0e9202f2019c0710066009c05c912881830b9c24f9076817b17f445340b9876610742fe80b92c5e1f1a05cc03b2d9a01fa019c033004e1d24175885d115610741f64061884e017c294841d0e92217442a84fd115621442c78d7d07b20f9c0304033804e006c3b48001006601c406987490396097c6474033804e14a420e801b006602e401a817d018102e6000801b004e1da405e80532cc202e40698529083a1d2467e80c1068a0d4c670923d1ae1030601d88e900fd02f601387490ed2000412e80bd191d00ce000801b004e1d240408769006610241ab80c10bfa0334069c7652b7605ba066c0cd1fda) (q (ReplayFast.packedGroup 6 0x14e401d8f630aca54ac41d88370a2a2164b6f404d817a0024075864f00aa43b404f8f59285203740788091224e0bac42b885d10aa200c455883f10a228a4026804f01f217dc07ec111039a35f207ccf591cee39d4738864f2266509c187818681e3104429c90ed04aa44ba02acd09017a002407580f90b66027c7a2853916e603c402a816081f35bacae8883b106e145442c8fe881e3103cb08408f87ba023c69140ef8b8640fa075c0ab017b02f489480eb267503b60a4872127120c543e683e72d5103ae05e914b00121c8c075814f20b204e4894803b16264524b0d90f1048e158ca0840eba252451429890e520b103060418bae817b02f42249178817b027400487690e4603047b6942922ea41a4292813904ca02f459c8c8d09b21522060c0090e46342404ccf230272066a03bcbb3159a2db41b28b9b09162ec2004c077184a01dc00494291e26030404c8001013e3d9c20994930a823d7a04cc0092852030404c85012561026600494291a2e03ac00480c1018e01dca1480991e26151432781192852027c7af8f1d029e490c00e813903720e6c04a816d26ae11ea075c0092852345c004814d00ee50a43948f130a5e112c26295bd10d903060558077801250a403b80c101b7000403740c180ee00240009429013a3c4c052cf8f1e4600ec35e8dd681071134225900080cf01cc033407780ee5b340048077018e452c0418085229a02947f8808d0f9620dcaf09128814b031c2a291290076156403f84470f9e5b1c28a871d2c7102168a291412251018639483b5093252bc3e2884110d60182041d14b014a02148a2905928523d740418ff1006e2b62042d14b010a02962ce9149012a44a2042d4291eba44dc20d83b520b257b48a54077801250a460280092852345c03b800928520214052809d1f0e50a444f94291b5e0164211837d01823c2c6548f6c8183151408c814f003a06e459c861304d10296a14809d1f1e456c01d8f6c810b0214a14809d1f0e227ca148f8f0bee15147b6803b25ca32a42ac871d1e16111cb634085a85202747c78f7b076a10642b894ce80ef0024a148d17001201dc042859d285202747918f8b027202547b64085a852021404e8f871e4620c40ac80831e1602343e787c7101247a425940958aca1b5a042c4ef2892020e021818e80ef002404e94291e4604ec7b6807388961562019c067228900ae7fa8ffb1fee210c7f74019a02e40047ef841d076659e2004c0090106183400c884d006601dc048884f0056031c0398e77225a44cc89383e1076a02148958b0d029e41541b78fec810b0ed422840738c1a2134042854706e204b40394085810a4544297844b112a4172042c60d109a024429180852272112c44a9056810b148c01d8465010a036c07683bf10c20f8441e810d014a1f4408390f317ce3fca042c5230c1a213402981191b0a48b408385e1012a0f840528e81010902961d984971092576a04ad15508962254831408596160212048c05307b63bb42d0407780660064004808300ee00ac063809501220354897912d22663fb482a8d9d1086127c42b91270fc24fe4465409181060254040803b012203ac01d85231b3a579c42b8fb30f9213ea048c03b01dd01de01980190012020c05580c700ee036c02e80d5225655848968fed092e052488d405d81b600ec1df883710b201748ae86a122a1017601d80db2bb100ce004801900563c4c02e83b30106104404f8f6729663c72015c0ab003300cc00c91290076038c82c4019801200cc00c8091014a1834060870722fa151c39b80f1200200dc74e860d0e0e102487f802b0ac2139c26e844700e1030600480a52ca6030416380f18b02064c08340c18a8e102439b89750056158427783c3088e113c26e8ddf09cd0296029807d008604646c2922d029e362c15e83db0bc211bca5d8edb161606dc73684b726ad024604891752282469a048c01900660024041809122e645ec24b841d0127024c17190008127014c08c8d8527760f6c87f916b076a59e2048c0190066002404880c1012632a480a40938076112c28d88952a3221ba048c05300fa010c08c8d85245a0af49dd83db0bc23b0c0ac8b0b1d82384c75a40859d76024a00cc0330012020c00c91b722ea02948ba91a700ee018e72c901680330024019808500a6020c031801922ee45f42a38737012a4004834849f0122232c743815921fe00ac95e85610fce1fcc0ea4091a2ee10741ee916b0b22119404894791a1900660048085083a020c1d9803b014a00648408e87093e59e488b40a58a8e02542778072812b151c39b897500a601f402181191b0a48b40a79243057a0f746f894bb03720e6c1d08427097a57545944063801200cc042808300c645dc8be917300ee146c800845b029211345c494131a5e558c8b54063801200cc042806325be46bc225850680c7014c0418077012a01147438df307ba08cc031806c812b025412c8147202a06ec7dc407780a601f402181191b0a48b415e83dd1dda109c9fb88cb1ba6082c0b58c7f25d24eacab180e900ee2fbc8eb83d880c702540708062810b020c8e191b522f602148d6854720fe04e40394085a2f6112c28d889520fd00ce004803300a330140634033810603c4894914d228e00cc82c8051093e451439b90591eba10841d98e7f0c9e570c5b88df1014a) (ReplayFast.packedGroup 6 0x74000914d003250a48a383dd22923614a198ff1269a210200ec01d000a006468491310102002401f8e8727ee0244876826b051211ea00ec0191a120014894942901020374004951510ae1f2404680691fd90066789805500a200140048019003a19d40638001007a091c075809f1dae4e1442b8f05106a053c53e9410807b027c075803d1e89015602d8051800a036c00e403382ce02cc393887b28a100760028019003a018c0048d17013e36846548f05008601447a2824700aa00cc0634051813e586c5b9872300a23d9a031c01d00b700142bf40518cde309200ec0050032452c0289145003a031c391961b21e2091c6548ff116e2504482c84470272156200ec03b000a452c73f8009007e19bc8a685f723fa0c6c8788247195200747f8405180760534394807f25ca1f341f392190896130a019c0450a8e00fc08c814f2486007401981b907360b6c30995fd00b6076415d40199e26002403380050032185404f80510302000407584130bfa018c7af854708121cdc56a8f1d092a04e4068406385223c72028c09502723c7200cc0052292006406d818080335b3404a40058156006400280511d3a03fc8bd85fd1d0e45ac03183b5001201dc800942901e645d2031c0ab000a01447438053008a37cc11980092852006474e917522d645dc07f917b07ba038403140519ed2006605580510012006403b803b01c61b0200cc019000a014414c840900023a1c02980450012019c6f985470e6e011e119804707ee2b52028c0ab00a202740524051800200ec004809d1f1a5b747c5866f180a3e343918098800b0144002801900ca50a4465815904be02ac1729069077604e40a78ace80cb3da4028c0ab000a016400c8009007e014414c8091084e232c000840900ce5a7c2a3873707b212f456a4051800a0164028806507b608dc356809d2b0220243e7812b2606593a032c23703861ab404e9581240e3e2a028c001046e020c68b4005815600240288f69285200148b59175082e0194000867522f645f43a480d680cb014403d8f6880a3001402880ab05320004a1480090cea213c03b8065222e44548878fdf0e925784aae83ec80cb070ca14884f00da01d403295811002405a03ac08d203901b63e787cb101220dc905807480cb09bcac0880500ca20dc3a4806c810700eca4f856d05261fd2028c0ab000a002402886ad046e02748e44051807600043378051013a345c7a5949f0e4615b414995a2800b00147b480ab285245ac8bb807b21fe45d420b8933000245ea034c0430232018a002c01904be00240338547000a0a64204873707ba36141178c6915aa3104101834b18950016055803b00d2000468780052dd603dc09b407b9a12028a03ad5e1203901b6af0901e80c7014cac183dd00d9013602984271ba64fdc9988e5e803302ac00c40338f3e54fa002cf4b001600148894019809a00648b98063285201d48ba84970066000405c917a806700243b4806700ee4004019917880c700647b44033810603b200cc009009a1da40338033053201dc3b494290002034c01f80910a924b7c22d80c11a6a0064b5f85e31a621dac63586291a650066427801900c6469a03bc05300860464ac14019803246b488687490199006628f849708a6006480e406f808604645064033a28200ca033c68700021a12026c009007e019c8be9173009a19bc8bd8f69285202448ba884f092e024a026c06722e601bc0268001285245d41718077200101368bb8e9d00121a048bc80ff009901be7b48067801201bc03382990cea45048d7406f80ce01bc74383dd1b0a0304042406f8532000403d80c12c12555c41d880904de56040378ef8810b05e42ac407b8532000403bcd851cbe0f749fb820b28bd019ea24806680df39647ef4069846e02747c78f7b03323e2a026d0ff0ace088401c87f4801301dc034804d0002002400d942900f6150c0378085008a1da42d180bd0a72344c30a408584be14e463c407b8012013400d94291e2601dc004804d00360214a1480010162524c20980ea80d301dc026800100121da400d942900f6036478980eb01e210242a184a3050e03e478e803b02720ce403f8ad50f9e1c74034923d1052335c66e877d06b503e61388539194503c600480d9009a01dc00d942902c2103c789809f0076086c7af40d9809a002400d942900ee036a03dc04d0012006ca1480770002036407884090a863c4c0758539270a4ac40a79243141248f447c807a81e303640268009003650a403b80011e2603ac76b8857106a027c1d8955681d7027c7b340d9809a002400d8077225243c4020808508125b3403f87cb106e32a406c9556810b01dc04240d9970e3fc203bc0ab009a03642048009003650a41c78f13013a3c8c09c803b00fe1f2c41b80772bc2086203bc14f160e150ca148119029e2c3c09c807681b302ac0268009003650a4789809d28523e1c02680010d5a0a4479140bd8fbe501432892272a71023e0ad83df07ce0362027c6f10ace358a026c0eb030203ac32780bd00121da4026804f1cee023c04f8f592852041c07f809101ba0b8489980d316d2449a047c0090ed244bc378808f013e3a1c7ac404f809a03ac6848045017a002404f804f048e015629c803b20e23d6c207843110ae1f2441a807f2aae5784096844728223c12027c009013e)))) (q (q (ReplayFast.packedGroup 6 0x6e0268043023238b4004803b0492053c03883dd00ea505c05a801b00ee14646ce8857106a555c1298447008d01de0a78119006a490c0dc8397030501d62a184a300f5006e0048119029e132c01a809f05520a9c5f2801b1eae016c79640718232010c0a78d3b282d0136004809f006a359c6548f03279620dc42c8ed72a2a3c5c2a08f0e801b00d404f80091ee63ccc006805900e23dbc350885710b21f244318075047e097496e95b100c60434783804d1ef101d604f835718b604aa038c00d00b200d404f8f730012104c00080711e8e08fc12e802d25ba018c7b8810d0fbe3de429195150de21d2442e8859115621a4431877f0f02124c38e838b088e0abc13595bb0c9a0b6461881b1092217ea038c035013e00be02d8f1e801b00d404f8f7308260f7401788431ee200347b786a110aa20fc977804926060684783400d801200d404f8da90772150c251800d008a08fc037c25d00bd003604f8f07001210241ab822f00e200346208cbf088e18a426e40678012000400290ae805b001402c842325ba0df408b92dd0012097411f80450c1a2134ad89661282a01a4016802923d60e5c0b982af017e4be2031c6792969017e98f942e808f04641518e2c807b010c08c83b9029e40fc17c8021282d00c622395110fba0f42004c0090062342401e828f000a03d201ec0a9007a0724018403d8012001485640318156002404f833e8013002400880c303920022008c089000900260558047013e0634018809f1eb208fc6d4800900b21aacad8966125ba3c1c08b85f900223ddcb0c938b063e3de2008c09f001200c47ac80592b623c1c0088f712a2a017c42b4011813e00240188f590d560164ad88f07082606847b784a3084617e401b92dd021a598411f8da9008a141404681471ef21f2c3e4926b25ca0e8c00887db10ae15849888e6908623c7c6038a451432018a004c0310d56027c01780a900aa001401a8da9047e0114037803d1eee19c49b68017272a09dc98882f7000a00d46d491eb0ce2103c0f680091ef23dbc033854709961bdc7b88475016e136c04b403d8b66001401a8da31b4e103c1da81cb0bee01d47b8852308ca545401e8b5d10ae215424e849b11d620fc92283c70d76164c11c4075800a00d46d480750f92215c69f8ed11ede3de41dc8ef11e0e22fc78f4075800a00d46d48009011a3dbc1dc8f0680df001401a8da9047e103c0228d6707ba38b46f9932100f23c1c024810d00de3ddc06581a11ee239bc7b7406fa5de210402fc7c90119011e01a8005018500c60548030805f00bc7b54031813e0d5c01c803100aa011c00280350b3a3ddc126806f1e0e0f6c117807122b614140468f6f1ef21f2c2a3867b0fb63c7c0318cc280ab428401a8f32808f027c1ab8039000a00d406f8f73008e001401a8f77084a3dcc6d18da700b20a24451838104d60874111821f113222749c58e2d2446218c4338f791e0e061c3788539021e01d2023c005006a36a42fb943d008e145442e86a12a2a3dbc7b883b900a900c604f8357041e001401a8f6b00623ddc02f80771ee2148c0e185f900725b5c42b87c911d6200c03f8c1f0c2101de2fc8091000a00d47b583b500ee00e4b6b957d10ae1f24475807f0c2212d4047405f813e00d46b3858701be0f746308d1b055219cc03c8f790fbe398a018c005006a3dac1ab803900622ea402f8f712a2a215c3e488eb100601fcb1c834d0b29017e2fb8005006a3dac1da80912dae2d7442b87c911d6017c047c08f1edd024600280351b5214bc29c8f6f1ef20ee47788f0704d635fc046408f800a00d46d483b9011a3c1a043c14f2bed01b6990806d07b90216b21903e810700141e2407b884601641be828f0d56276c0de850f072e11b44664077881e10547b540758bf616f2038d52d1e8d01b602c828f0d56011411f9661270e4c42034c1c52b7e5be4a7440178ce2005c11f8045051e1aac1ce92d3053a167c9884017847e011414786ab25c6092c00b4067849a4db41d18ef10a8a378429b82770dee4c42004c14d001100f601e860e801b2f9c3e587db0f8e20fc3e787f3028e0b3c01c8071001a03242db96ae80cb014ca4d842b02ee48ac9988cbd0509018e05981350189017e01c807f096a58e2028c4a3081210ac03e829b0c0a3bb4465805f2d3e116402883d880bb3c349c28f9a80b70d8c8f8813e80ab3c7c0998f0680a3128c2348503057e1ce426e401981520062026c44d0925003e09d84990bfa0ce40078ecc808f00e48f391e2807f021c326403d91365b5a015cf2b00023ca200ecf8300023e0200ccf3f00023d02004c7290a5e023a002c005005644a400c9429003a0004ab09133225a002401f80d5007a024489383b507c255f424f9054807b00140159129003250a406a801d000244cc896912f1086367489388571d0e01343e490ed17ce3fb2015c00900320074000802b007e02440268e87000a00f402884d4805700f401580050012007433a80c7003201dca149605000214e4218885710ba21543e488ab10a202347fa8fef1ff60f8407e402b803a000401e8019285200141ee8d8500560024033805300ba102439b854700a201140238df280a3051ca1495e722b208ac87a403d80320014004803f007a3a1c04890f122925b34115403d800a0064004803d00ee4cea01ec005226e) (q (ReplayFast.packedGroup 6 0x17dc05a810700c1003e007802d8b66001c002400f800a033400e83b9001d00a60058029005a112c01d84af0c820014024823f08b600bc02c92dd021a001c26883bf04ba018c41c883d10ca1f443479389018d00be002823f008a028c1ee8df309a2303c02b825d00c616bc05e8d030b723412016c4af008a001406b8049047e034422d844d029200b402c92dd005e036c12e8063017a006c29886f12ae900be01b915a805b035c32083dd003237cc2c880570b5e340a014c6ab001600f40228421000a08fc024805b084601641be92dd021a001c268825d00c602f4014845b0012037c13885fd2aae1bc441d8839194234e460d88ab10ca0a94324864b0bf61dd4672402984ba01149bf92dd047e128c2a18409005a505450483cb005200ba02dc049000a08fc02283dd00de1342024c825000900f60028825001f034413880371bae02d2005c00f00160f12007c0050017003c005808b1c8d002e007805b0016007401e8097008612840718107045500f602593c9000d003e005807b0842003c058400b801600f41e287f101a900f6002800b00b602940a785b3049a046481f8007009203342eb806b036d002e005807500f9002e02d8005051e1aac005814f0c820464265802b00d200f40488641013201dc051c00701ad01de02c903f043a053c08c84cb0056190405b939700ee028c37880270e920ab415481b71ea6324a05bc059207e053c08c84cb0056190405b8027055a0aa492181b709a63d4c57b40b780b240fc10e814f0232132c051ce1b00350266204814f0232132c01580431b160f7423c842f08de4c0c69d821d15c6007c07384c70536250c0668e1b0145024605480d901ba15a437893cb018220ec04f808f8f7e0164077403d8812053c08c84cb0a862f941dc803d14120ab422e82a7174e03da034c64101da161c33e84d10036013c06d402b91622a8c074400b829e190400580690126046401283b90bae13442658091036e023c7a98027011e1d24378802b0132016481f89f10552324a02dc05b013a003202dc05b0b6602dc00380d0816f02dc01c81470bfd01ae0ac806a816f016c052c5b3000e024a03ac0a50c3a0352019c0d9003600cc05a405b80ea00e402d80b701ae03e45f3844f059e1f2c3ed83d080b70414115805b016903b606b808901d901d603a8ca9012503066a088470f7e4d92035c1c300d5002600480c0820f0024a244105801213ba081c009237d040600491ba81ff002486940fd80123b4a07cc009203103de0048eda81eb002476a40f3801236c2078c0090a7d03b600491b881d7002489440e580124532071c0092351037e00491ae81bb00248db40db801245e206cc00922e9035e004917681ab002485a40d380123db2068c009200103360048e9c8197002480b40c980124072063c009203d0316004917a818700248d640bf8012470a05cc009228d02de004907a816b002483440b380123c8a058c009209902be0049078815b002484040ab80124162054c0092361029600490ce81470024765409f8012466204cc0092211025e0049196812b002475a4093801243fa048c009221d023e004911680fb002484a407b8012443203ac0091fbd01c6004911480d3002472e4067801202ba032c0091e15017e0048f8e80bb002479b405580123e2a028c0091e9501360048f86808f00247c6403f80123e42018c0592b6100be18b81f6805b08fc12e92dd035e068c03491eb055e0e1497c402b80964bbc4228877108e22ac2c884210e9200fc0884025829e011a011c28f000900760049172803700248be4019801245aa006c009000a4292004c0ab0012006400680a900cd003640c800c8013006404f8009000200947bb40198152003400c8035000a006a00cc0a9003a00643f8800c803b027c0c6809f001a00240008005051e09e40178356803302ac00c401b841e0f6c00480012d41006604f80051e61003604f80090002003400c8fa7006a00148b180ad21d100660068019006a02a40028009000202ac85740198032003404f800900023e647bb852f089622547954019813e0034004860d0032027c006800900023ddc002801b00b2007401695b11f42579c78a401d800a027c00480011eee00ec6e18f550ad201347d6819f1f420ee46548f14803700140048409013e00340008f770076370c306884d003a006c022823f04ba11e46f984b11e2a007c011801525a603ec0fa858325c60b349ac86210c2e0a6c217854309ba00c4015401b813e003400480011eee00ec7aa856927d220dc42c801b009b0014004809f00023ddc1d185472486379c36b401b801a027c00480012db63eb2006c0ab0152027c006800500aa42ac112809f000a3cc4107801b211e0114026804500fa0024306884d00020144072404d813e00147988055001200047e395e700ca42a200dc09f000a0154798820f0ad24fdc1358a6e801b104c04f8035001a006c02694931e7101360048035009a08fc12e8e2d00c6104c04f949300b9013604f80351ace104ca4982508037006c026800904ba241c09c8eab0dae0704527404d813e00d40048d671e5e4f2c41b88591dae54542f685411e75006e01a8009003608fc716825d00c6011404f804d07ba0164016937f282a070402f8eab1dfd017e04f93852bce3e8a026c04500be0022023c5d72485) (ReplayFast.packedGroup 5 0x13414880b2801f00d400280a1000a003c0088013814e0352008c82700e5003e8a080ea801317e4b5b40038006003c008801f0102004c06480c5001245040614009800a002403880c5023203f407a83b9029e132c05f80270cee04049e585690de20264047883a8027003c00180c5089e051c2ac80c48023003c00f800302060044062400f8002007c0028081003e003c26880db019a0464021828f0d56004c0768f51049a19c400c903f26da106c01092d327460ae41338087016a080400e401381b604642d980490126159c009801d010a00e410e87292b45004e06d85b30092024c2b385870232053c265801b00561bc468e804f190a0f7415483fe801f0204007801f01da005404480d1002e024c2ce801900960ed400980b4802f0224066824d0ce24db400b9395011a051c13587c72da202d2007c01f010216cc268800f01a2008c0498081001e159c1684023819a0a3c35580450bf201b411f827b27160c7c00d401f8006026c07f809b0102000406a84d10789000e04d8002802b001c06d400f89a2036a001c00301aa09c4005c03b0489000e0028003030a020400580230c82002613c804880071904007802300060614040800b095e116c004851b002a112c12e84af047e018c2a48c6a802b000c320800f00460614040800b095e116c004851b08420974068823f0bfa11340a48063290a152452d400984ba12bc065823f04f2113403180a9006e152496f93c301b9000e01881850102002c011800f005a0014024825d047e018c01b80330006038c5e2854901be002422d93c2800700cc00281850102002c3208031005a008c12e823f00c600dc024800f0006016496e810d000e09c400f81b5055e56ec00a87490de2324a00fc00504ba08fc0318641003e14943a486f11aba56ec652401f800a016496e810d04ba08fc0318015818e113c74b80ac800710240028b3f04ba08fc0318003008a19042178df301460f74258801f00ae005403c80fb0b06185c014829b012a4d62019c005030a02040058031005a012400780cb0152113caf08833107e350404f805925ba043474b80ae806300c40c280810016008c007801d000a016c12e823f00c6006c2928005047e097403180d1028e00ca018c00f01b1008e011803101021344002403181d6061404080db0bee003c06c800b007a007428d849702fe0b8c43580d1153e00c400c403d830a0204005800f01b200f402dc0cd004a00c405a8519040a006201ec0d1286a02d2007c081030a003a01bc045017900be09c8c5080571f7c01540298b660382007c09d001600a4007802d095e108432080051d1609e400c80db0096))) (q (ReplayFast.packedGroup 3 0xc0698003002200ec03f87cb106e003c023825d0002017cae885612b7e070475580b280230504004400f80060b0c06940098006003c004805100ba034c0248ca900c9003e00185b3000e034a004c00300ba0044001803f0012011c001800f01a60054013867700aa4f2c41e87d106c602ca00ac00301e60ee46e580648013000c01f800301a601042b680088023000c02e80170006017400a80650cf2004200ac00301e600540078017808e022406940158a8e0092008c00300ba0e8c3b4800100be072c14780bb001e12bc2a387370f661edc40b82df01660fbc06780f100ce1f6443e400f80060004007805f01a6) (q (ReplayFast.packedGroup 2 0x1c00480b901ca17f4075803b076600340a0807f0f8e51d40554009800600d400380eb00760034029842b028201fc3e787c7101247a40558dd728b200ba003c003006a001400380a704de000c01a800500160352003c0a701fd000e041800301a6001c00180d3001e014400493cb107a1f440a0812a801f) (ReplayFast.packedGroup 0 0x18035000e000468480eb000a004a003c003006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41572 : (runProg 6 (evenMask 217) (s41572,get4 s41572 0) p41572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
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
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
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
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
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
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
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
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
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
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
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
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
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
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h21 h30 h36 h38 h44 h56 h68 h70 h77 h85 h98 h104 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u22 := (R u30 (R u21 (R u6 Z1103 6) 21) 30)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s41572 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,(R (R Z7249 u98 98) u104 104),(R u1 Z3 1)⟩,⟨Z936,Z4472,Z936,Z936⟩,⟨(R u101 Z1901 101),Z5360,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6248 u77 77),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z300,Z3763,(R (R Z7376 u77 77) u104 104),Z300⟩,⟨Z1194,Z4656,Z1194,Z1194⟩,⟨(R u44 Z2230 44),(R Z5494 u22 22),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z2908 u104 104),Z6472,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u91 Z550 91),Z4120,(R Z7525 u98 98),(R u91 Z550 91)⟩,⟨(R u91 Z1387 91),Z5065,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2414,(R Z5755 u36 36),Z2414,Z2414⟩,⟨(R Z3103 u108 108),Z7038,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z775,Z4292,(R Z7756 u98 98),Z775⟩,⟨(R u91 Z1592 91),Z5157,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2580,Z5946,Z2580,Z2580⟩,⟨(R Z3289 u56 56),Z7142,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3579,Z7278,(R u65 Z25 65)⟩,⟨Z1002,Z4520,Z1002,Z1002⟩,⟨(R u37 Z1974 37),(R Z5393 u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2790,Z6301,Z2790,Z2790⟩⟩,⟨⟨(R u8 Z361 8),Z3816,(R Z7424 u98 98),(R u8 Z361 8)⟩,⟨Z1232,Z4688,Z1232,Z1232⟩,⟨Z2299,Z5556,Z2299,Z2299⟩,⟨(R u121 Z2938 121),(R Z6552 u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4152 u36 36),Z7559,(R Z614 u108 108)⟩,⟨(R u91 Z1421 91),(R Z5084 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2439,(R Z5780 u36 36),Z2439,Z2439⟩,⟨Z3172,(R Z7059 u77 77),Z3172,Z3172⟩⟩,⟨⟨Z800,(R Z4338 u22 22),(R Z7775 u104 104),Z800⟩,⟨Z1651,Z5177,Z1651,Z1651⟩,⟨Z2630,Z6124,Z2630,Z2630⟩,⟨Z3305,Z7165,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R Z7302 u77 77),(R u1 Z45 1)⟩,⟨Z1028,(R Z4560 u36 36),Z1028,Z1028⟩,⟨(R u121 Z2106 121),(R (R Z5433 u22 22) u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2806,Z6333,Z2806,Z2806⟩⟩,⟨⟨Z475,Z3860,(R Z7452 u98 98),Z475⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4726,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2353 u38 38),(R Z5621 u56 56),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z2954 57),(R Z6608 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u30 (R u6 Z685 6) 30),Z4184,Z7658,(R u30 (R u6 Z685 6) 30)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z5106,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨Z2464,Z5818,Z2464,Z2464⟩,⟨(R Z3208 u94 94),Z7080,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z830,Z4380,(R Z7816 u104 104),Z830⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5212 u22 22) u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6162,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3339,(R Z7186 u77 77),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3726,(R Z7340 u77 77),(R u65 Z129 65)⟩,⟨(R (R Z1143 u85 85) u94 94),(R Z4608 u56 56),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z5467 u22 22) u36 36),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2855,Z6382,Z2855,Z2855⟩⟩,⟨⟨Z501,Z4054,Z7480,Z501⟩,⟨(R Z1358 u94 94),Z5010,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2378,(R Z5704 u56 56),Z2378,Z2378⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6656,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z731,Z4236,Z7682,Z731⟩,⟨(R u27 Z1554 27),(R Z5134 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2541,(R Z5853 u56 56),Z2541,Z2541⟩,⟨Z3259,Z7113,Z3259,Z3259⟩⟩,⟨⟨Z918,Z4422,Z918,Z918⟩,⟨(R u37 Z1880 37),(R (R Z5317 u22 22) u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2689,(R Z6204 u104 104),Z2689,Z2689⟩,⟨Z3443,Z7209,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3524,(R Z7254 u98 98),(R u1 Z10 1)⟩,⟨(R u91 Z964 91),Z4486,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1939 101),(R Z5369 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2738 101),(R (R Z6262 u77 77) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u8 Z310 8),Z3783,(R Z7392 u77 77),(R u8 Z310 8)⟩,⟨(R Z1198 u85 85),Z4664,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2239 44),(R (R Z5499 u22 22) u56 56),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2916 57),Z6482,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4128,(R Z7531 u104 104),(R u91 Z558 91)⟩,⟨(R u91 Z1391 91),Z5070,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2421,(R Z5762 u36 36),Z2421,Z2421⟩,⟨(R u57 Z3118 57),Z7044,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u8 Z782 8),Z4304,(R Z7761 u98 98),(R u8 Z782 8)⟩,⟨Z1603,(R Z5161 u56 56),Z1603,Z1603⟩,⟨(R Z2591 u98 98),Z6103,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3293,(R Z7147 u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3603,Z7284,(R u65 Z29 65)⟩,⟨(R Z1012 u4 4),Z4530,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z1998 101),(R Z5408 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2794,(R Z6312 u98 98),Z2794,Z2794⟩⟩,⟨⟨(R u8 (R u6 Z368 6) 8),Z3823,Z7429,(R u8 (R u6 Z368 6) 8)⟩,⟨Z1240,Z4700,Z1240,Z1240⟩,⟨(R u101 Z2313 101),(R Z5573 u56 56),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2942 121),(R Z6560 u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4160,(R (R Z7644 u98 98) u104 104),(R Z642 u5 5)⟩,⟨(R u91 Z1425 91),(R Z5088 u22 22),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2443,Z5789,Z2443,Z2443⟩,⟨(R u30 Z3178 30),(R Z7065 u77 77),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z809,(R Z4352 u22 22),(R Z7804 u104 104),Z809⟩,⟨(R Z1655 u94 94),Z5181,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2641,(R Z6132 u98 98),Z2641,Z2641⟩,⟨Z3309,Z7169,Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z88,Z3661,(R Z7308 u77 77),Z88⟩,⟨(R u68 Z1032 68),(R Z4572 u36 36),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u44 Z2119 44),(R Z5443 u22 22),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R Z2829 u56 56),Z6341,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z484,Z3866,Z7459,Z484⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4912,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2358,(R Z5648 u56 56),Z2358,Z2358⟩,⟨(R u121 Z2974 121),(R Z6614 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u6 Z689 6),(R Z4194 u22 22),(R Z7663 u104 104),(R u6 Z689 6)⟩,⟨(R u30 Z1506 30),Z5112,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z5824 u56 56),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3219,Z7086,Z3219,Z3219⟩⟩,⟨⟨(R Z878 u85 85),Z4390,Z7838,(R Z878 u85 85)⟩,⟨(R Z1787 u36 36),(R Z5221 u22 22),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2676,(R Z6169 u77 77),Z2676,Z2676⟩,⟨Z3373,(R Z7192 u98 98),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3739,(R (R (R Z7354 u77 77) u98 98) u104 104),(R u68 Z181 68)⟩,⟨(R (R Z1147 u70 70) u94 94),Z4616,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2207,(R (R Z5471 u22 22) u36 36),Z2207,Z2207⟩,⟨Z2886,Z6393,Z2886,Z2886⟩⟩,⟨⟨Z508,Z4074,Z7484,Z508⟩,⟨(R u27 Z1368 27),Z5021,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2382,Z5725,Z2382,Z2382⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6676,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z749,(R Z4256 u22 22),Z7687,Z749⟩,⟨(R u27 Z1564 27),(R Z5138 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2557,(R Z5863 u56 56),Z2557,Z2557⟩,⟨Z3264,Z7117,Z3264,Z3264⟩⟩,⟨⟨Z924,(R Z4432 u36 36),Z924,Z924⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5329,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2693,Z6220,Z2693,Z2693⟩,⟨Z3449,Z7213,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3545,Z7262,(R u1 Z17 1)⟩,⟨(R u91 Z973 91),(R Z4498 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1960 37),(R Z5375 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z6276 u77 77),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R Z347 u72 72),Z3789,(R Z7401 u98 98),(R Z347 u72 72)⟩,⟨Z1206,Z4672,Z1206,Z1206⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z5506 u22 22),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2930 121),Z6490,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u44 Z578 44),Z4136,(R Z7542 u104 104),(R u44 Z578 44)⟩,⟨(R u27 Z1396 27),Z5075,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2431,(R Z5767 u36 36),Z2431,Z2431⟩,⟨(R u121 Z3138 121),Z7049,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u8 Z786 8),(R Z4320 u22 22),(R Z7765 u98 98),(R u8 Z786 8)⟩,⟨(R u30 Z1622 30),Z5165,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2600,Z6109,Z2600,Z2600⟩,⟨Z3297,(R Z7151 u104 104),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,Z7290,(R u65 Z33 65)⟩,⟨Z1016,(R Z4540 u56 56),Z1016,Z1016⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5416,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2798,(R Z6318 u104 104),Z2798,Z2798⟩⟩,⟨⟨Z406,Z3833,Z7433,Z406⟩,⟨Z1249,(R Z4712 u56 56),Z1249,Z1249⟩,⟨Z2330,(R Z5594 u56 56),Z2330,Z2330⟩,⟨Z2946,(R Z6569 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u30 Z674 30),Z4168,(R Z7649 u98 98),(R u30 Z674 30)⟩,⟨(R u91 Z1429 91),(R (R Z5092 u22 22) u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2447 44),Z5799,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3192,Z7070,Z3192,Z3192⟩⟩,⟨⟨Z816,(R Z4360 u22 22),(R Z7808 u104 104),Z816⟩,⟨Z1659,(R Z5187 u56 56),Z1659,Z1659⟩,⟨Z2646,(R Z6140 u104 104),Z2646,Z2646⟩,⟨Z3313,(R Z7174 u77 77),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3668,(R Z7315 u77 77),(R Z113 u4 4)⟩,⟨Z1037,(R Z4580 u36 36),Z1037,Z1037⟩,⟨(R u44 Z2133 44),(R Z5451 u22 22),(R u44 Z2133 44),(R u44 Z2133 44)⟩,⟨Z2834,Z6354,Z2834,Z2834⟩⟩,⟨⟨Z491,Z3880,(R Z7465 u104 104),Z491⟩,⟨(R u30 Z1325 30),Z4940,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2366,(R Z5659 u56 56),Z2366,Z2366⟩,⟨(R u121 Z2978 121),(R Z6621 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R (R Z718 u70 70) u77 77) u94 94),Z4206,Z7673,(R (R (R Z718 u70 70) u77 77) u94 94)⟩,⟨(R u30 Z1513 30),Z5120,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z5839 u56 56),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3245,Z7091,Z3245,Z3245⟩⟩,⟨⟨(R Z906 u22 22),Z4404,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1801,Z5295,Z1801,Z1801⟩,⟨Z2680,Z6178,Z2680,Z2680⟩,⟨Z3380,Z7197,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3750,(R (R Z7359 u77 77) u98 98),(R (R u68 Z188 68) u72 72)⟩,⟨(R u21 Z1164 21),Z4632,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2219 u108 108),(R Z5482 u22 22),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2892,(R Z6453 u98 98),Z2892,Z2892⟩⟩,⟨⟨Z512,Z4088,(R Z7504 u104 104),Z512⟩,⟨(R u91 Z1378 91),(R Z5032 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2389,Z5736,Z2389,Z2389⟩,⟨(R u44 Z3069 44),Z6688,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z759,Z4272,(R Z7738 u98 98),Z759⟩,⟨(R u27 Z1571 27),(R Z5148 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2563,(R Z5871 u56 56),Z2563,Z2563⟩,⟨Z3270,(R Z7132 u98 98),Z3270,Z3270⟩⟩,⟨⟨Z928,Z4446,Z928,Z928⟩,⟨(R u101 Z1892 101),Z5337,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2698,Z6232,Z2698,Z2698⟩,⟨Z3491,(R Z7230 u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R Z7268 u104 104),(R u65 Z21 65)⟩,⟨(R u91 Z982 91),Z4506,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1970 37),(R Z5379 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2781,(R Z6290 u77 77),Z2781,Z2781⟩⟩,⟨⟨Z352,Z3810,Z7406,Z352⟩,⟨(R (R Z1223 u22 22) u56 56),(R Z4680 u56 56),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R u37 Z2285 37),Z5514,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2934 121),(R (R Z6537 u98 98) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z602 68),Z4144,Z7552,(R u68 Z602 68)⟩,⟨(R u27 Z1401 27),Z5079,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2435,(R Z5774 u36 36),Z2435,Z2435⟩,⟨(R u121 Z3150 121),(R Z7053 u77 77),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u8 Z794 8),(R Z4328 u22 22),(R Z7771 u104 104),(R u8 Z794 8)⟩,⟨Z1641,Z5173,Z1641,Z1641⟩,⟨Z2618,Z6113,Z2618,Z2618⟩,⟨Z3301,Z7161,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3637,(R (R Z7297 u77 77) u98 98),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1022,Z4548,Z1022,Z1022⟩,⟨(R u121 Z2093 121),(R Z5428 u22 22),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2802,Z6326,Z2802,Z2802⟩⟩,⟨⟨(R Z455 u77 77),Z3840,(R Z7448 u98 98),(R Z455 u77 77)⟩,⟨(R Z1253 u72 72),(R Z4719 u56 56),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2342,(R Z5604 u56 56),Z2342,Z2342⟩,⟨(R u57 Z2950 57),Z6596,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u30 (R u6 Z679 6) 30),(R Z4176 u56 56),Z7654,(R u30 (R u6 Z679 6) 30)⟩,⟨(R u30 (R u21 Z1455 21) 30),(R (R Z5098 u22 22) u56 56),(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨(R u44 Z2452 44),(R Z5811 u56 56),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3201,Z7076,Z3201,Z3201⟩⟩,⟨⟨(R Z825 u72 72),Z4372,(R Z7812 u104 104),(R Z825 u72 72)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5191,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2656,Z6156,Z2656,Z2656⟩,⟨Z3317,(R (R Z7180 u77 77) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3691,(R (R Z7335 u77 77) u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4594,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z5460 u22 22) u56 56),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2841,(R Z6369 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z497,Z3885,Z7475,Z497⟩,⟨(R Z1354 u94 94),(R Z4965 u22 22),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2371,Z5691,Z2371,Z2371⟩,⟨(R u121 Z2982 121),(R Z6626 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z724,Z4220,Z7678,Z724⟩,⟨(R u30 (R Z1522 u22 22) 30),Z5129,(R u30 (R Z1522 u22 22) 30),(R u30 (R Z1522 u22 22) 30)⟩,⟨(R u121 Z2519 121),(R Z5849 u56 56),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3252,(R Z7108 u98 98),Z3252,Z3252⟩⟩,⟨⟨Z911,Z4412,Z911,Z911⟩,⟨Z1817,(R Z5313 u22 22),Z1817,Z1817⟩,⟨Z2685,(R Z6194 u98 98),Z2685,Z2685⟩,⟨Z3395,Z7203,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),Z3756,(R (R Z7372 u77 77) u104 104),(R (R u68 Z192 68) u72 72)⟩,⟨Z1182,Z4644,Z1182,Z1182⟩,⟨(R u44 Z2224 44),(R (R Z5490 u22 22) u56 56),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2900,Z6460,Z2900,Z2900⟩⟩,⟨⟨(R u91 Z541 91),Z4098,Z7509,(R u91 Z541 91)⟩,⟨(R u91 Z1382 91),Z5057,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2403,(R Z5747 u56 56),Z2403,Z2403⟩,⟨(R Z3099 u108 108),Z6697,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z771 u77 77),Z4284,(R (R Z7745 u98 98) u104 104),(R Z771 u77 77)⟩,⟨(R u91 Z1585 91),(R Z5152 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2568,(R Z5914 u98 98),Z2568,Z2568⟩,⟨Z3277,(R Z7136 u98 98),Z3277,Z3277⟩⟩,⟨⟨Z932,Z4460,Z932,Z932⟩,⟨(R u101 Z1896 101),Z5349,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6238 u77 77),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3509,Z7235,Z3509,Z3509⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,(R Z7251 u98 98),(R u1 Z5 1)⟩,⟨(R u27 Z941 27),(R Z4476 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1902 101),Z5361,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2729 101),(R (R Z6254 u77 77) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u8 Z305 8),Z3775,(R Z7383 u77 77),(R u8 Z305 8)⟩,⟨(R Z1195 u85 85),(R Z4658 u56 56),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2233 44),(R (R Z5495 u22 22) u56 56),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z2909 u104 104),Z6473,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u91 Z554 91),Z4122,(R Z7526 u98 98),(R u91 Z554 91)⟩,⟨(R u91 Z1388 91),Z5066,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2415,(R Z5756 u36 36),Z2415,Z2415⟩,⟨Z3105,Z7039,Z3105,Z3105⟩⟩,⟨⟨(R Z776 u77 77),Z4296,(R Z7758 u98 98),(R Z776 u77 77)⟩,⟨(R u91 Z1596 91),Z5158,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2585,Z5950,Z2585,Z2585⟩,⟨(R Z3290 u56 56),Z7143,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3598,Z7279,(R u65 Z26 65)⟩,⟨Z1004,Z4524,Z1004,Z1004⟩,⟨(R u101 Z1995 101),(R Z5399 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2791,Z6302,Z2791,Z2791⟩⟩,⟨⟨(R u8 Z362 8),Z3817,Z7425,(R u8 Z362 8)⟩,⟨Z1234,Z4690,Z1234,Z1234⟩,⟨(R u101 Z2304 101),(R Z5568 u56 56),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2939 121),(R Z6554 u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z621,Z4154,Z7560,Z621⟩,⟨(R u91 Z1422 91),Z5085,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2440 44),(R (R Z5783 u36 36) u56 56),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u30 Z3173 30),(R (R Z7060 u77 77) u104 104),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z804,(R Z4344 u22 22),Z7789,Z804⟩,⟨Z1652,Z5178,Z1652,Z1652⟩,⟨Z2632,(R Z6129 u98 98),Z2632,Z2632⟩,⟨Z3306,Z7166,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3645,(R Z7303 u77 77),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1029 68),(R Z4564 u36 36),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u121 Z2109 121),(R Z5436 u22 22),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2817,Z6336,Z2817,Z2817⟩⟩,⟨⟨Z478,Z3861,(R Z7453 u104 104),Z478⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4728,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2354 u38 38),(R Z5634 u56 56),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z2955 57),(R Z6609 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u6 Z686 6),Z4186,Z7659,(R u6 Z686 6)⟩,⟨(R u30 Z1501 30),Z5108,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2465,(R Z5819 u56 56),Z2465,Z2465⟩,⟨(R Z3209 u94 94),Z7081,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4384 u36 36),(R Z7817 u104 104),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1737 u38 38),(R Z5214 u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6164,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3341,(R Z7187 u77 77),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3727,(R Z7341 u77 77),(R u65 Z130 65)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4610,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z2170,(R (R Z5468 u22 22) u36 36),Z2170,Z2170⟩,⟨Z2856,Z6384,Z2856,Z2856⟩⟩,⟨⟨Z504,Z4060,Z7481,Z504⟩,⟨(R u27 Z1362 27),(R Z5013 u36 36),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2379,(R Z5721 u56 56),Z2379,Z2379⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6665,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z733,(R Z4240 u56 56),Z7683,Z733⟩,⟨(R u27 Z1558 27),Z5135,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2547,(R Z5857 u56 56),Z2547,Z2547⟩,⟨Z3260,Z7114,Z3260,Z3260⟩⟩,⟨⟨Z920,Z4424,Z920,Z920⟩,⟨(R u37 Z1882 37),(R Z5321 u22 22),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2690,Z6210,Z2690,Z2690⟩,⟨Z3445,Z7210,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3525,(R Z7255 u98 98),(R u1 Z11 1)⟩,⟨(R u91 Z967 91),Z4488,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z1957 u70 70) u98 98) u104 104),Z5370,(R (R (R Z1957 u70 70) u98 98) u104 104),(R (R (R Z1957 u70 70) u98 98) u104 104)⟩,⟨(R u101 Z2740 101),(R (R Z6263 u77 77) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z326 u5 5),Z3784,(R Z7395 u77 77),(R Z326 u5 5)⟩,⟨Z1199,Z4666,Z1199,Z1199⟩,⟨(R u44 Z2242 44),(R (R Z5503 u22 22) u56 56),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2925 57),Z6484,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z560,(R Z4130 u22 22),Z7535,Z560⟩,⟨(R u91 Z1392 91),Z5072,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2427,(R Z5763 u36 36),Z2427,Z2427⟩,⟨(R u121 Z3132 121),(R Z7045 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z783,Z4308,(R Z7762 u98 98),Z783⟩,⟨Z1606,Z5162,Z1606,Z1606⟩,⟨(R Z2592 u98 98),Z6104,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3294,(R Z7148 u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,Z7287,(R u65 Z30 65)⟩,⟨(R Z1013 u4 4),Z4532,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1999 101),(R Z5412 u56 56),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2795,Z6314,Z2795,Z2795⟩⟩,⟨⟨(R u8 (R u6 Z369 6) 8),Z3824,Z7430,(R u8 (R u6 Z369 6) 8)⟩,⟨Z1242,Z4704,Z1242,Z1242⟩,⟨(R u101 Z2316 101),(R Z5577 u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2943 121),(R Z6561 u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4162,(R Z7646 u98 98),(R Z643 u5 5)⟩,⟨(R u91 Z1426 91),(R Z5089 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2444,(R Z5792 u56 56),Z2444,Z2444⟩,⟨Z3179,(R Z7066 u77 77),Z3179,Z3179⟩⟩,⟨⟨Z810,(R (R Z4354 u22 22) u56 56),(R Z7805 u104 104),Z810⟩,⟨(R Z1656 u94 94),Z5182,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2642,Z6136,Z2642,Z2642⟩,⟨Z3310,Z7170,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3663,(R (R Z7310 u77 77) u98 98),(R u1 Z101 1)⟩,⟨Z1033,(R (R Z4574 u36 36) u56 56),Z1033,Z1033⟩,⟨(R u44 Z2128 44),(R (R Z5444 u22 22) u36 36),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R Z2830 u56 56),Z6342,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z486,Z3868,(R Z7462 u104 104),Z486⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4914,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2361,Z5654,Z2361,Z2361⟩,⟨(R u121 Z2975 121),(R Z6616 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u30 Z690 30),(R Z4196 u22 22),(R Z7664 u104 104),(R u30 Z690 30)⟩,⟨(R u30 Z1507 30),Z5115,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z5828 u56 56),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3233,(R Z7087 u104 104),Z3233,Z3233⟩⟩,⟨⟨Z883,Z4396,Z7839,Z883⟩,⟨(R Z1788 u36 36),(R Z5243 u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2677,(R Z6170 u77 77),Z2677,Z2677⟩,⟨Z3375,Z7193,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3742,(R (R Z7356 u77 77) u98 98),(R u68 Z182 68)⟩,⟨Z1148,Z4620,Z1148,Z1148⟩,⟨Z2211,(R Z5474 u22 22),Z2211,Z2211⟩,⟨Z2887,Z6394,Z2887,Z2887⟩⟩,⟨⟨Z509,Z4078,Z7486,Z509⟩,⟨(R u27 Z1369 27),Z5022,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2385,Z5730,Z2385,Z2385⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6678,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z755,Z4260,(R (R Z7733 u98 98) u104 104),Z755⟩,⟨(R u27 Z1565 27),Z5141,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2558,(R Z5865 u56 56),Z2558,Z2558⟩,⟨Z3265,(R Z7128 u98 98),Z3265,Z3265⟩⟩,⟨⟨Z925,Z4436,Z925,Z925⟩,⟨(R u101 Z1889 101),Z5334,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2695,Z6222,Z2695,Z2695⟩,⟨Z3463,Z7214,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3563,Z7263,(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z977 91),(R Z4500 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1961 37),(R Z5376 u36 36),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6278 u77 77),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z348 u72 72),Z3792,Z7402,(R Z348 u72 72)⟩,⟨(R u8 Z1207 8),Z4674,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z5507 u22 22),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2931 121),Z6492,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z592,Z4138,(R Z7543 u104 104),Z592⟩,⟨(R u27 Z1397 27),Z5076,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2432,(R Z5768 u36 36),Z2432,Z2432⟩,⟨(R u121 Z3142 121),Z7050,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z787,(R Z4322 u22 22),(R Z7766 u98 98),Z787⟩,⟨Z1626,Z5169,Z1626,Z1626⟩,⟨Z2606,Z6110,Z2606,Z2606⟩,⟨Z3298,Z7158,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z7291,(R u65 Z34 65)⟩,⟨(R u68 Z1018 68),Z4542,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z2064,Z5417,Z2064,Z2064⟩,⟨Z2799,(R Z6319 u104 104),Z2799,Z2799⟩⟩,⟨⟨(R u1 Z411 1),Z3835,(R Z7444 u98 98),(R u1 Z411 1)⟩,⟨(R Z1250 u72 72),(R Z4714 u56 56),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2336,Z5599,Z2336,Z2336⟩,⟨(R u57 Z2947 57),(R Z6570 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u6 Z676 6),Z4170,(R Z7650 u98 98),(R u6 Z676 6)⟩,⟨(R u91 Z1430 91),(R Z5093 u22 22),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2449,Z5800,Z2449,Z2449⟩,⟨Z3195,(R Z7072 u98 98),Z3195,Z3195⟩⟩,⟨⟨Z819,(R Z4364 u22 22),(R Z7809 u104 104),Z819⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5188 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2647,Z6152,Z2647,Z2647⟩,⟨Z3314,(R Z7176 u77 77),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3670,(R Z7316 u77 77),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z4584 u36 36),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z2135,(R Z5452 u22 22),Z2135,Z2135⟩,⟨Z2837,Z6356,Z2837,Z2837⟩⟩,⟨⟨Z492,Z3881,(R Z7466 u104 104),Z492⟩,⟨Z1331,(R (R Z4956 u22 22) u36 36),Z1331,Z1331⟩,⟨Z2367,Z5674,Z2367,Z2367⟩,⟨(R u121 Z2979 121),(R Z6622 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R Z721 u70 70) u77 77) u94 94),Z4210,Z7674,(R (R (R Z721 u70 70) u77 77) u94 94)⟩,⟨(R u30 Z1516 30),(R Z5123 u56 56),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z5843 u56 56),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3246,Z7092,Z3246,Z3246⟩⟩,⟨⟨(R Z908 u22 22),(R Z4406 u56 56),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1813,Z5296,Z1813,Z1813⟩,⟨Z2681,Z6180,Z2681,Z2681⟩,⟨Z3382,Z7198,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3752,(R (R Z7360 u77 77) u98 98),(R (R u68 Z189 68) u72 72)⟩,⟨Z1173,(R Z4636 u56 56),Z1173,Z1173⟩,⟨(R Z2220 u108 108),(R (R Z5484 u22 22) u56 56),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2894,(R Z6454 u98 98),Z2894,Z2894⟩⟩,⟨⟨(R u27 Z518 27),Z4092,Z7506,(R u27 Z518 27)⟩,⟨(R u91 Z1379 91),Z5033,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2392,Z5737,Z2392,Z2392⟩,⟨Z3074,Z6693,Z3074,Z3074⟩⟩,⟨⟨Z760,(R Z4276 u36 36),(R (R Z7742 u98 98) u104 104),Z760⟩,⟨(R u27 Z1572 27),(R Z5149 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2564,Z5882,Z2564,Z2564⟩,⟨Z3271,(R Z7133 u98 98),Z3271,Z3271⟩⟩,⟨⟨Z929,Z4452,Z929,Z929⟩,⟨(R u101 Z1893 101),Z5340,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2699,(R Z6233 u77 77),Z2699,Z2699⟩,⟨Z3495,Z7232,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R Z7269 u104 104),(R u65 Z22 65)⟩,⟨Z985,Z4508,Z985,Z985⟩,⟨(R u37 Z1971 37),Z5387,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2784,Z6293,Z2784,Z2784⟩⟩,⟨⟨(R u8 (R u6 Z355 6) 8),Z3811,Z7407,(R u8 (R u6 Z355 6) 8)⟩,⟨Z1228,Z4682,Z1228,Z1228⟩,⟨(R u37 Z2287 37),(R Z5517 u56 56),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2935 121),(R (R Z6538 u98 98) u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z603,Z4146,Z7553,Z603⟩,⟨(R u27 Z1402 27),Z5081,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2436 44),(R (R Z5775 u36 36) u56 56),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3155,(R Z7054 u77 77),Z3155,Z3155⟩⟩,⟨⟨(R u8 Z795 8),(R (R Z4330 u22 22) u36 36),(R Z7772 u104 104),(R u8 Z795 8)⟩,⟨Z1642,(R Z5174 u56 56),Z1642,Z1642⟩,⟨Z2621,Z6114,Z2621,Z2621⟩,⟨Z3302,Z7162,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3639,(R Z7298 u77 77),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u68 Z1025 68),Z4550,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u121 Z2096 121),(R Z5430 u22 22),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2803,Z6328,Z2803,Z2803⟩⟩,⟨⟨Z459,Z3854,(R Z7449 u98 98),Z459⟩,⟨Z1254,(R Z4720 u56 56),Z1254,Z1254⟩,⟨Z2345,(R Z5610 u36 36),Z2345,Z2345⟩,⟨(R u57 Z2951 57),Z6600,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u6 Z680 6),Z4178,Z7655,(R u6 Z680 6)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u94 94),(R Z5099 u22 22),(R (R (R Z1494 u77 77) u85 85) u94 94),(R (R (R Z1494 u77 77) u85 85) u94 94)⟩,⟨(R u44 Z2453 44),(R Z5812 u56 56),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3205,Z7077,Z3205,Z3205⟩⟩,⟨⟨(R Z827 u72 72),Z4374,(R Z7813 u104 104),(R Z827 u72 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5192,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2662,Z6158,Z2662,Z2662⟩,⟨Z3321,(R Z7182 u77 77),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3692,(R Z7337 u77 77),(R u65 Z125 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4595,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z5461 u22 22),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2850,(R Z6370 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z498,Z3891,Z7477,Z498⟩,⟨(R Z1355 u94 94),Z4980,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2374,Z5695,Z2374,Z2374⟩,⟨Z2998,(R Z6628 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z725,Z4226,Z7679,Z725⟩,⟨(R u30 (R Z1524 u22 22) 30),Z5130,(R u30 (R Z1524 u22 22) 30),(R u30 (R Z1524 u22 22) 30)⟩,⟨(R u121 Z2525 121),Z5850,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3253,Z7109,Z3253,Z3253⟩⟩,⟨⟨Z913,Z4414,Z913,Z913⟩,⟨(R u68 Z1854 68),(R Z5314 u22 22),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2686,(R Z6196 u98 98),Z2686,Z2686⟩,⟨Z3415,(R Z7205 u98 98),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),Z3757,(R (R Z7373 u77 77) u104 104),(R (R u68 Z193 68) u72 72)⟩,⟨Z1183,Z4648,Z1183,Z1183⟩,⟨(R u44 Z2226 44),(R Z5491 u22 22),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2903,(R Z6461 u104 104),Z2903,Z2903⟩⟩,⟨⟨(R u91 Z544 91),(R Z4108 u56 56),Z7510,(R u91 Z544 91)⟩,⟨(R u91 Z1383 91),(R Z5058 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2404,(R Z5748 u56 56),Z2404,Z2404⟩,⟨Z3100,Z6709,Z3100,Z3100⟩⟩,⟨⟨(R Z772 u77 77),Z4286,(R (R Z7746 u98 98) u104 104),(R Z772 u77 77)⟩,⟨(R u91 Z1586 91),(R (R Z5153 u36 36) u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2571,(R Z5922 u104 104),Z2571,Z2571⟩,⟨Z3280,(R Z7137 u104 104),Z3280,Z3280⟩⟩,⟨⟨Z933,Z4464,Z933,Z933⟩,⟨(R u101 Z1897 101),Z5350,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u37 Z2714 37),(R Z6240 u77 77),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3510,Z7236,Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3521,(R Z7252 u98 98),(R u1 Z6 1)⟩,⟨(R u27 Z945 27),Z4480,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1903 101),Z5364,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2732 101),(R (R Z6256 u77 77) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u8 Z306 8),Z3776,(R Z7387 u77 77),(R u8 Z306 8)⟩,⟨(R Z1196 u85 85),(R Z4660 u56 56),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2235 44),(R Z5496 u22 22),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z2910 u104 104),Z6474,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u91 Z555 91),Z4124,(R Z7529 u98 98),(R u91 Z555 91)⟩,⟨(R u91 Z1389 91),Z5067,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2418,(R Z5758 u36 36),Z2418,Z2418⟩,⟨(R u57 Z3106 57),Z7041,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z777,(R Z4300 u56 56),(R Z7759 u98 98),Z777⟩,⟨(R u91 Z1597 91),Z5159,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2588 u98 98),Z6101,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3291,Z7144,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3601,Z7280,(R u65 Z27 65)⟩,⟨(R Z1010 u4 4),Z4526,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u101 Z1996 101),Z5401,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2792,Z6304,Z2792,Z2792⟩⟩,⟨⟨(R u8 Z363 8),Z3820,(R Z7426 u104 104),(R u8 Z363 8)⟩,⟨Z1236,Z4692,Z1236,Z1236⟩,⟨(R u101 Z2307 101),Z5569,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2940 121),(R Z6556 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4156,Z7562,(R Z639 u5 5)⟩,⟨(R u91 Z1423 91),Z5086,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2441 44),(R (R Z5784 u36 36) u56 56),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u30 Z3174 30),(R Z7062 u77 77),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z806,(R Z4346 u22 22),Z7790,Z806⟩,⟨(R Z1653 u94 94),(R Z5179 u56 56),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2633,(R Z6130 u98 98),Z2633,Z2633⟩,⟨Z3307,Z7167,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3647,(R Z7304 u77 77),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1030,(R Z4566 u36 36),Z1030,Z1030⟩,⟨Z2112,(R (R Z5439 u22 22) u56 56),Z2112,Z2112⟩,⟨Z2824,Z6338,Z2824,Z2824⟩⟩,⟨⟨Z480,Z3862,Z7456,Z480⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4730,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2355 u38 38),Z5636,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z2956 57),(R Z6610 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u30 Z687 30),Z4188,(R Z7661 u104 104),(R u30 Z687 30)⟩,⟨(R u30 Z1503 30),Z5109,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2471,Z5820,Z2471,Z2471⟩,⟨(R Z3210 u94 94),Z7083,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u65 Z859 65),Z4386,Z7833,(R u65 Z859 65)⟩,⟨Z1765,(R Z5215 u22 22),Z1765,Z1765⟩,⟨Z2674,Z6165,Z2674,Z2674⟩,⟨Z3343,Z7188,Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3729,(R Z7342 u77 77),(R u68 Z175 68)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u94 94),Z4612,(R (R (R Z1145 u70 70) u85 85) u94 94),(R (R (R Z1145 u70 70) u85 85) u94 94)⟩,⟨(R u44 Z2175 44),(R (R (R Z5469 u22 22) u36 36) u56 56),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2857,Z6386,Z2857,Z2857⟩⟩,⟨⟨Z506,(R Z4064 u22 22),Z7482,Z506⟩,⟨(R u27 Z1364 27),(R Z5014 u36 36),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2380,Z5722,Z2380,Z2380⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6673,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z737,Z4248,Z7684,Z737⟩,⟨(R u27 Z1559 27),Z5136,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2553,(R Z5858 u56 56),Z2553,Z2553⟩,⟨Z3262,Z7115,Z3262,Z3262⟩⟩,⟨⟨Z921,Z4426,Z921,Z921⟩,⟨(R u37 Z1883 37),(R Z5322 u22 22),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2691,Z6212,Z2691,Z2691⟩,⟨Z3446,Z7211,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3536,(R Z7256 u98 98),(R u1 Z15 1)⟩,⟨(R u91 Z970 91),Z4490,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1958,Z5371,Z1958,Z1958⟩,⟨Z2753,(R (R Z6264 u77 77) u104 104),Z2753,Z2753⟩⟩,⟨⟨Z345,Z3786,(R Z7396 u77 77),Z345⟩,⟨(R Z1200 u85 85),Z4668,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z5504 u22 22) u56 56),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z2928 57),Z6486,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z565,(R Z4132 u22 22),(R Z7540 u104 104),Z565⟩,⟨(R u91 Z1393 91),(R Z5073 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2429,(R (R Z5764 u36 36) u56 56),Z2429,Z2429⟩,⟨(R u121 Z3136 121),Z7047,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z784,Z4312,(R Z7763 u98 98),Z784⟩,⟨(R u30 Z1620 30),Z5163,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2593 u98 98),(R Z6105 u77 77),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3295,(R Z7149 u104 104),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,Z7288,(R u65 Z31 65)⟩,⟨(R Z1014 u4 4),Z4536,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z2000 101),(R Z5414 u56 56),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2796,Z6316,Z2796,Z2796⟩⟩,⟨⟨(R u8 Z373 8),Z3825,Z7431,(R u8 Z373 8)⟩,⟨Z1245,Z4708,Z1245,Z1245⟩,⟨(R Z2325 u77 77),(R Z5583 u56 56),(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨(R u121 Z2944 121),(R Z6562 u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z671,Z4164,(R Z7647 u98 98),Z671⟩,⟨(R u91 Z1427 91),(R Z5090 u22 22),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2445,Z5793,Z2445,Z2445⟩,⟨Z3186,(R Z7067 u77 77),Z3186,Z3186⟩⟩,⟨⟨Z813,(R (R Z4356 u22 22) u56 56),(R Z7806 u104 104),Z813⟩,⟨Z1657,(R Z5183 u56 56),Z1657,Z1657⟩,⟨Z2644,(R Z6137 u104 104),Z2644,Z2644⟩,⟨Z3311,Z7172,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3665,(R (R Z7312 u77 77) u104 104),(R u1 Z103 1)⟩,⟨(R u68 Z1034 68),(R (R Z4576 u36 36) u56 56),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u44 Z2130 44),(R Z5447 u22 22),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R Z2831 u56 56),Z6344,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z488,Z3874,(R Z7463 u104 104),Z488⟩,⟨Z1307,(R Z4917 u56 56),Z1307,Z1307⟩,⟨Z2362,Z5655,Z2362,Z2362⟩,⟨(R u121 Z2976 121),(R Z6618 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u30 (R u6 Z691 6) 30),Z4198,(R Z7665 u104 104),(R u30 (R u6 Z691 6) 30)⟩,⟨(R u30 Z1510 30),Z5116,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2484 u108 108),(R Z5832 u56 56),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3234,Z7089,Z3234,Z3234⟩⟩,⟨⟨Z898,Z4398,Z7849,Z898⟩,⟨Z1797,(R Z5272 u36 36),Z1797,Z1797⟩,⟨Z2678,(R Z6172 u77 77),Z2678,Z2678⟩,⟨Z3376,(R Z7194 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3745,(R (R Z7357 u77 77) u98 98),(R u68 Z183 68)⟩,⟨(R u21 Z1151 21),Z4624,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2214,(R Z5480 u22 22),Z2214,Z2214⟩,⟨Z2889,Z6396,Z2889,Z2889⟩⟩,⟨⟨Z510,Z4080,(R Z7502 u98 98),Z510⟩,⟨(R u27 Z1371 27),Z5026,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2386,(R Z5734 u56 56),Z2386,Z2386⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6681,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z757,Z4264,(R Z7736 u98 98),Z757⟩,⟨(R u27 Z1566 27),(R Z5144 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2560,(R Z5869 u56 56),Z2560,Z2560⟩,⟨Z3267,(R (R Z7129 u98 98) u104 104),Z3267,Z3267⟩⟩,⟨⟨Z926,Z4440,Z926,Z926⟩,⟨(R u101 Z1890 101),Z5335,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2696,Z6225,Z2696,Z2696⟩,⟨Z3472,(R Z7228 u98 98),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3568,(R Z7266 u104 104),(R u65 Z19 65)⟩,⟨(R u91 Z979 91),Z4502,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1962 37),(R Z5377 u36 36),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6280 u77 77),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R Z349 u72 72),Z3795,(R Z7403 u104 104),(R Z349 u72 72)⟩,⟨(R u8 Z1209 8),Z4676,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2276,(R Z5508 u22 22),Z2276,Z2276⟩,⟨(R u121 Z2932 121),(R Z6534 u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z593 68),Z4140,(R Z7544 u104 104),(R u68 Z593 68)⟩,⟨(R u27 Z1398 27),Z5077,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2433,(R (R Z5770 u36 36) u56 56),Z2433,Z2433⟩,⟨(R u121 Z3143 121),Z7051,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u8 Z791 8),(R Z4324 u22 22),(R Z7767 u98 98),(R u8 Z791 8)⟩,⟨Z1631,Z5171,Z1631,Z1631⟩,⟨Z2613,Z6111,Z2613,Z2613⟩,⟨Z3299,Z7159,Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R Z7293 u77 77),Z35⟩,⟨Z1019,Z4544,Z1019,Z1019⟩,⟨(R u57 Z2067 57),(R Z5425 u22 22),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2800,(R Z6320 u104 104),Z2800,Z2800⟩⟩,⟨⟨(R u65 Z434 65),Z3837,(R (R Z7445 u98 98) u104 104),(R u65 Z434 65)⟩,⟨(R Z1251 u72 72),(R Z4716 u56 56),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2339,Z5600,Z2339,Z2339⟩,⟨(R u57 Z2948 57),(R Z6572 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u30 Z677 30),Z4172,(R Z7651 u98 98),(R u30 Z677 30)⟩,⟨Z1446,(R Z5095 u22 22),Z1446,Z1446⟩,⟨Z2450,Z5801,Z2450,Z2450⟩,⟨Z3196,Z7073,Z3196,Z3196⟩⟩,⟨⟨Z822,(R Z4366 u22 22),(R Z7810 u104 104),Z822⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5189 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2649,Z6153,Z2649,Z2649⟩,⟨Z3315,(R (R Z7178 u77 77) u98 98),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3689,(R (R Z7333 u77 77) u98 98),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z4588 u36 36),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z2150,(R (R Z5454 u22 22) u36 36),Z2150,Z2150⟩,⟨Z2839,(R Z6362 u98 98),Z2839,Z2839⟩⟩,⟨⟨Z495,Z3882,(R Z7467 u104 104),Z495⟩,⟨Z1347,(R Z4960 u22 22),Z1347,Z1347⟩,⟨Z2368,(R Z5676 u56 56),Z2368,Z2368⟩,⟨(R u121 Z2980 121),(R Z6624 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R (R Z722 u70 70) u77 77) u94 94),Z4212,Z7676,(R (R (R Z722 u70 70) u77 77) u94 94)⟩,⟨(R u30 Z1519 30),Z5125,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u57 Z2490 57),(R Z5847 u56 56),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3247,Z7093,Z3247,Z3247⟩⟩,⟨⟨(R Z909 u22 22),(R Z4408 u56 56),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1814,Z5297,Z1814,Z1814⟩,⟨Z2683,Z6186,Z2683,Z2683⟩,⟨Z3384,Z7199,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3753,(R (R Z7362 u77 77) u104 104),(R (R u68 Z190 68) u72 72)⟩,⟨Z1180,Z4638,Z1180,Z1180⟩,⟨(R Z2221 u108 108),(R Z5487 u22 22),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2896,(R Z6455 u98 98),Z2896,Z2896⟩⟩,⟨⟨(R u27 Z522 27),Z4094,Z7507,(R u27 Z522 27)⟩,⟨(R u91 Z1380 91),Z5039,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2394,(R Z5739 u56 56),Z2394,Z2394⟩,⟨Z3089,Z6694,Z3089,Z3089⟩⟩,⟨⟨Z768,Z4278,(R (R Z7743 u98 98) u104 104),Z768⟩,⟨(R u91 Z1580 91),(R Z5150 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2565,(R Z5890 u77 77),Z2565,Z2565⟩,⟨Z3274,(R Z7134 u98 98),Z3274,Z3274⟩⟩,⟨⟨Z930,(R Z4454 u56 56),Z930,Z930⟩,⟨(R u101 Z1894 101),Z5341,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2700,(R Z6236 u77 77),Z2700,Z2700⟩,⟨Z3496,Z7233,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R Z7270 u104 104),(R u65 Z23 65)⟩,⟨Z989,Z4512,Z989,Z989⟩,⟨(R u37 Z1972 37),Z5390,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2786,Z6294,Z2786,Z2786⟩⟩,⟨⟨(R u8 (R u6 Z356 6) 8),Z3813,Z7408,(R u8 (R u6 Z356 6) 8)⟩,⟨Z1229,Z4684,Z1229,Z1229⟩,⟨(R u37 Z2290 37),Z5525,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2936 121),(R (R Z6540 u98 98) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z605 68),Z4148,Z7555,(R u68 Z605 68)⟩,⟨(R u27 Z1403 27),Z5082,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2437,(R Z5776 u36 36),Z2437,Z2437⟩,⟨Z3158,(R Z7056 u77 77),Z3158,Z3158⟩⟩,⟨⟨Z796,(R (R Z4332 u22 22) u36 36),(R Z7773 u104 104),Z796⟩,⟨Z1649,Z5175,Z1649,Z1649⟩,⟨Z2626,Z6121,Z2626,Z2626⟩,⟨Z3303,Z7163,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R (R Z7299 u77 77) u104 104),(R u1 Z43 1)⟩,⟨Z1026,Z4552,Z1026,Z1026⟩,⟨(R u121 Z2100 121),(R Z5431 u22 22),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2804,Z6329,Z2804,Z2804⟩⟩,⟨⟨Z471,Z3858,(R Z7450 u98 98),Z471⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4722,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2348,(R Z5611 u36 36),Z2348,Z2348⟩,⟨(R u57 Z2952 57),(R Z6605 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u30 Z681 30),Z4180,Z7656,(R u30 Z681 30)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5100 u22 22),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2455,(R Z5813 u56 56),Z2455,Z2455⟩,⟨(R Z3206 u94 94),Z7078,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R Z828 u72 72),Z4376,(R Z7814 u104 104),(R Z828 u72 72)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5204 u56 56),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6160,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3325,(R Z7184 u77 77),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3694,(R Z7338 u77 77),(R u65 Z126 65)⟩,⟨Z1134,Z4596,Z1134,Z1134⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z5462 u22 22),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2853,(R Z6372 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z499,Z4050,Z7478,Z499⟩,⟨(R Z1356 u94 94),Z4991,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2376,(R Z5702 u56 56),Z2376,Z2376⟩,⟨Z2999,Z6653,Z2999,Z2999⟩⟩,⟨⟨Z726,Z4228,Z7680,Z726⟩,⟨(R u30 (R Z1526 u22 22) 30),Z5131,(R u30 (R Z1526 u22 22) 30),(R u30 (R Z1526 u22 22) 30)⟩,⟨(R u121 Z2529 121),Z5851,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3257,(R Z7110 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z914,Z4416,Z914,Z914⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5315 u22 22),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2687,(R Z6201 u104 104),Z2687,Z2687⟩,⟨Z3417,Z7206,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3761,(R (R Z7374 u77 77) u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1184,Z4650,Z1184,Z1184⟩,⟨(R u44 Z2227 44),(R Z5492 u22 22),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z2906 u104 104),(R Z6462 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u91 Z546 91),Z4112,(R Z7522 u98 98),(R u91 Z546 91)⟩,⟨(R u91 Z1384 91),Z5061,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2406,(R Z5749 u56 56),Z2406,Z2406⟩,⟨(R Z3101 u108 108),Z6712,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z773 u77 77),Z4288,(R (R Z7747 u98 98) u104 104),(R Z773 u77 77)⟩,⟨(R u91 Z1590 91),(R Z5154 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2574,Z5930,Z2574,Z2574⟩,⟨Z3283,Z7139,Z3283,Z3283⟩⟩,⟨⟨Z934,Z4468,Z934,Z934⟩,⟨(R u101 Z1898 101),Z5352,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6245 u77 77),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3512,Z7237,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3522,(R Z7253 u98 98),(R u1 Z9 1)⟩,⟨(R u27 Z954 27),Z4484,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1904 101),Z5366,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u101 Z2734 101),(R (R Z6261 u77 77) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u8 Z308 8),Z3780,(R Z7390 u77 77),(R u8 Z308 8)⟩,⟨(R Z1197 u85 85),Z4662,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2236 44),(R Z5498 u22 22),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R Z2911 u104 104),Z6476,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u91 Z557 91),Z4126,(R Z7530 u98 98),(R u91 Z557 91)⟩,⟨(R u91 Z1390 91),(R Z5069 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2420,(R Z5761 u36 36),Z2420,Z2420⟩,⟨(R u57 Z3112 57),(R Z7043 u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u8 Z779 8),Z4302,(R Z7760 u98 98),(R u8 Z779 8)⟩,⟨(R u91 Z1598 91),Z5160,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2590 u98 98),Z6102,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3292,(R Z7146 u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3602,Z7282,(R u65 Z28 65)⟩,⟨Z1011,Z4528,Z1011,Z1011⟩,⟨(R u101 Z1997 101),(R Z5404 u56 56),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2793,(R Z6310 u98 98),Z2793,Z2793⟩⟩,⟨⟨(R u8 (R u6 Z367 6) 8),Z3822,Z7428,(R u8 (R u6 Z367 6) 8)⟩,⟨Z1238,(R Z4696 u56 56),Z1238,Z1238⟩,⟨(R u101 Z2310 101),Z5570,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2941 121),(R Z6558 u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4158,(R Z7643 u98 98),(R Z640 u5 5)⟩,⟨(R u91 Z1424 91),Z5087,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2442 44),(R (R Z5785 u36 36) u56 56),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u30 Z3176 30),(R Z7064 u77 77),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨Z807,(R Z4348 u22 22),(R Z7803 u104 104),Z807⟩,⟨(R Z1654 u94 94),Z5180,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2639,(R Z6131 u98 98),Z2639,Z2639⟩,⟨Z3308,Z7168,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R Z7305 u77 77),(R u65 Z69 65)⟩,⟨(R u68 Z1031 68),(R Z4568 u36 36),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z2117,(R Z5441 u22 22),Z2117,Z2117⟩,⟨(R Z2827 u56 56),Z6340,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z481,Z3864,Z7457,Z481⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4732,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2356,(R Z5647 u56 56),Z2356,Z2356⟩,⟨(R u121 Z2973 121),(R Z6613 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u30 (R u6 Z688 6) 30),Z4192,(R Z7662 u104 104),(R u30 (R u6 Z688 6) 30)⟩,⟨(R u30 Z1504 30),(R Z5111 u56 56),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2477,Z5822,Z2477,Z2477⟩,⟨Z3211,(R Z7085 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z866 65),Z4388,Z7836,(R u65 Z866 65)⟩,⟨(R Z1786 u36 36),(R Z5216 u22 22),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2675,Z6168,Z2675,Z2675⟩,⟨Z3372,Z7190,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3737,(R (R Z7353 u77 77) u98 98),(R u68 Z176 68)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u94 94),Z4614,(R (R (R Z1146 u70 70) u85 85) u94 94),(R (R (R Z1146 u70 70) u85 85) u94 94)⟩,⟨Z2181,(R (R Z5470 u22 22) u36 36),Z2181,Z2181⟩,⟨Z2858,Z6388,Z2858,Z2858⟩⟩,⟨⟨Z507,Z4066,Z7483,Z507⟩,⟨(R u27 Z1367 27),(R Z5018 u36 36),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2381,Z5723,Z2381,Z2381⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6674,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z739,Z4250,Z7685,Z739⟩,⟨(R u27 Z1560 27),Z5137,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2554,Z5860,Z2554,Z2554⟩,⟨Z3263,Z7116,Z3263,Z3263⟩⟩,⟨⟨Z922,Z4428,Z922,Z922⟩,⟨(R u37 Z1885 37),(R (R Z5323 u22 22) u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2692,Z6218,Z2692,Z2692⟩,⟨Z3447,Z7212,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3539,(R Z7257 u104 104),(R u1 Z16 1)⟩,⟨(R u91 Z971 91),Z4496,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1959 37),(R Z5373 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z6272 u77 77),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z346,Z3787,Z7399,Z346⟩,⟨Z1201,Z4670,Z1201,Z1201⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z5505 u22 22) u56 56),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2929 57),Z6488,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u44 Z569 44),Z4134,(R Z7541 u104 104),(R u44 Z569 44)⟩,⟨Z1394,Z5074,Z1394,Z1394⟩,⟨Z2430,(R Z5765 u36 36),Z2430,Z2430⟩,⟨(R u121 Z3137 121),Z7048,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u8 Z785 8),(R Z4316 u22 22),(R Z7764 u98 98),(R u8 Z785 8)⟩,⟨(R u30 Z1621 30),Z5164,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2594,(R Z6106 u77 77),Z2594,Z2594⟩,⟨Z3296,(R Z7150 u104 104),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,Z7289,(R u65 Z32 65)⟩,⟨(R Z1015 u4 4),(R Z4538 u56 56),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R Z2009 u104 104),Z5415,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2797,(R Z6317 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u8 (R Z378 u4 4) 8),Z3830,Z7432,(R u8 (R Z378 u4 4) 8)⟩,⟨(R Z1248 u72 72),(R Z4710 u56 56),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2329,Z5591,Z2329,Z2329⟩,⟨(R u121 Z2945 121),(R Z6564 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u6 Z673 6),Z4166,(R Z7648 u98 98),(R u6 Z673 6)⟩,⟨(R u91 Z1428 91),(R Z5091 u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2446 44),(R Z5798 u56 56),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3187,Z7068,Z3187,Z3187⟩⟩,⟨⟨Z815,(R Z4358 u22 22),(R Z7807 u104 104),Z815⟩,⟨(R Z1658 u94 94),Z5184,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2645,(R Z6138 u104 104),Z2645,Z2645⟩,⟨Z3312,(R Z7173 u77 77),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3666,(R Z7314 u77 77),(R u1 Z104 1)⟩,⟨(R u68 Z1035 68),(R Z4578 u36 36),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u44 Z2132 44),(R (R Z5450 u22 22) u56 56),(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨Z2833,Z6345,Z2833,Z2833⟩⟩,⟨⟨Z489,Z3875,(R Z7464 u104 104),Z489⟩,⟨(R u30 Z1324 30),Z4939,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2365,Z5656,Z2365,Z2365⟩,⟨(R u121 Z2977 121),(R Z6620 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z710,Z4204,(R Z7666 u104 104),Z710⟩,⟨(R u30 Z1512 30),(R Z5117 u36 36),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R Z2485 u104 104),(R Z5834 u56 56),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3239,Z7090,Z3239,Z3239⟩⟩,⟨⟨(R Z904 u22 22),Z4400,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1799,(R Z5294 u56 56),Z1799,Z1799⟩,⟨Z2679,Z6173,Z2679,Z2679⟩,⟨Z3378,Z7196,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3746,(R (R Z7358 u77 77) u98 98),(R u68 Z187 68)⟩,⟨(R u21 Z1152 21),Z4626,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2217 u108 108),(R Z5481 u22 22),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2890,Z6397,Z2890,Z2890⟩⟩,⟨⟨Z511,(R Z4084 u36 36),Z7503,Z511⟩,⟨(R u27 Z1377 27),Z5029,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2388,Z5735,Z2388,Z2388⟩,⟨Z3052,Z6684,Z3052,Z3052⟩⟩,⟨⟨Z758,Z4268,(R Z7737 u98 98),Z758⟩,⟨(R u27 Z1570 27),Z5146,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2562,(R Z5870 u56 56),Z2562,Z2562⟩,⟨Z3268,(R Z7131 u98 98),Z3268,Z3268⟩⟩,⟨⟨Z927,Z4444,Z927,Z927⟩,⟨(R u101 Z1891 101),(R Z5336 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2697,Z6228,Z2697,Z2697⟩,⟨Z3488,Z7229,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R Z7267 u104 104),(R u65 Z20 65)⟩,⟨(R u91 Z980 91),Z4504,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1969 37),(R (R Z5378 u36 36) u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2780,(R Z6285 u77 77),Z2780,Z2780⟩⟩,⟨⟨(R Z350 u72 72),Z3799,Z7405,(R Z350 u72 72)⟩,⟨(R u8 Z1218 8),(R Z4678 u56 56),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z2278 37),Z5512,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2933 121),(R Z6536 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z596 68),Z4142,(R Z7545 u104 104),(R u68 Z596 68)⟩,⟨(R u27 Z1399 27),(R Z5078 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2434,(R Z5771 u36 36),Z2434,Z2434⟩,⟨(R u121 Z3144 121),Z7052,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u8 Z792 8),(R Z4326 u22 22),(R Z7770 u104 104),(R u8 Z792 8)⟩,⟨Z1640,Z5172,Z1640,Z1640⟩,⟨Z2616,Z6112,Z2616,Z2616⟩,⟨Z3300,Z7160,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3635,(R Z7295 u77 77),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u68 Z1021 68),Z4546,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u57 Z2070 57),(R (R Z5427 u22 22) u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2801,Z6325,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z441 65),Z3839,(R Z7447 u98 98),(R u65 Z441 65)⟩,⟨(R Z1252 u72 72),(R Z4718 u56 56),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2341,Z5601,Z2341,Z2341⟩,⟨(R u57 Z2949 57),Z6590,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z678,(R Z4174 u56 56),(R Z7652 u104 104),Z678⟩,⟨Z1447,(R Z5097 u22 22),Z1447,Z1447⟩,⟨Z2451,(R Z5803 u56 56),Z2451,Z2451⟩,⟨Z3198,(R Z7074 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R Z824 u72 72),(R Z4368 u22 22),(R Z7811 u104 104),(R Z824 u72 72)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5190,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2651,Z6154,Z2651,Z2651⟩,⟨Z3316,(R Z7179 u77 77),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3690,(R Z7334 u77 77),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4592,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z2162,(R Z5457 u22 22),Z2162,Z2162⟩,⟨Z2840,(R Z6364 u98 98),Z2840,Z2840⟩⟩,⟨⟨Z496,Z3883,Z7474,Z496⟩,⟨Z1353,(R (R Z4962 u22 22) u56 56),Z1353,Z1353⟩,⟨Z2369,(R Z5689 u56 56),Z2369,Z2369⟩,⟨(R u121 Z2981 121),(R Z6625 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4216 u36 36),Z7677,(R (R Z723 u70 70) u94 94)⟩,⟨(R u30 (R Z1521 u22 22) 30),Z5127,(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨(R u121 Z2516 121),(R Z5848 u56 56),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3251,Z7094,Z3251,Z3251⟩⟩,⟨⟨Z910,Z4410,Z910,Z910⟩,⟨Z1815,(R Z5303 u56 56),Z1815,Z1815⟩,⟨Z2684,Z6188,Z2684,Z2684⟩,⟨Z3394,Z7200,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3754,(R (R Z7371 u77 77) u104 104),(R u68 Z191 68)⟩,⟨Z1181,Z4640,Z1181,Z1181⟩,⟨Z2222,(R Z5488 u22 22),Z2222,Z2222⟩,⟨Z2898,(R Z6456 u98 98),Z2898,Z2898⟩⟩,⟨⟨(R u27 Z531 27),Z4096,Z7508,(R u27 Z531 27)⟩,⟨(R u91 Z1381 91),(R Z5043 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2401,(R Z5743 u56 56),Z2401,Z2401⟩,⟨Z3096,Z6696,Z3096,Z3096⟩⟩,⟨⟨Z770,Z4280,(R (R Z7744 u98 98) u104 104),Z770⟩,⟨(R u91 Z1584 91),(R Z5151 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2567,Z5894,Z2567,Z2567⟩,⟨Z3276,(R Z7135 u98 98),Z3276,Z3276⟩⟩,⟨⟨Z931,(R Z4456 u56 56),Z931,Z931⟩,⟨(R u101 Z1895 101),Z5345,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2703 37),(R Z6237 u77 77),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3508,Z7234,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3577,(R Z7271 u104 104),(R u65 Z24 65)⟩,⟨Z993,(R Z4516 u36 36),Z993,Z993⟩,⟨(R u37 Z1973 37),Z5391,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2788,Z6296,Z2788,Z2788⟩⟩,⟨⟨(R u8 (R u6 Z357 6) 8),Z3814,Z7409,(R u8 (R u6 Z357 6) 8)⟩,⟨Z1231,Z4686,Z1231,Z1231⟩,⟨(R u37 Z2291 37),(R Z5538 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2937 121),(R Z6550 u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z608 68),(R Z4150 u36 36),Z7557,(R u68 Z608 68)⟩,⟨(R u27 Z1404 27),Z5083,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2438,(R (R Z5779 u36 36) u56 56),Z2438,Z2438⟩,⟨(R u30 Z3167 30),(R (R Z7058 u77 77) u98 98),(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨(R u8 Z797 8),(R Z4336 u22 22),(R Z7774 u104 104),(R u8 Z797 8)⟩,⟨Z1650,Z5176,Z1650,Z1650⟩,⟨Z2627,Z6122,Z2627,Z2627⟩,⟨Z3304,Z7164,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R Z7301 u77 77),(R u1 Z44 1)⟩,⟨(R u68 Z1027 68),(R Z4556 u36 36),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u121 Z2102 121),(R Z5432 u22 22),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2805,Z6332,Z2805,Z2805⟩⟩,⟨⟨Z472,Z3859,(R Z7451 u98 98),Z472⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4724,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2351 u38 38),(R (R Z5613 u36 36) u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z2953 57),(R Z6606 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u6 Z682 6),Z4182,Z7657,(R u6 Z682 6)⟩,⟨(R (R Z1496 u77 77) u94 94),(R Z5105 u36 36),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2459,Z5817,Z2459,Z2459⟩,⟨(R Z3207 u94 94),Z7079,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R Z829 u72 72),Z4378,(R Z7815 u104 104),(R Z829 u72 72)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5206,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6161,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3326,(R Z7185 u77 77),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3696,(R Z7339 u77 77),(R u65 Z127 65)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u94 94),Z4598,(R (R (R Z1142 u70 70) u85 85) u94 94),(R (R (R Z1142 u70 70) u85 85) u94 94)⟩,⟨(R Z2168 u98 98),(R Z5463 u22 22),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2854,Z6381,Z2854,Z2854⟩⟩,⟨⟨Z500,Z4052,Z7479,Z500⟩,⟨Z1357,(R Z4998 u56 56),Z1357,Z1357⟩,⟨Z2377,(R Z5703 u56 56),Z2377,Z2377⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6654,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z728,Z4230,Z7681,Z728⟩,⟨Z1553,Z5132,Z1553,Z1553⟩,⟨Z2537,Z5852,Z2537,Z2537⟩,⟨Z3258,Z7112,Z3258,Z3258⟩⟩,⟨⟨Z916,Z4420,Z916,Z916⟩,⟨(R u37 Z1879 37),(R Z5316 u22 22),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2688,(R Z6202 u104 104),Z2688,Z2688⟩,⟨Z3441,(R Z7207 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),Z3762,(R (R Z7375 u77 77) u104 104),(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38)⟩,⟨Z1193,Z4652,Z1193,Z1193⟩,⟨(R u44 Z2229 44),(R Z5493 u22 22),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2907,(R Z6464 u104 104),Z2907,Z2907⟩⟩,⟨⟨(R u91 Z548 91),Z4116,(R (R Z7523 u98 98) u104 104),(R u91 Z548 91)⟩,⟨(R u91 Z1385 91),Z5064,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2407,(R Z5753 u36 36),Z2407,Z2407⟩,⟨(R Z3102 u108 108),(R Z7037 u77 77),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z774 u77 77),Z4290,(R Z7755 u98 98),(R Z774 u77 77)⟩,⟨(R u91 Z1591 91),(R Z5155 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2578,Z5934,Z2578,Z2578⟩,⟨(R Z3285 u56 56),Z7141,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z935,Z4470,Z935,Z935⟩,⟨(R u101 Z1899 101),Z5356,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6246 u77 77),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3515,(R Z7248 u98 98),Z3515,Z3515⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41572 ok41572)
