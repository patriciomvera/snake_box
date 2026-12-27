import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s30208 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94568469331996) (lf 57349) (lf 57349)) (node (lf 26941055082509) (lf 9298167925027583557696) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 120959567364166) (lf 14430134419) (lf 14430134419)) (lf 132506990543024)) (node (node (lf 95118293049477) (lf 139650862661696) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 103363220307976) (lf 1482805) (lf 1482805)) (node (lf 139103322218709) (lf 7674584212968361459744) (lf 139103322218709) (lf 139103322218709)) (lf 140204511707326)) (node (node (lf 33537319477261) (lf 9371909843336049639448) (lf 33537319477261) (lf 33537319477261)) (node (lf 95509714830349899516968988) (lf 84671790792716) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6913040483) (lf 8117504231320823922724) (lf 6913040483) (lf 6913040483)) (lf 3293511)) (node (node (lf 1008911880453079192) (lf 8855464068462118993960) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1459221259480481796) (lf 8781713105571002810380) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132507057873069) (lf 8191246189211708604484) (lf 132507057873069) (lf 132507057873069)) (lf 1008913530189774888))) (node (node (node (lf 873787397950718084) (lf 117658348077086) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 130304812884133) (lf 136354878521446) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839151175) (lf 7231844337501482516506) (lf 5839151175) (lf 5839151175)) (lf 16980549861)) (node (node (lf 2080579607) (lf 139652339056726) (lf 2080579607) (lf 2080579607)) (node (lf 1564839) (lf 90169080578056) (lf 1564839) (lf 1564839)) (node (lf 105784551419033653416149022) (lf 8191147090228696973344) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1729450434148171840)) (node (node (lf 846764701413228684) (lf 1116985077033926684) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 7084401006900703232156) (lf 8117288045344570212364) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 134706081079493) (lf 108864268189756) (lf 134706081079493) (lf 134706081079493)) (lf 3178845)) (node (node (lf 95119098552453) (lf 1116998272247398444) (lf 95119098552453) (lf 95119098552453)) (node (lf 127007083520135) (lf 107762877497376) (lf 127007083520135) (lf 127007083520135)) (node (lf 69826438291503) (lf 8781650087062056714310) (lf 69826438291503) (lf 69826438291503)) (lf 116561655914580))) (node (node (node (lf 1543577607) (lf 139649252048936) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176731410598) (lf 9372026971011221946454) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 189122443116568) (lf 114359544709146) (lf 189122443116568) (lf 189122443116568)) (lf 16980599003)) (node (node (lf 88520954929289) (lf 139654889193596) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416524441) (lf 8117360100739585015816) (lf 12416524441) (lf 12416524441)) (node (lf 1144036915530088606) (lf 8191345248612301635616) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3162395)) (node (node (lf 12819095707) (lf 8855446047466539712540) (lf 12819095707) (lf 12819095707)) (node (lf 12819325087) (lf 114358605185036) (lf 12819325087) (lf 12819325087)) (node (lf 130857387704486) (lf 122059750096976) (lf 130857387704486) (lf 130857387704486)) (lf 3260781)) (node (node (lf 6912598055) (lf 9371972904725949218860) (lf 6912598055) (lf 6912598055)) (node (lf 876623) (lf 130852890460196) (lf 876623) (lf 876623)) (lf 1080995317913796782) (lf 1135030264486920288))) (node (node (node (lf 1188972293469052934) (lf 131953475846196) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 97318524526761) (lf 1117024664419172454) (lf 97318524526761) (lf 97318524526761)) (node (lf 1810525) (lf 8117459189826991996954) (lf 1810525) (lf 1810525)) (lf 139104664527037)) (node (node (lf 120409073885339) (lf 9297933715856727310360) (lf 120409073885339) (lf 120409073885339)) (node (lf 33539064504365) (lf 8781713103371979554824) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555735073) (lf 7305703376888051138596) (lf 53332555735073) (lf 53332555735073)) (lf 3408183)) (node (node (lf 10625756967207516225560) (lf 1035937876733116456) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115288670369) (lf 7305793435686459179020) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906726115) (lf 8781541988576371720240) (lf 15906726115) (lf 15906726115)) (lf 3211649)) (node (node (lf 3288670217) (lf 8855301948771138011194) (lf 3288670217) (lf 3288670217)) (node (lf 184724396580942) (lf 129754184122416) (lf 184724396580942) (lf 184724396580942)) (lf 7584194609) (lf 1144052856904466556)))) (node (node (node (node (lf 286727) (lf 105563585773596) (lf 286727) (lf 286727)) (node (lf 59926672416781) (lf 1117019164310814784) (lf 59926672416781) (lf 59926672416781)) (node (lf 6241820755) (lf 120960238452816) (lf 6241820755) (lf 6241820755)) (lf 2007251)) (node (node (lf 11544002701) (lf 15436677222) (lf 11544002701) (lf 11544002701)) (node (lf 134702859493557) (lf 120955406614536) (lf 134702859493557) (lf 134702859493557)) (node (lf 1135030266232520916) (lf 96767761055776) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 8523849841)) (node (node (lf 10478164998020239958042) (lf 8486529178191163850776) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 103916399599773) (lf 7674539165976971395084) (lf 103916399599773) (lf 103916399599773)) (node (lf 15772475619) (lf 8781641061171104284708) (lf 15772475619) (lf 15772475619)) (lf 3244363)) (node (node (lf 15235080355) (lf 1117024660258422824) (lf 15235080355) (lf 15235080355)) (node (lf 125907571875973) (lf 96767358402586) (lf 125907571875973) (lf 125907571875973)) (node (lf 139104396091621) (lf 8191345268403510935620) (lf 139104396091621) (lf 139104396091621)) (lf 1080971124630487086))) (node (node (node (lf 4630585349) (lf 95668786282536) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877965025444) (lf 1117010369559838804) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 122609976533143) (lf 8781370839695903424538) (lf 122609976533143) (lf 122609976533143)) (lf 16443547829)) (node (node (lf 10671562903) (lf 16644833376) (lf 10671562903) (lf 10671562903)) (node (lf 1515577) (lf 7305649318299359805448) (lf 1515577) (lf 1515577)) (node (lf 123710025195679) (lf 8117414157129253093408) (lf 123710025195679) (lf 123710025195679)) (lf 3178761)) (node (node (lf 990895282651873420) (lf 6862999529118679597084) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298010295745849426076) (lf 90169349013516) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1099008066820260036) (lf 130854501072956) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3293533)) (node (node (lf 99517413499013) (lf 136352865026092) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 122056528871456) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 110621361578709332299202606) (lf 8781650092559614853200) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 126457260564582))) (node (node (node (lf 10134560903) (lf 13423181868) (lf 10134560903) (lf 10134560903)) (node (lf 35737416622121) (lf 9298194964217533874272) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376087579) (lf 8117360110635189665818) (lf 6376087579) (lf 6376087579)) (lf 17114816699)) (node (node (lf 101165338640520) (lf 7822176175558769311768) (lf 101165338640520) (lf 101165338640520)) (node (lf 138001528627387) (lf 8781496930589865377800) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510338141) (lf 8781650066171335786528) (lf 6510338141) (lf 6510338141)) (lf 3211553)) (node (node (lf 8191210140627843104918) (lf 1117019161894895644) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325151) (lf 130851279847436) (lf 17114325151) (lf 17114325151)) (node (lf 7584145509) (lf 129757271130206) (lf 7584145509) (lf 7584145509)) (lf 3244399)) (node (node (lf 15503532199) (lf 900825490267832366) (lf 15503532199) (lf 15503532199)) (node (lf 1794243) (lf 1622086) (lf 1794243) (lf 1794243)) (lf 1974385) (lf 1080989267981631588))) (node (node (node (lf 756688309476966532) (lf 123157785346106) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 132503030849705) (lf 76974940848136) (lf 132503030849705) (lf 132503030849705)) (node (lf 68725718556701) (lf 8191291202118238208026) (lf 68725718556701) (lf 68725718556701)) (lf 1139548161054572732)) (node (node (lf 837756402579759250) (lf 8855274908481676066840) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723570860077) (lf 1146892) (lf 68723570860077) (lf 68723570860077)) (node (lf 794657) (lf 8707655926492527198244) (lf 794657) (lf 794657)) (lf 3375425)) (node (node (lf 123705863954589) (lf 7896161319033439420456) (lf 123705863954589) (lf 123705863954589)) (node (lf 869299194305052832) (lf 8707745985290935238668) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1126030764565946594) (lf 8191345257408394657840) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 1638595)) (node (node (lf 97318121824393) (lf 9298167921729048674362) (lf 97318121824393) (lf 97318121824393)) (node (lf 184725470445649) (lf 114361826410556) (lf 184725470445649) (lf 184725470445649)) (lf 925777) (lf 105563317338136)))) (node (node (node (node (lf 1335429) (lf 125354795368476) (lf 1335429) (lf 1335429)) (node (lf 59927477723149) (lf 1135043458425126976) (lf 59927477723149) (lf 59927477723149)) (node (lf 134705007206597) (lf 122060555403356) (lf 134705007206597) (lf 134705007206597)) (lf 137455329886418)) (node (node (lf 1425566) (lf 17047289982) (lf 1425566) (lf 1425566)) (node (lf 1098981675520925860) (lf 5903651732698609958920) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1135030266232471708) (lf 114359947362336) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8523751489)) (node (node (lf 121506840682651) (lf 1117024659184680984) (lf 121506840682651) (lf 121506840682651)) (node (lf 139101174472885) (lf 8781343810401557757964) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876069) (lf 107763951239216) (lf 1876069) (lf 1876069)) (lf 3244369)) (node (node (lf 88255274378863047984037892) (lf 6862999537914772619308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276495052932) (lf 114359544709146) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1135039063399416036) (lf 8781650085962545086532) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 109964250529850))) (node (node (node (lf 9463472261) (lf 13423149096) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 9372081013107238862932) (lf 1433647) (lf 1433647)) (node (lf 122060220711062) (lf 7674584209669826576410) (lf 122060220711062) (lf 122060220711062)) (lf 16712106168)) (node (node (lf 14429642899) (lf 16644866148) (lf 14429642899) (lf 14429642899)) (node (lf 3825541145) (lf 96766150443016) (lf 3825541145) (lf 3825541145)) (node (lf 140202699612375) (lf 8117450185926272122912) (lf 140202699612375) (lf 140202699612375)) (lf 3293449)) (node (node (lf 88521357615255) (lf 9297996768450533867548) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592287) (lf 7674584201973245181964) (lf 4362592287) (lf 4362592287)) (node (lf 1099008066820014244) (lf 122058944790596) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3244383)) (node (node (lf 6641602578041397330052) (lf 8412724198492798189612) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912455598217) (lf 96768029491236) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507192090799) (lf 8781713150650979549278) (lf 132507192090799) (lf 132507192090799)) (lf 1080980471888609364))) (node (node (node (lf 1368199) (lf 131952938975276) (lf 1368199) (lf 1368199)) (node (lf 62125695672361) (lf 9372026976508780085344) (lf 62125695672361) (lf 62125695672361)) (node (lf 16846135515) (lf 8117414153830718210074) (lf 16846135515) (lf 16846135515)) (lf 2072701)) (node (node (lf 50031738724379) (lf 8486258962213521129496) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004373065261210) (lf 8191246156226359771144) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6510338081) (lf 107763145932836) (lf 6510338081) (lf 6510338081)) (lf 3440943)) (node (node (lf 35736342732825) (lf 8855211866882985787432) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362575905) (lf 8117360102938608271372) (lf 4362575905) (lf 4362575905)) (node (lf 197919610028132) (lf 7674728336952530599984) (lf 197919610028132) (lf 197919610028132)) (lf 3391859)) (node (node (lf 15503581351) (lf 8264979113515059462196) (lf 15503581351) (lf 15503581351)) (node (lf 5436465223) (lf 1933420) (lf 5436465223) (lf 5436465223)) (lf 925807) (lf 136355549569136))) (node (node (node (lf 900812294652502148) (lf 116561118134336) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 132504104607917) (lf 6936606350433440595976) (lf 132504104607917) (lf 132504104607917)) (node (lf 12839492372788973043740) (lf 8781641055673546145818) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 2089087)) (node (node (lf 981886983952621714) (lf 9371810764144247308312) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738221912093) (lf 108861046964236) (lf 35738221912093) (lf 35738221912093)) (node (lf 123710025113761) (lf 7674728330355460833316) (lf 123710025113761) (lf 123710025113761)) (lf 3227973)) (node (node (lf 106113677893785) (lf 1117009267095404584) (lf 106113677893785) (lf 106113677893785)) (node (lf 581699) (lf 8707754992490189996044) (lf 581699) (lf 581699)) (node (lf 68727060930661) (lf 8781650074967428808752) (lf 68727060930661) (lf 68727060930661)) (lf 17047249022)) (node (node (lf 101716705222793) (lf 136352865189952) (lf 101716705222793) (lf 101716705222793)) (node (lf 16107839688) (lf 130854501072956) (lf 16107839688) (lf 16107839688)) (lf 132507192107217) (lf 123155503644696)))) (node (node (node (node (lf 1597575) (lf 138548935098396) (lf 1597575) (lf 1597575)) (node (lf 103915728511117) (lf 1144031966519083094) (lf 103915728511117) (lf 103915728511117)) (node (lf 134154714497220) (lf 130856782774366) (lf 134154714497220) (lf 134154714497220)) (lf 16980582645)) (node (node (lf 14161207443) (lf 139652204838996) (lf 14161207443) (lf 14161207443)) (node (lf 1396149973103722518) (lf 7231817306008113594376) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 53332690001951) (lf 130852622024736) (lf 53332690001951) (lf 53332690001951)) (lf 8389402689)) (node (node (lf 103914654638221) (lf 9372080980121890029592) (lf 103914654638221) (lf 103914654638221)) (node (lf 103915996946589) (lf 6936696424625011425292) (lf 103915996946589) (lf 103915996946589)) (node (lf 59930162274341) (lf 122057602613296) (lf 59930162274341) (lf 59930162274341)) (lf 3211609)) (node (node (lf 99517413499043) (lf 9297996777246626889772) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027664488512300269574) (lf 130852219371546) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1135039063399366828) (lf 8191345269503022563398) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 1035935129564659776))) (node (node (node (lf 13221601413) (lf 125355600674856) (lf 13221601413) (lf 13221601413)) (node (lf 12819243183) (lf 9371954913417183887446) (lf 12819243183) (lf 12819243183)) (node (lf 6510256153) (lf 96767358402586) (lf 6510256153) (lf 6510256153)) (lf 2056315)) (node (node (lf 1253401) (lf 138554572243056) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 122054918258696) (lf 16711622837) (lf 16711622837)) (node (lf 1144037465621479638) (lf 8117459193125526880288) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3244301)) (node (node (lf 10805829783) (lf 1080973872201596956) (lf 10805829783) (lf 10805829783)) (node (lf 12953575599) (lf 96766418878476) (lf 12953575599) (lf 12953575599)) (node (lf 6912794663) (lf 122059079008326) (lf 6912794663) (lf 6912794663)) (lf 3309929)) (node (node (lf 8412526040113556504708) (lf 9298167914032467279916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514207752328) (lf 114360215797796) (lf 110514207752328) (lf 110514207752328)) (lf 131407411994799) (lf 1026943873429831776))) (node (node (node (lf 1122313) (lf 13423198254) (lf 1122313) (lf 1122313)) (node (lf 11216124826914795126824) (lf 8855473108646722584676) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14967070875) (lf 8117450182627737239578) (lf 14967070875) (lf 14967070875)) (lf 68726792364093)) (node (node (lf 87421711769747) (lf 8264916047727113371672) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738222026805) (lf 8707854069482969071624) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510321745) (lf 122056797306916) (lf 6510321745) (lf 6510321745)) (lf 3375413)) (node (node (lf 10625612834976808796184) (lf 8265006128515753967656) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115691323553) (lf 7231970430594467725324) (lf 106115691323553) (lf 106115691323553)) (node (lf 197919610011688) (lf 8781532981377116962864) (lf 197919610011688) (lf 197919610011688)) (lf 3187075)) (node (node (lf 26940786647049) (lf 9298023803242437673012) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731143) (lf 108863462883376) (lf 7449731143) (lf 7449731143)) (lf 7584210993) (lf 138555109695612))) (node (node (node (lf 1206980094170578948) (lf 126456722931776) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1080961229026328744) (lf 84671522357256) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123709890977949) (lf 90170691190816) (lf 123709890977949) (lf 123709890977949)) (lf 140204578824415)) (node (node (lf 51129505521691) (lf 8265096191712208519192) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570810925) (lf 129751768203276) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709958095008) (lf 8117459195324550135844) (lf 123709958095008) (lf 123709958095008)) (lf 3162439)) (node (node (lf 864779649745649816) (lf 8855446054063609479208) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1859779) (lf 8707854071681992327180) (lf 1859779) (lf 1859779)) (node (lf 13429788191944845590572) (lf 8781532987974186729532) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 136352529350684)) (node (node (lf 828759099802173576) (lf 9371900858127027437632) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14430150867) (lf 122058944790596) (lf 14430150867) (lf 14430150867)) (lf 132507124990160) (lf 16644243480))))) (node (node (node (node (node (lf 90117) (lf 95667980976156) (lf 90117) (lf 90117)) (node (lf 59926672416805) (lf 9371954901322555981888) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698569875) (lf 122059079008326) (lf 14698569875) (lf 14698569875)) (lf 1666398940121808978)) (node (node (lf 94568470126724) (lf 14228717652) (lf 94568470126724) (lf 94568470126724)) (node (lf 11363716799950966136868) (lf 107761266884616) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 123709890928797) (lf 8191093047033168429088) (lf 123709890928797) (lf 123709890928797)) (lf 140204511576254)) (node (node (lf 51129505521677) (lf 8486511163792654336024) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557187765) (lf 6493947545257412608012) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504023779) (lf 8191291207615796346916) (lf 15504023779) (lf 15504023779)) (lf 3342663)) (node (node (lf 1008911880453062808) (lf 1117018063188557864) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 11953940565910645915652) (lf 87971265249306) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104127639781) (lf 8707755023276515573828) (lf 139104127639781) (lf 139104127639781)) (lf 1080971124227833896))) (node (node (node (lf 1089541) (lf 123155906297886) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 136355549610096) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376054855) (lf 7674566195271317061658) (lf 6376054855) (lf 6376054855)) (lf 16980549845)) (node (node (lf 5838675991) (lf 125359358771296) (lf 5838675991) (lf 5838675991)) (node (lf 1564823) (lf 6493992579054663139336) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424664121374) (lf 8707655924293503942688) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3252619)) (node (node (lf 990879889489084556) (lf 6641602571436743295004) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9298023808194401697964) (lf 8191075021639542636556) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134706081079461) (lf 120958896275516) (lf 134706081079461) (lf 134706081079461)) (lf 3195229)) (node (node (lf 125905692598437) (lf 9298023798844391161900) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575462789314) (lf 108862389141536) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 110621361578709332567834702) (lf 8781713137456840015942) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 117661167542358))) (node (node (node (lf 2617319431) (lf 98967589650476) (lf 2617319431) (lf 2617319431)) (node (lf 1450033) (lf 1144050659156279382) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 120956614574106) (lf 1794139) (lf 1794139)) (lf 16980598971)) (node (node (lf 101715631349897) (lf 8412426949922274918424) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622825) (lf 8191147077034557440008) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 8707854082677108604960) (lf 1843297) (lf 1843297)) (lf 3195163)) (node (node (lf 14966579355) (lf 1117015863359963164) (lf 14966579355) (lf 14966579355)) (node (lf 17114325179) (lf 120955675049996) (lf 17114325179) (lf 17114325179)) (node (lf 127008761233574) (lf 122060555403356) (lf 127008761233574) (lf 127008761233574)) (lf 3309933)) (node (node (lf 11342766243) (lf 9372026947921477763116) (lf 11342766243) (lf 11342766243)) (node (lf 647179) (lf 1441840) (lf 647179) (lf 647179)) (lf 1144046262788374702) (lf 1144037459110920203))) (node (node (node (lf 1188972293469052932) (lf 138550545711156) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 106114751783085) (lf 9372026979807314968678) (lf 106114751783085) (lf 106114751783085)) (node (lf 68725987057749) (lf 8191246166121964421146) (lf 68725987057749) (lf 68725987057749)) (lf 139104127525053)) (node (node (lf 102815008776339) (lf 9371720692151699734552) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064504349) (lf 84671790792716) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510321697) (lf 7674638258362913259556) (lf 6510321697) (lf 6510321697)) (lf 3424567)) (node (node (lf 10625756967207516209176) (lf 1080973873006903336) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 7121298999747529801888) (lf 7674728317161321299980) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16846266603) (lf 8117504237917893689392) (lf 16846266603) (lf 16846266603)) (lf 3309953)) (node (node (lf 3825541129) (lf 9298023806540972556346) (lf 3825541129) (lf 3825541129)) (node (lf 184725470322766) (lf 130853695766576) (lf 184725470322766) (lf 184725470322766)) (lf 7584194641) (lf 85772107743256)))) (node (node (node (node (lf 548883) (lf 13423050780) (lf 548883) (lf 548883)) (node (lf 33538124849165) (lf 1117024661869035584) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241820741) (lf 122059750096976) (lf 6241820741) (lf 6241820741)) (lf 2056419)) (node (node (lf 11745353863) (lf 16107765872) (lf 11745353863) (lf 11745353863)) (node (lf 134702591025317) (lf 122054918258696) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008927827197329564) (lf 103364830920736) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 8523849825)) (node (node (lf 10478164998020239958028) (lf 8855464059666025971736) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 139100906021021) (lf 8117261023746805940236) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504007331) (lf 8707863092075386617892) (lf 15504007331) (lf 15504007331)) (lf 3260747)) (node (node (lf 124255955353763) (lf 9372026945722454507560) (lf 124255955353763) (lf 124255955353763)) (node (lf 1026937276696404162) (lf 103364428267546) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 132507057823917) (lf 8707854102468317904964) (lf 132507057823917) (lf 132507057823917)) (lf 136352529498158))) (node (node (node (lf 2483134469) (lf 98967321215016) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693858444) (lf 1117015867118059604) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122060220809414) (lf 90170288537626) (lf 122060220809414) (lf 122060220809414)) (lf 16443416757)) (node (node (lf 10268893319) (lf 138553498501216) (lf 10268893319) (lf 10268893319)) (node (lf 4362543157) (lf 8117306057544056471560) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862871) (lf 8707709967489032486944) (lf 140202833862871) (lf 140202833862871)) (lf 3211529)) (node (node (lf 990895282853224588) (lf 7084360458003596869660) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9298023808193998979228) (lf 6493992581253686394892) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1099008066820260004) (lf 108864805060676) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3342685)) (node (node (lf 125906229502117) (lf 1135017068803883052) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614661) (lf 129753110380576) (lf 114912455614661) (lf 114912455614661)) (node (lf 110621361574202983892762670) (lf 8707863122861712195676) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 131954818703472))) (node (node (node (lf 11208302727) (lf 117659287601196) (lf 11208302727) (lf 11208302727)) (node (lf 62125695688745) (lf 9371981940512506298464) (lf 62125695688745) (lf 62125695688745)) (node (lf 104576584825608357357961242) (lf 8191147086930162090010) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16846250171)) (node (node (lf 828750302635278472) (lf 7895963151853741735960) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138001528610971) (lf 7305793433487435923464) (lf 138001528610971) (lf 138001528610971)) (node (lf 53332690051105) (lf 8781713116566119088160) (lf 53332690051105) (lf 53332690051105)) (lf 3277089)) (node (node (lf 1318945) (lf 1117024659453116444) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 7231916387398939181068) (lf 1581121) (lf 1581121)) (node (lf 6913040425) (lf 130856782774366) (lf 6913040425) (lf 6913040425)) (lf 3260783)) (node (node (lf 11745419427) (lf 1026930677881012270) (lf 11745419427) (lf 11745419427)) (node (lf 1925315) (lf 1704016) (lf 1925315) (lf 1925315)) (lf 7584211053) (lf 136354744262756))) (node (node (node (lf 900803497552822404) (lf 131953878499386) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 132504104607919) (lf 5903588682303826657288) (lf 132504104607919) (lf 132504104607919)) (node (lf 12839492374438441861204) (lf 8707800036183045177370) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1139548160517701820)) (node (node (lf 981871590655615122) (lf 9371783742546483036184) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35738221977645) (lf 96766418878476) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510223393) (lf 8781442902787499622436) (lf 6510223393) (lf 6510223393)) (lf 3408193)) (node (node (lf 106113677910169) (lf 8265096200508301541416) (lf 106113677910169) (lf 106113677910169)) (node (lf 869299194036617376) (lf 8781532961585907662860) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1941613) (lf 8707854091473201627184) (lf 1941613) (lf 1941613)) (lf 15033983072)) (node (node (lf 101716705222821) (lf 8855473085556978401338) (lf 101716705222821) (lf 101716705222821)) (node (lf 132506252353737) (lf 120958896275516) (lf 132506252353737) (lf 132506252353737)) (lf 925745) (lf 13423018008)))) (node (node (node (node (lf 1597573) (lf 126454307012636) (lf 1597573) (lf 1597573)) (node (lf 103915728511141) (lf 1144050657679884352) (lf 103915728511141) (lf 103915728511141)) (node (lf 1098999269653364932) (lf 129757136912476) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8389566565)) (node (node (lf 11678236806) (lf 123159530176596) (lf 11678236806) (lf 11678236806)) (node (lf 134153036562613) (lf 6051225685288554807304) (lf 134153036562613) (lf 134153036562613)) (node (lf 1826911) (lf 120957017227296) (lf 1826911) (lf 1826911)) (lf 8523620417)) (node (node (lf 103914386186381) (lf 9298239960631389061144) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557073053) (lf 6051252709085342334988) (lf 106115557073053) (lf 106115557073053)) (node (lf 7315693637) (lf 108863462883376) (lf 7315693637) (lf 7315693637)) (lf 3260753)) (node (node (lf 95119098552483) (lf 7084360466799689891884) (lf 95119098552483) (lf 95119098552483)) (node (lf 1630279) (lf 120956614574106) (lf 1630279) (lf 1630279)) (node (lf 1080994218402152620) (lf 8781713136357328388164) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 1080971125435793466))) (node (node (node (lf 11074084997) (lf 116559507521576) (lf 11074084997) (lf 11074084997)) (node (lf 11142328850567662002214) (lf 8486511197877514797142) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6510272597) (lf 8117306067439661121562) (lf 6510272597) (lf 6510272597)) (lf 16712106168)) (node (node (lf 10671546503) (lf 131956831289446) (lf 10671546503) (lf 10671546503)) (node (lf 12953526453) (lf 107761266884616) (lf 12953526453) (lf 12953526453)) (node (lf 122610245099679) (lf 8191237162221244547104) (lf 122610245099679) (lf 122610245099679)) (lf 3326217)) (node (node (lf 10805829787) (lf 8265006121918684200988) (lf 10805829787) (lf 10805829787)) (node (lf 4228341807) (lf 8191093036038052151308) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 129755526299716) (lf 1892455) (lf 1892455)) (lf 3277151)) (node (node (lf 8412526040113757855906) (lf 8486511174787770613804) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114362699792580) (lf 103365099356196) (lf 114362699792580) (lf 114362699792580)) (lf 140203907735783) (lf 136353670520916))) (node (node (node (lf 1630343) (lf 16644407340) (lf 1630343) (lf 1630343)) (node (lf 62126769446957) (lf 1135043460572610656) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832853147) (lf 8781496940485470027802) (lf 14832853147) (lf 14832853147)) (lf 8389501021)) (node (node (lf 50031738740763) (lf 8855193843688383250456) (lf 50031738740763) (lf 50031738740763)) (node (lf 137451571470490) (lf 8781541966586139164680) (lf 137451571470490) (lf 137451571470490)) (node (lf 6510338129) (lf 108862657576996) (lf 6510338129) (lf 6510338129)) (lf 3211569)) (node (node (lf 53328528777241) (lf 900815594260381736) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362477601) (lf 8191147079233580695564) (lf 4362477601) (lf 4362477601)) (node (lf 1621357445350457384) (lf 8117450194722365145136) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3506547)) (node (node (lf 15503515783) (lf 9297996781644673400884) (lf 15503515783) (lf 15503515783)) (node (lf 6376005711) (lf 1949806) (lf 6376005711) (lf 6376005711)) (lf 7584211025) (lf 1135039060579942512))) (node (node (node (lf 106507) (lf 117660629778496) (lf 106507) (lf 106507)) (node (lf 132504104607913) (lf 7231754255613330292744) (lf 132504104607913) (lf 132504104607913)) (node (lf 12839492374438441811996) (lf 8707863086577828479002) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8523833439)) (node (node (lf 1286173) (lf 1008916277895102488) (lf 1286173) (lf 1286173)) (node (lf 68723839311917) (lf 114358605185036) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709890896033) (lf 8117450188125295378468) (lf 123709890896033) (lf 123709890896033)) (lf 3260741)) (node (node (lf 123705863938201) (lf 8265105207707556298792) (lf 123705863938201) (lf 123705863938201)) (node (lf 1614019) (lf 8781541968785162420236) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314408036) (lf 8781713125362212110384) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 109964250251288)) (node (node (lf 828759099802173604) (lf 1135017070146060352) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 16107962577) (lf 108864805060676) (lf 16107962577) (lf 16107962577)) (lf 132507192107185) (lf 125354526933016)))) (node (node (node (node (lf 1335443) (lf 139648446742556) (lf 1335443) (lf 1335443)) (node (lf 130304812916909) (lf 136354475868256) (lf 130304812916909) (lf 130304812916909)) (node (lf 1098999269653364932) (lf 130857722298476) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16712114405)) (node (node (lf 14161240211) (lf 123159664394326) (lf 14161240211) (lf 14161240211)) (node (lf 1564857) (lf 8191047997842755108872) (lf 1564857) (lf 1564857)) (node (lf 69825498701855) (lf 7231916398394055458848) (lf 69825498701855) (lf 69825498701855)) (lf 7584096321)) (node (node (lf 121506840682637) (lf 7895918118056491204636) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100905971885) (lf 7231844329804901122060) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307497681093) (lf 129754184122416) (lf 130307497681093) (lf 130307497681093)) (lf 3227993)) (node (node (lf 125905692565667) (lf 8265006130714777223212) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736546106338197510) (lf 1310752) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 8707854103567829532742) (lf 1957999) (lf 1957999)) (lf 136352529645632))) (node (node (node (lf 13221798021) (lf 131952670539816) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 8855473100950141190230) (lf 16040468655) (lf 16040468655)) (node (lf 189122443133012) (lf 103364428267546) (lf 189122443133012) (lf 189122443133012)) (lf 8389615707)) (node (node (lf 1677910025) (lf 139654083887216) (lf 1677910025) (lf 1677910025)) (node (lf 12953526441) (lf 129751499767816) (lf 12953526441) (lf 12953526441)) (node (lf 1008928926708973726) (lf 8191246169420499304480) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3260685)) (node (node (lf 12819112095) (lf 8486457122796149047324) (lf 12819112095) (lf 12819112095)) (node (lf 12953575583) (lf 103363488743436) (lf 12953575583) (lf 12953575583)) (node (lf 131407143526599) (lf 129755660517446) (lf 131407143526599) (lf 131407143526599)) (lf 3178861)) (node (node (lf 8412526040113757855876) (lf 9371954890327439704108) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 114362699792520) (lf 120957285662756) (lf 114362699792520) (lf 114362699792520)) (lf 140203773485231) (lf 1035951072684589152))) (node (node (node (lf 1188963496369373188) (lf 102266661453876) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11216124835161333678124) (lf 1117019166726733924) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14698569883) (lf 8191237158922709663770) (lf 14698569883) (lf 14698569883)) (lf 139105067180253)) (node (node (lf 102815008792731) (lf 8412490000317058220056) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026797) (lf 8781641045777941495816) (lf 35738222026797) (lf 35738222026797)) (node (lf 794717) (lf 129753378816036) (lf 794717) (lf 794717)) (lf 3391797)) (node (node (lf 10625756950164884652056) (lf 8855301938875533361192) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557171377) (lf 7305757406889440149516) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925227) (lf 8117459201921619902512) (lf 1925227) (lf 1925227)) (lf 3219847)) (node (node (lf 3288670245) (lf 9298167918430513791028) (lf 3288670245) (lf 3288670245)) (node (lf 7449862223) (lf 114361021104176) (lf 7449862223) (lf 7449862223)) (lf 62129856716849) (lf 139654620758083))) (node (node (node (lf 1206988890263601156) (lf 131954281152576) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1080969475564880044) (lf 90169080578056) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 139103053766869) (lf 6493992592248802672672) (lf 139103053766869) (lf 139103053766869)) (lf 140204578824383)) (node (node (lf 33537051025421) (lf 8412670144302153367576) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810909) (lf 130851279847436) (lf 68723570810909) (lf 68723570810909)) (node (lf 1013431976714698912) (lf 8191246171619522560036) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3211591)) (node (node (lf 1008894837821505688) (lf 1117015864165269544) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1613893) (lf 8781641047976964751372) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314358828) (lf 8117459208518689669180) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 1080971123556745246)) (node (node (lf 828759099802157192) (lf 8265105220901695832128) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14698586323) (lf 129755526299716) (lf 14698586323) (lf 14698586323)) (lf 132507124990128) (lf 138548666662936))))) (node (node (node (node (node (lf 155653) (lf 98966515908636) (lf 155653) (lf 155653)) (node (lf 33538393350157) (lf 8855464081656258527296) (lf 33538393350157) (lf 33538393350157)) (node (lf 8043744303020015894674) (lf 129755660517446) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056437)) (node (node (lf 10470137988) (lf 15034024032) (lf 10470137988) (lf 10470137988)) (node (lf 1387172460931514421) (lf 108860778528776) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 139103322218653) (lf 8707601881097975398432) (lf 139103322218653) (lf 139103322218653)) (lf 140203706269886)) (node (node (lf 51131384602653) (lf 1117015863091527704) (lf 51131384602653) (lf 51131384602653)) (node (lf 106115557187741) (lf 6936669403027247153164) (lf 106115557187741) (lf 106115557187741)) (node (lf 15772459235) (lf 8191345250811324891172) (lf 15772459235) (lf 15772459235)) (lf 3162443)) (node (node (lf 11208532131) (lf 8855473075661373751336) (lf 11208532131) (lf 11208532131)) (node (lf 125908377215173) (lf 90170288537626) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307900350637) (lf 8781541999571487998020) (lf 130307900350637) (lf 130307900350637)) (lf 136352529449000))) (node (node (node (lf 872488965) (lf 139648580960286) (lf 872488965) (lf 872488965)) (node (lf 130304812884109) (lf 138555109736572) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232641372183) (lf 8117288053041151606810) (lf 52232641372183) (lf 52232641372183)) (lf 16980549813)) (node (node (lf 5838725143) (lf 126458870415456) (lf 5838725143) (lf 5838725143)) (node (lf 1368215) (lf 6936714436824497684488) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424395685918) (lf 8781442900588476366880) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3318163)) (node (node (lf 990895282853224602) (lf 6862963500321660567580) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9298023808194401697948) (lf 8707583855704349605900) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307497435301) (lf 122058407919676) (lf 130307497435301) (lf 130307497435301)) (lf 3244381)) (node (node (lf 125906229469349) (lf 954873083708735532) (lf 125906229469349) (lf 125906229469349)) (node (lf 963880284776317062) (lf 114359947362336) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 110620845065368920025317422) (lf 8191345275000580702288) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 123158725681248))) (node (node (node (lf 4764803079) (lf 102266124582956) (lf 4764803079) (lf 4764803079)) (node (lf 26941189365801) (lf 8855464099248444571744) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376104027) (lf 122056126218266) (lf 6376104027) (lf 6376104027)) (lf 17114816747)) (node (node (lf 87971199107208) (lf 6346436649659320827928) (lf 87971199107208) (lf 87971199107208)) (node (lf 16711622809) (lf 8781442887394336833544) (lf 16711622809) (lf 16711622809)) (node (lf 6510338141) (lf 8781641058972081029152) (lf 6510338141) (lf 6510338141)) (lf 3490077)) (node (node (lf 14966579351) (lf 9371954881531346681884) (lf 14966579351) (lf 14966579351)) (node (lf 12819226783) (lf 122055186694156) (lf 12819226783) (lf 12819226783)) (node (lf 130857387475110) (lf 129757136912476) (lf 130857387475110) (lf 130857387475110)) (lf 3162479)) (node (node (lf 11745435815) (lf 1135043457082949676) (lf 11745435815) (lf 11745435815)) (node (lf 876635) (lf 1540156) (lf 876635) (lf 876635)) (lf 1144046262788341934) (lf 1144037459110920259))) (node (node (node (lf 110512261111941) (lf 105565599039546) (lf 110512261111941) (lf 110512261111941)) (node (lf 132503030849709) (lf 1135043461646352496) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332555767837) (lf 8707755000186771390490) (lf 53332555767837) (lf 53332555767837)) (lf 1139548161054703836)) (node (node (lf 120407194820755) (lf 8486285983811285401624) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723570860085) (lf 87970325725196) (lf 68723570860085) (lf 68723570860085)) (node (lf 794705) (lf 8117360116132747804708) (lf 794705) (lf 794705)) (lf 3277117)) (node (node (lf 88521357631641) (lf 136352864993320) (lf 88521357631641) (lf 88521357631641)) (node (lf 869299194305118384) (lf 8117450174931155845132) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040943843) (lf 8707800048277673082928) (lf 16040943843) (lf 16040943843)) (lf 13087801408)) (node (node (lf 97318121824421) (lf 1080973874214862906) (lf 97318121824421) (lf 97318121824421)) (node (lf 1513271053890756686) (lf 107764756545596) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 7584194609) (lf 92369177608216)))) (node (node (node (node (lf 1106053) (lf 116558702215196) (lf 1106053) (lf 1106053)) (node (lf 59927477723173) (lf 9298239982621621616704) (lf 59927477723173) (lf 59927477723173)) (node (lf 7852499029) (lf 129756331606096) (lf 7852499029) (lf 7852499029)) (lf 2056403)) (node (node (lf 1294470) (lf 2031816) (lf 1294470) (lf 1294470)) (node (lf 134702859460773) (lf 129751499767816) (lf 134702859460773) (lf 134702859460773)) (node (lf 1135030266232520860) (lf 107762877497376) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8523849793)) (node (node (lf 88521223397517) (lf 8855473066865280729112) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557138605) (lf 8191048000041778364428) (lf 106115557138605) (lf 106115557138605)) (node (lf 15772442787) (lf 8781650068370359042084) (lf 15772442787) (lf 15772442787)) (lf 3178833)) (node (node (lf 55528357437477) (lf 1135043456814514216) (lf 55528357437477) (lf 55528357437477)) (node (lf 954873085387358340) (lf 107762474844186) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 139104396091565) (lf 8781641078763290329156) (lf 139104396091565) (lf 139104396091565)) (lf 1080971125033140276))) (node (node (node (lf 4630618117) (lf 102265856147496) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877965025420) (lf 9298239993616737894484) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 122060220809366) (lf 6493992588950267789338) (lf 122060220809366) (lf 122060220809366)) (lf 9298276040562678857908)) (node (node (lf 14429659287) (lf 139653010145376) (lf 14429659287) (lf 14429659287)) (node (lf 3825639465) (lf 8191093033839028895752) (lf 3825639465) (lf 3825639465)) (node (lf 123710025162911) (lf 8781496943784004911136) (lf 123710025162911) (lf 123710025162911)) (lf 3227913)) (node (node (lf 1302559) (lf 9297969746852769595420) (lf 1302559) (lf 1302559)) (node (lf 4362592315) (lf 7231862344203410636812) (lf 4362592315) (lf 4362592315)) (node (lf 1062975421309026468) (lf 114362363281476) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3162463)) (node (node (lf 125905692565637) (lf 1117009267363840044) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514274869385) (lf 130852622024736) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192090855) (lf 8781650099156684619868) (lf 132507192090855) (lf 132507192090855)) (lf 138551888470140))) (node (node (node (lf 13355786375) (lf 123156845821996) (lf 13355786375) (lf 13355786375)) (node (lf 62126769446959) (lf 1117024664016519264) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967087323) (lf 7231970438291049119770) (lf 14967087323) (lf 14967087323)) (lf 16846119099)) (node (node (lf 101165808427144) (lf 8264898033328603856920) (lf 101165808427144) (lf 101165808427144)) (node (lf 104466222637210) (lf 8191237149027105013768) (lf 104466222637210) (lf 104466222637210)) (node (lf 6510338129) (lf 96768029491236) (lf 6510338129) (lf 6510338129)) (lf 3326241)) (node (node (lf 35736342749209) (lf 1144050655263965212) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738221944865) (lf 7305703363693911605260) (lf 35738221944865) (lf 35738221944865)) (node (lf 7584145449) (lf 7231970450385677025328) (lf 7584145449) (lf 7584145449)) (lf 3285391)) (node (node (lf 15503515811) (lf 1080973873409556526) (lf 15503515811) (lf 15503515811)) (node (lf 1925339) (lf 1802332) (lf 1925339) (lf 1925339)) (lf 7584211053) (lf 1080990367493259366))) (node (node (node (lf 900812293645844612) (lf 138550948364346) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 106114751766697) (lf 6051162634893771505672) (lf 106114751766697) (lf 106114751766697)) (node (lf 12839366271999406669852) (lf 8191345245313766752282) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9335178535360133824700)) (node (node (lf 981886983952629915) (lf 1116998270905221144) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35738221977629) (lf 103363488743436) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025212113) (lf 7231970443788607258660) (lf 123710025212113) (lf 123710025212113)) (lf 3178821)) (node (node (lf 123705863954585) (lf 8412670153098246389800) (lf 123705863954585) (lf 123705863954585)) (node (lf 869298094524989600) (lf 8117459182130410602508) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 68726792478821) (lf 8781641067768174051376) (lf 68726792478821) (lf 68726792478821)) (lf 16107724912)) (node (node (lf 97318121808009) (lf 1117019163908161594) (lf 97318121808009) (lf 97318121808009)) (node (lf 131956429430984) (lf 122058407919676) (lf 131956429430984) (lf 131956429430984)) (lf 7583965233) (lf 116558433779736)))) (node (node (node (node (lf 1204359) (lf 131951865233436) (lf 1204359) (lf 1204359)) (node (lf 97318390243469) (lf 1026937276695609428) (lf 97318390243469) (lf 97318390243469)) (node (lf 120960574963908) (lf 130856648556636) (lf 120960574963908) (lf 120960574963908)) (lf 8389566549)) (node (node (lf 1812127763) (lf 16644735060) (lf 1812127763) (lf 1812127763)) (node (lf 134152768102564) (lf 84671522357256) (lf 134152768102564) (lf 134152768102564)) (node (lf 69825498701915) (lf 122056528871456) (lf 69825498701915) (lf 69825498701915)) (lf 8389533793)) (node (node (lf 121506572230797) (lf 9372026936926361485336) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472877) (lf 87970325725196) (lf 139101174472877) (lf 139101174472877)) (node (lf 7315693605) (lf 114361021104176) (lf 7315693605) (lf 7315693605)) (lf 3293521)) (node (node (lf 99517145063587) (lf 9297969755648862617644) (lf 99517145063587) (lf 99517145063587)) (node (lf 56630687948871) (lf 122056126218266) (lf 56630687948871) (lf 56630687948871)) (node (lf 1135039063399415980) (lf 8191291226307494019142) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 963877535526600768))) (node (node (node (lf 13221568645) (lf 117659019165736) (lf 13221568645) (lf 13221568645)) (node (lf 1360147564766552102) (lf 8855446079352376918102) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 5839167513) (lf 8191093043734633545754) (lf 5839167513) (lf 5839167513)) (lf 16712106168)) (node (node (lf 14429708439) (lf 16644882534) (lf 14429708439) (lf 14429708439)) (node (lf 12416622761) (lf 108860778528776) (lf 12416622761) (lf 12416622761)) (node (lf 140202699612319) (lf 8707745996286051516448) (lf 140202699612319) (lf 140202699612319)) (lf 3178765)) (node (node (lf 105014166282395) (lf 1116998271173656604) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228243487) (lf 8707601870102859120652) (lf 4228243487) (lf 4228243487)) (node (lf 6913024071) (lf 130855037943876) (lf 6913024071) (lf 6913024071)) (lf 3318163)) (node (node (lf 8412490009117514285188) (lf 8855446056262632734764) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 936859236700815496) (lf 107763145932836) (lf 936859236700815496) (lf 936859236700815496)) (lf 132507192058031) (lf 1080981571400237142))) (node (node (node (lf 13355901063) (lf 138550008840236) (lf 13355901063) (lf 13355901063)) (node (lf 62126769446953) (lf 1144050659827368032) (lf 62126769446953) (lf 62126769446953)) (node (lf 14967070931) (lf 7305793443383040573466) (lf 14967070931) (lf 14967070931)) (lf 8389500989)) (node (node (lf 85232590831888008332066826) (lf 1116985076765491224) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 137451705688218) (lf 8117504215927661133832) (lf 137451705688218) (lf 137451705688218)) (node (lf 53332689952801) (lf 114360215797796) (lf 53332689952801) (lf 53332689952801)) (lf 3244337)) (node (node (lf 53330676293661) (lf 8855220874082240544808) (lf 53330676293661) (lf 53330676293661)) (node (lf 96716463925156082222497824) (lf 8707655913298387664908) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 197918938923048) (lf 8191237171017337569328) (lf 197918938923048) (lf 197918938923048)) (lf 3252619)) (node (node (lf 8486285992611741450374) (lf 8265006135112823734324) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449747535) (lf 103365904662576) (lf 7449747535) (lf 7449747535)) (lf 7584210993) (lf 1144046255204073539))) (node (node (node (lf 221195) (lf 123158187999296) (lf 221195) (lf 221195)) (node (lf 864788446912544936) (lf 8117197971152999383048) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123709890978005) (lf 8781650062872800903194) (lf 123709890978005) (lf 123709890978005)) (lf 8523735135)) (node (node (lf 18143888236557) (lf 136352864862232) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723839311901) (lf 120955675049996) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709958095056) (lf 8191237164420267802660) (lf 123709958095056) (lf 123709958095056)) (lf 3293509)) (node (node (lf 123708011454621) (lf 8855401018067335692328) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630403) (lf 8117504218126684389388) (lf 1630403) (lf 1630403)) (node (lf 13429734148749317144620) (lf 7305793462074738245692) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 1080971123154092056)) (node (node (lf 792726454291169416) (lf 8855392024062220468288) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 131956429430984) (lf 114362363281476) (lf 131956429430984) (lf 131956429430984)) (lf 132507191877809) (lf 126454038577176)))) (node (node (node (node (lf 1597587) (lf 105563719991326) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 1080989268317175908) (lf 130304007577741) (lf 130304007577741)) (node (lf 134155184283844) (lf 87971265249306) (lf 134155184283844) (lf 134155184283844)) (lf 16712114389)) (node (node (lf 115459056910483) (lf 131955757547606) (lf 115459056910483) (lf 115459056910483)) (node (lf 1515687) (lf 8707556831907562078216) (lf 1515687) (lf 1515687)) (node (lf 69825364418591) (lf 7305703374689027883040) (lf 69825364418591) (lf 69825364418591)) (lf 1729451534465237088)) (node (node (lf 121508719763613) (lf 8264852999531353325596) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100905971869) (lf 7305631306099873546252) (lf 139100905971869) (lf 139100905971869)) (node (lf 130307497681061) (lf 130853695766576) (lf 130307497681061) (lf 130307497681061)) (lf 3277145)) (node (node (lf 125906229436579) (lf 8412580083304722071596) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023060679) (lf 96767761055776) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826572574827) (lf 8781641079862801956934) (lf 69826572574827) (lf 69826572574827)) (lf 1135014321366990912))) (node (node (node (lf 882795696314450053) (lf 16644374568) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 16040452263) (lf 1117019165787209814) (lf 16040452263) (lf 16040452263)) (node (lf 1549291054145634328) (lf 107762474844186) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 17114833147)) (node (node (lf 31338296188937) (lf 16913465468) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953526425) (lf 130851011411976) (lf 12953526425) (lf 12953526425)) (node (lf 1144037465621479582) (lf 8707755003485306273824) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3293453)) (node (node (lf 14966595743) (lf 8265105201110486532124) (lf 14966595743) (lf 14966595743)) (node (lf 17114341567) (lf 107761535320076) (lf 17114341567) (lf 17114341567)) (node (lf 131407143297191) (lf 130855172161606) (lf 131407143297191) (lf 131407143297191)) (lf 3195245)) (node (node (lf 3154452519) (lf 1117018063456993324) (lf 3154452519) (lf 3154452519)) (node (lf 114362699776136) (lf 122056797306916) (lf 114362699776136) (lf 114362699776136)) (lf 140203773452463) (lf 1080987068958376032))) (node (node (node (lf 1188972292462395396) (lf 105565196386356) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11216124835161333678120) (lf 1117024664284954724) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16846119067) (lf 8707745992987516633114) (lf 16846119067) (lf 16846119067)) (lf 139105067180221)) (node (node (lf 120407194837147) (lf 8855211858086892765208) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738222026781) (lf 8707863076682223829000) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510321697) (lf 130852890460196) (lf 6510321697) (lf 6510321697)) (lf 3506485)) (node (node (lf 87046201075363972919820312) (lf 1116998271978962984) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 106115557171361) (lf 8117414146134136815628) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449976939) (lf 8191246178216592326704) (lf 7449976939) (lf 7449976939)) (lf 3416479)) (node (node (lf 2751766537) (lf 8855473082258443518004) (lf 2751766537) (lf 2751766537)) (node (lf 1712209) (lf 120958090969136) (lf 1712209) (lf 1712209)) (lf 925805) (lf 139654621323390))) (node (node (node (lf 1206988891270258698) (lf 16644571200) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1080969475564880040) (lf 1114120) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 121510733455517) (lf 6936714450018637217824) (lf 121510733455517) (lf 121510733455517)) (lf 140203773386943)) (node (node (lf 51129237069837) (lf 1117009266021662744) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570745373) (lf 5903651734897633214476) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709957996704) (lf 8707755005684329529380) (lf 123709957996704) (lf 123709957996704)) (lf 3227975)) (node (node (lf 8265006124671624773784) (lf 9298167911833444024360) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1459221260487139394) (lf 8707863078881247084556) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 132507057873125) (lf 8781641074365243818044) (lf 132507057873125) (lf 132507057873125)) (lf 136352529367070)) (node (node (lf 1417261) (lf 8855446067257749012544) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 130855037943876) (lf 14295916691) (lf 14295916691)) (lf 1085498367919390896) (lf 139648178307096))))) (node (node (node (node (node (lf 155655) (lf 102265050841116) (lf 155655) (lf 155655)) (node (lf 59927477755949) (lf 8855473088855513284672) (lf 59927477755949) (lf 59927477755949)) (node (lf 1744981) (lf 130855172161606) (lf 1744981) (lf 1744981)) (lf 2007267)) (node (node (lf 11543879812) (lf 15302459492) (lf 11543879812) (lf 11543879812)) (node (lf 103916265447589) (lf 114358336749576) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103053717661) (lf 8781388857392947822624) (lf 139103053717661) (lf 139103053717661)) (lf 1148555359906676926)) (node (node (lf 51131384569869) (lf 9371954879332323426328) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472891) (lf 7305604284502109274124) (lf 139101174472891) (lf 139101174472891)) (node (lf 15369789603) (lf 8707854084876131860516) (lf 15369789603) (lf 15369789603)) (lf 3195211)) (node (node (lf 15235063971) (lf 1117019162700202024) (lf 15235063971) (lf 15235063971)) (node (lf 117111478853765) (lf 1261594) (lf 117111478853765) (lf 117111478853765)) (node (lf 139104127639725) (lf 8191291225207982391364) (lf 139104127639725) (lf 139104127639725)) (lf 878307491996762156))) (node (node (node (lf 2483101701) (lf 94569274638376) (lf 2483101701) (lf 2483101701)) (node (lf 846773498580074636) (lf 139654621364350) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609976631495) (lf 8707583863400931000346) (lf 122609976631495) (lf 122609976631495)) (lf 16443547861)) (node (node (lf 10268893331) (lf 131956428636256) (lf 10268893331) (lf 10268893331)) (node (lf 104465954029718) (lf 7231862342004387381256) (lf 104465954029718) (lf 104465954029718)) (node (lf 140202833862875) (lf 7231970441589584003104) (lf 140202833862875) (lf 140202833862875)) (lf 3383707)) (node (node (lf 8117414157133615939724) (lf 7084324429206577840156) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9298023808194401632412) (lf 8781370831999322030092) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134705543946405) (lf 129754989428796) (lf 134705543946405) (lf 134705543946405)) (lf 3277149)) (node (node (lf 125905424130181) (lf 963880282963492908) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035937878814244998) (lf 120957017227296) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 110621361578709332567638062) (lf 8781641085360360095824) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 125357748936804))) (node (node (node (lf 1122439) (lf 105564659515436) (lf 1122439) (lf 1122439)) (node (lf 35737416622125) (lf 1117019166458298464) (lf 35737416622125) (lf 35737416622125)) (node (lf 6241869851) (lf 130852219371546) (lf 6241869851) (lf 6241869851)) (lf 17114816731)) (node (node (lf 101165808427158) (lf 900812294651707416) (lf 101165808427158) (lf 101165808427158)) (node (lf 9150449853405299277976) (lf 8117414143935113560072) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690051153) (lf 8707863089876363362336) (lf 53332690051153) (lf 53332690051153)) (lf 3178785)) (node (node (lf 14966841503) (lf 1117018062383251484) (lf 14966841503) (lf 14966841503)) (node (lf 17114325167) (lf 129751768203276) (lf 17114325167) (lf 17114325167)) (node (lf 1071983720075411622) (lf 130856648556636) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3211631)) (node (node (lf 11342766215) (lf 1144050656337707052) (lf 11342766215) (lf 11342766215)) (node (lf 12175328519692063621130) (lf 1605700) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1144045712696983726) (lf 1144037463741677664))) (node (node (node (lf 110512261243017) (lf 13423296570) (lf 110512261243017) (lf 110512261243017)) (node (lf 106114751783081) (lf 1144050660901109872) (lf 106114751783081) (lf 106114751783081)) (node (lf 68725987057693) (lf 8117504225823265783834) (lf 68725987057693) (lf 68725987057693)) (lf 1139548161054703804)) (node (node (lf 120409073901723) (lf 9371756720948718764056) (lf 120409073901723) (lf 120409073901723)) (node (lf 33539064438813) (lf 90169349013516) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510223393) (lf 8191147092427720228900) (lf 6510223393) (lf 6510223393)) (lf 3350935)) (node (node (lf 106113677910173) (lf 1135017068535447592) (lf 106113677910173) (lf 106113677910173)) (node (lf 869299194305118368) (lf 8191237151226128269324) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16846282987) (lf 8781587024572645507120) (lf 16846282987) (lf 16846282987)) (lf 1638411)) (node (node (lf 92919941079177) (lf 1135017069743407162) (lf 92919941079177) (lf 92919941079177)) (node (lf 1513271053890756686) (lf 108864268189756) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 62129722499121) (lf 94568200896536)))) (node (node (node (node (lf 1204357) (lf 123155772080156) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 9372026958916594040896) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510330785989) (lf 130855843250256) (lf 121510330785989) (lf 121510330785989)) (lf 1859795)) (node (node (lf 1425542) (lf 16913072252) (lf 1425542) (lf 1425542)) (node (lf 103366442524836) (lf 130851011411976) (lf 103366442524836) (lf 103366442524836)) (node (lf 1135028616763703452) (lf 108862389141536) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8523751521)) (node (node (lf 103914654638235) (lf 1117019161626460184) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557138589) (lf 8707556834106585333772) (lf 106115557138589) (lf 106115557138589)) (node (lf 8634112179769926238370) (lf 103365904662576) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211601)) (node (node (lf 55528894308389) (lf 1144050656069271592) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026930679425286276) (lf 108861986488346) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104127590573) (lf 8707863109667572662340) (lf 139104127590573) (lf 139104127590573)) (lf 136352529547316))) (node (node (node (lf 4630814725) (lf 105564391079976) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763625100) (lf 9372026969911710318676) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 118211594469526) (lf 6936714446720102334490) (lf 118211594469526) (lf 118211594469526)) (lf 2040052)) (node (node (lf 10671546515) (lf 131956697071716) (lf 10671546515) (lf 10671546515)) (node (lf 4362543145) (lf 8707601867903835865096) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862815) (lf 7305793446681575456800) (lf 140202833862815) (lf 140202833862815)) (lf 3260681)) (node (node (lf 52229017165851) (lf 7084387479601361141788) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592303) (lf 7305649320498383061004) (lf 4362592303) (lf 4362592303)) (node (lf 1099004218327990436) (lf 120959433146436) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3211615)) (node (node (lf 125906229436549) (lf 1117010366875484204) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455614601) (lf 1343524) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203907735787) (lf 8781713149551467921500) (lf 140203907735787) (lf 140203907735787)) (lf 139651400097918))) (node (node (node (lf 1237127) (lf 126455380754476) (lf 1237127) (lf 1237127)) (node (lf 35737416605737) (lf 9298240000213807661152) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832853203) (lf 7305757414586021543962) (lf 14832853203) (lf 14832853203)) (lf 9372081034554964132026)) (node (node (lf 1269787) (lf 8412471985918548705304) (lf 1269787) (lf 1269787)) (node (lf 137451705696443) (lf 8781532959386884407304) (lf 137451705696443) (lf 137451705696443)) (node (lf 794719) (lf 103365099356196) (lf 794719) (lf 794719)) (lf 3309861)) (node (node (lf 53328528793625) (lf 8264916056523206393896) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362575921) (lf 7674638245168773726220) (lf 4362575921) (lf 4362575921)) (node (lf 7584129065) (lf 7305793455477668479024) (lf 7584129065) (lf 7584129065)) (lf 3309935)) (node (node (lf 11745419399) (lf 7084387492795500675124) (lf 11745419399) (lf 11745419399)) (node (lf 15705260226) (lf 1818718) (lf 15705260226) (lf 15705260226)) (lf 62129856946257) (lf 136354878480486))) (node (node (node (lf 900812294652502150) (lf 13423345728) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 132503030833321) (lf 6493884492663606050824) (lf 132503030833321) (lf 132503030833321)) (node (lf 12839492374438441861148) (lf 8707854079378573721626) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1139544861982818492)) (node (node (lf 981886983818403986) (lf 9298023787849274884120) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723839311925) (lf 107761535320076) (lf 68723839311925) (lf 68723839311925)) (node (lf 123710025212065) (lf 7305757420083579682852) (lf 123710025212065) (lf 123710025212065)) (lf 3195205)) (node (node (lf 123708011454623) (lf 8855392010868080934952) (lf 123708011454623) (lf 123708011454623)) (node (lf 565315) (lf 8191246158425383026700) (lf 565315) (lf 565315)) (node (lf 68726792478765) (lf 8707863098672456384560) (lf 68726792478765) (lf 68726792478765)) (lf 2031811)) (node (node (lf 101716168319113) (lf 1080973874617516096) (lf 101716168319113) (lf 101716168319113)) (node (lf 15034097864) (lf 129754989428796) (lf 15034097864) (lf 15034097864)) (lf 7583965233) (lf 117657945423896)))) (node (node (node (node (lf 1335431) (lf 16644276252) (lf 1335431) (lf 1335431)) (node (lf 130304007577765) (lf 136353804779606) (lf 130304007577765) (lf 130304007577765)) (node (lf 134155184283858) (lf 129757271130206) (lf 134155184283858) (lf 134155184283858)) (lf 8389566517)) (node (node (lf 10403111059) (lf 138552693194836) (lf 10403111059) (lf 10403111059)) (node (lf 134153036538020) (lf 6493947543058389352456) (lf 134153036538020) (lf 134153036538020)) (node (lf 69825498701911) (lf 129753110380576) (lf 69825498701911) (lf 69825498701911)) (lf 8389533761)) (node (node (lf 121508719730843) (lf 1135043455740772376) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472861) (lf 6493974566855176880140) (lf 139101174472861) (lf 139101174472861)) (node (lf 6778560549) (lf 120958090969136) (lf 6778560549) (lf 6778560549)) (lf 3342673)) (node (node (lf 125905424130211) (lf 7084387488397454164012) (lf 125905424130211) (lf 125905424130211)) (node (lf 12027736550504854511682) (lf 129752707727386) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1135037413930598572) (lf 8781587036667273412678) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 1008913531800387648))) (node (node (node (lf 11074117765) (lf 123156577386536) (lf 11074117765) (lf 11074117765)) (node (lf 11879702695) (lf 1117015867252277334) (lf 11879702695) (lf 11879702695)) (node (lf 6510272537) (lf 8707601877799440515098) (lf 6510272537) (lf 6510272537)) (lf 2039992)) (node (node (lf 14429642887) (lf 16644964464) (lf 14429642887) (lf 14429642887)) (node (lf 12416622745) (lf 120955406614536) (lf 12416622745) (lf 12416622745)) (node (lf 140202699579551) (lf 8781532972581023940640) (lf 140202699579551) (lf 140202699579551)) (lf 3195149)) (node (node (lf 122606352326811) (lf 9298023790048298139676) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575611) (lf 8781388846397831544844) (lf 12953575611) (lf 12953575611)) (node (lf 7449927751) (lf 120959567364166) (lf 7449927751) (lf 7449927751)) (lf 3514795)) (node (node (lf 8412526037914533249156) (lf 1117015864433705004) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 936859236700815496) (lf 108862657576996) (lf 936859236700815496) (lf 936859236700815496)) (lf 140203907735727) (lf 136353804738646))) (node (node (node (lf 13356032135) (lf 139649520484396) (lf 13356032135) (lf 13356032135)) (node (lf 91882494649641645491191848) (lf 9372081019704308629600) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 16846151899) (lf 7674728324857902694426) (lf 16846151899) (lf 16846151899)) (lf 8389369917)) (node (node (lf 85232590957989897477251082) (lf 900814493674995736) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1548349) (lf 8191345235418162102280) (lf 1548349) (lf 1548349)) (node (lf 6510338081) (lf 120957285662756) (lf 6510338081) (lf 6510338081)) (lf 3309873)) (node (node (lf 53330676293657) (lf 900825489865179176) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691421857) (lf 8781442889593360089100) (lf 106115691421857) (lf 106115691421857)) (node (lf 197919610028072) (lf 8707746005082144538672) (lf 197919610028072) (lf 197919610028072)) (lf 3449251)) (node (node (lf 1384489) (lf 8855301945472603127860) (lf 1384489) (lf 1384489)) (node (lf 6375989319) (lf 107763951239216) (lf 6375989319) (lf 6375989319)) (lf 7584211025) (lf 1144046259834699888))) (node (node (node (lf 1155085) (lf 125357211287616) (lf 1155085) (lf 1155085)) (node (lf 8855301943827497320616) (lf 8190984947447971807240) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 139103322218715) (lf 8781713113267584204826) (lf 139103322218715) (lf 139103322218715)) (lf 8523604031)) (node (node (lf 33537319477275) (lf 1144024266716463128) (lf 33537319477275) (lf 33537319477275)) (node (lf 33538661785629) (lf 122055186694156) (lf 33538661785629) (lf 33538661785629)) (node (lf 1013431976714698912) (lf 8781532974780047196196) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3342661)) (node (node (lf 123708011454617) (lf 1117010366607048744) (lf 123708011454617) (lf 123708011454617)) (node (lf 1728707) (lf 8191345237617185357836) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314407980) (lf 8117450201319434911804) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 136352529317912)) (node (node (lf 828755251310133384) (lf 9298113881832055013440) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5839167571) (lf 120959433146436) (lf 5839167571) (lf 5839167571)) (lf 132507057660081) (lf 131951596797976)))) (node (node (node (node (lf 1597603) (lf 13423067166) (lf 1597603) (lf 1597603)) (node (lf 103915460010125) (lf 136354744303716) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761367) (lf 6936696432321592819738) (lf 1761367) (lf 1761367)) (lf 16712114357)) (node (node (lf 1237015) (lf 16644751446) (lf 1237015) (lf 1237015)) (node (lf 1515671) (lf 6936696422425988169736) (lf 1515671) (lf 1515671)) (node (lf 105785658228184424664186958) (lf 8117360113933724549152) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 14167666970339222224960)) (node (node (lf 121508719730829) (lf 9371657643955939688476) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100905906333) (lf 7674566187574735667212) (lf 139100905906333) (lf 139100905906333)) (node (lf 125909316706469) (lf 107764756545596) (lf 125909316706469) (lf 125909316706469)) (lf 3490139)) (node (node (lf 99517413531813) (lf 8855301941074556616748) (lf 99517413531813) (lf 99517413531813)) (node (lf 118210990497927) (lf 103364830920736) (lf 118210990497927) (lf 118210990497927)) (node (lf 69826572574823) (lf 8707863110767084290118) (lf 69826572574823) (lf 69826572574823)) (lf 1144021520621748288))) (node (node (node (lf 1105927) (lf 138549740404776) (lf 1105927) (lf 1105927)) (node (lf 16040583343) (lf 1117024663345430614) (lf 16040583343) (lf 16040583343)) (node (lf 189122443132952) (lf 108861986488346) (lf 189122443132952) (lf 189122443132952)) (lf 16980599019)) (node (node (lf 2214797321) (lf 17047683198) (lf 2214797321) (lf 2214797321)) (node (lf 16711688377) (lf 7231916385199915925512) (lf 16711688377) (lf 16711688377)) (node (lf 1144037465621446814) (lf 8191291205416773091360) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3326221)) (node (node (lf 10671579287) (lf 9371909845535072895004) (lf 10671579287) (lf 10671579287)) (node (lf 12819325103) (lf 108861046964236) (lf 12819325103) (lf 12819325103)) (node (lf 130857387704518) (lf 120960238452816) (lf 130857387704518) (lf 130857387704518)) (lf 3244397)) (node (node (lf 6912548903) (lf 9298185928430976794668) (lf 6912548903) (lf 6912548903)) (node (lf 745551) (lf 129753378816036) (lf 745551) (lf 745551)) (lf 1144046262788374758) (lf 136354475827296))) (node (node (node (lf 9740061028098481635332) (lf 123157382692916) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11216124835161333661736) (lf 9372026978707803340900) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 9224371956933029675162) (lf 8781532969282489057306) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139104664527069)) (node (node (lf 120407060603027) (lf 1116987275788779544) (lf 120407060603027) (lf 120407060603027)) (node (lf 68723839311931) (lf 8781650052977196253192) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510321745) (lf 7231916400593078714404) (lf 6510321745) (lf 6510321745)) (lf 3359031)) (node (node (lf 10625756967207516225564) (lf 9298023796645367906344) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557105825) (lf 8781496932788888633356) (lf 106115557105825) (lf 106115557105825)) (node (lf 16040960235) (lf 8707755012281399296048) (lf 16040960235) (lf 16040960235)) (lf 3383707)) (node (node (lf 3825606697) (lf 8265006138411358617658) (lf 3825606697) (lf 3825606697)) (node (lf 1513271053890756686) (lf 122057602613296) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 7584194641) (lf 1144052852273938499))) (node (node (node (lf 9887652997285959254020) (lf 138551351017536) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1080969475564863656) (lf 96766150443016) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 139103053766813) (lf 7231862355198526914592) (lf 139103053766813) (lf 139103053766813)) (lf 140204511707358)) (node (node (lf 51131384569883) (lf 1117010365533306904) (lf 51131384569883) (lf 51131384569883)) (node (lf 95509714830349899919622172) (lf 6051225687487578062860) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123709823778976) (lf 8781541981979301953572) (lf 123709823778976) (lf 123709823778976)) (lf 3260743)) (node (node (lf 1008911880453079196) (lf 9371954888128416448552) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1459212463387459588) (lf 8781650055176219508748) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 139104396091627) (lf 8117459212916736180292) (lf 139104396091627) (lf 139104396091627)) (lf 109964250382376)) (node (node (lf 33538393350181) (lf 1117015865775882304) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698602707) (lf 114362497499206) (lf 14698602707) (lf 14698602707)) (lf 132507124760752) (lf 92369446043676))))))
set_option maxRecDepth 524288 in
private def p30208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c2677685768ea307846e843338ea2180a17fc1d704ad0ac600b81b4855b03dc5844095837a0f641e183bf05fe0c04156833301aa025411a4159878601f206bc0f7069a0f0c1df82051dbe1af435a86b70e6a1d643ad86d70d821b2412d825f01aa035c0ac81bd0666025415882349eaf2f241e88bca8d4700b428986a29e6b13cc2268f3509113d5626e846c9ea702a475b4f5186a63d3e43d83eb10dd3d3605f80609e9702fc0ad4f49877e102c1f4846d1e8f1b443874f458e7a1d6c3874edd805a3b7403d406386c60a8c064406180c600040304f43881639e236ac2a306c51ab635687550da93a066f685131d013cee1b98f3b09113d06208840f1e553cfe35d86cb02c53cf61e183c1005a37b46df807e9e7710442078f2e9e7312e405a842e9e6f07141204f35889a13b409e8ef5897602341fc8ef49e03046c7804f33808e023a780cf011db53a8e2268ea29e631c5c366c6e70d993cbe79583ce9e5b39f425c4f2b8ace15943084f29869a057a793c00d002e08b40da4f2586d23c8e11688469b2f0f4c6cf4d959e42365c1ed8d949e430f541e98da09cbf113472f84bc9e3f13cc1f74f1d8cfa12f278dc5b1079d190e32182ce9e330de43084f178062021278ac4dd08dd3c4e2688f11817e058a787c2bd06c53c36264846e9e170f0c1df873b0e861d6439a86c10d7a0354002807e9e130d3c12d8231011e003476d80850cd6059c43f4f07845a2142782c649059d3c0e0428f01811200dc1144eff811a003404246e38aee1cf43ad86c90dc53bf619f8efb8c960b3a77cc6e70d7d3b7e1e18ede8eaf0f4c60146e3817e0562365c74d0d951b463ad8722846b1b8c3ab86d104691b8e37182989def03fc26c846e9deb013c2174ef39db63bc6006808c9ddf1c3c7744eed8e82379c2374eeb889a12f2774c4eb07d13b9e082846e9dcb00947654ee389ca0fa2770c04701193b7e080807c9dbb1afc373871707d13b6e08d80849db3009403d4ed787d23b5612f8ed39d7a1c52765c3c11d953b4608e81829d9f009402e4ecd83b637e2765cec500f53b2610982749d8f3abc3944ec59b7e15da761c1e110613b0626c84e7198137de01281e11bed3afe0eb825e9d7b1cd436b4ebb827a12ea6d2c4cf09ca136c6d24eb99b760e9a75bc06d00d60b040634eb5827204ec1534eb3806a0e3a758c4e107d13abe39a87429d5b0f3425d45af8b5e0f3a755c0b108591b7e1a186de9d530b0c0fc4ea7856e0a4a752cb1701fa327a751c4ef09193a86377870e9d3f00b474ec07b1d370f8474cc6bf0dce1c5a74bc34105993a563aa86ac9d2718143194e918eb61cf2747c2c51b9d3a3605480c69d17040c6244e8985460daa743c17506d13a1673b807a8ddf1d6c3774e838df21cea740c73f070139fe30e8e3c9cf30dbc0168e7900f139f61fc842e9cf70dbc03d8e7986fe39de35f86e70ded39d607e8b8c839307242a14e738c4216243324e7186760daa737c60d0cd139b61a385c09cb7188472d4e6b8c7a19fa734c3110566399e31282929ccb2c545a180f91601398e2c6866a9cc318843344e5f8c7a199a72ec2b30525396e2c486669cb3056c72bc6b70eb61b225c5cb8b01fa2faa72ac6250cd1394e30d8e4f053a18c2728c61f057218c2727c5030a851b6e3ae86da8dbf192434146a78d4e1b7c14c4e4d83a216d42a24e4b82062e0a724c62905291ba637483549c8f03f407a8ba69c8b19243084e439a36083c59c4e418c7a1a0271fc18503a938f61fc84189c77114c075466f826a04c4153466b8cde18143354e398c860b4a71bc3f9085938d630d88fe9c6718843368e318c1614aa298c6230cd914b60e6850b0a810db6302860d082d033629686070a610316066829f01890da61b6829b06d138be30e86349c5b282c532868d14cd38ae08d8e2980720212713c6270a51389619e86828e730b040fc46a58d4a1ce2711c2231c4300dc0434e1f9bda38766f7873f8e7e1bc63aa86f09c370aec0fc8e1985420d9270bc2bf0c6d1c66377875b0e31385601c838e846708cc14c86d10eae1b8a1d3c375074d384e01c80869c230b0c31b4e0f8a26177452e441d8b5e0f3c1ff84b10c8e10b41518682882b1054304841c9c1b181430684129c17085404341fb839215120fac1f5053a07ea47fc2c30c6923f647e88ff08662412704c2c50c6d381e16286349c0b25dc4bd843312e1380e27884be9c0307446ffc5030a8137f630d862e9bf702d425b8349085a18343414df9805608046fbc07b04b237d635b875b0da537ce046808f00da01ac05a8345058236ea6f8c0f3091d37be1b7851300520e02351c07b0d721a8c37883809bdb144c2ba4deb85660d9a6f4c6bb1bcf1d343934de586de146401783809bc718843084de1804e077402e4ddf8abe0f3a6eec5f707e51b3e39a86ce9bb711543084dd98cbe18426ebc5f10abe164a6eac459079d01ee039807a9ba707646e8c04500b9373e30c86329b9b01b403582c103e5372e15e836a9b931d743a846f98eb21be23afc2990db21d7c36f4dc783da01b26e2c3490c7a36f26e1c0c1054d37063ac86c09b7f1d0c39a86bc9b7b12bc3414dbb83920a9a0cbc197034e00826dcc5bd0a8f07442a349879b7229842a789869b7315242a589889b6f07242a04db5815a10b26d9c055075106860c981a10041) (ReplayFast.packedGroup 6 0x352478f82431e020f0410386e31dc20ec409681330caa15dc5a287430e6a1af41e18f0b00fe00b462d46e3840e13cc1f982431e020f0440e812d026621cc53b8a9b0caa1b8a439c2070caa3b945a2481d84863c0404886c1047e08b47ac847f0e83081c121834f0caa268c1b282bf1389096e7ab809509e204f4048808d009e0fcc12d87870b6e1a7e22a842f1c05096e7ab809504b604f4046800d010e07f40a78bc907b2306c0ac8c1484b73d5c04a824304b608b440e87410d3e214240ec4f1027a024411f8f59029e1e1c22c81288e83081c428425b812a04f404882311dc22f241ec874117022b84102834f004a01ec6fa825a8e833d5c04a814f027a3b845e483d9040e19540ac8b7b1dca2b6a36bc511036d053e09e809109e2113479a83f3097a1e1c1a38e40812b053c04a8bc907ae090c36b80f30e8204040828f0316ed1d060798cc1020e3c0c59146d7812a2f241eb8d4917920f5c04a814f0dae090c3a046d79982331c103815989b63afa0a7cbc907ae02540a780f304863c0c0ac839582022bda0accbc907ae02545d4414f812a3d5c5e4814f07ae090c1b48e5b1929053e5e483d707b23d5c04a8c1904860564781811507e60da40a783d704862ea41a683951e66023c5458051009e052414d81f903c220ba1cac3d717520d3411f85b5029202d443c839510e5053e12183f306d2024404685b10b6a00641e7844f07ae32541a6881d10ea21e40a783950fd236d443941599792025457e8c25069a0f5c5be8add040a056402386bd011e1cd411886d704b530a61a082d095bb0f5c5be8add040a056402280250d6e1d6c3558794984b0d3412182071e492bf61eb8c948f2b02fc02d40959eae2f241ec8243012a03cc3ca84ed18523c0c0798afd08b2050c07580ed002a026c04b8093085e08fc2608679059d1e561218795185203cc6128f0315fb2bf408080f7020a2c2a612c459028603b425e8f1d1e092bf6612810701fe2bf2612cb2101f63092614c0f31cbe30a40a18efe985330a407b810518e130a666280ff1851397e72f8cc5020e2c9a72fc101020a2dea3cac0f3089a123424586230f2a397c333860d0cf23ce23ccc6791e591e565d680f71ebe050c5cc4095812a3d5c12183690f2a396c3cc4ebf87820efc32c8b088f3319ac12183690f31396e1a68f4e8f331e64661834f0cae3d723ccc655069e3d723cac09504860da43ca8799069a19ac43f86571a891e6612180950f2a1d063358369069a1d02372c6e507e51e5604a866b04860da41a787951986195c26d8a008f2b0d3c12183690e83195443f46e581221e1c04685b708aa013c21784be8503182c2b385430b8d035e25b85af0b661e541ca8798812b3d5c276844d012a090c1f983690f0e051406b8bab069a0a040478019079e16bc2b384b91cfa0c0624486670c3221f2140c5b10eca0f3a06bc207012a035c2268f5709da0fcc3c3814504860f041a786550aee1cf43a0875b0e9a1b4c372830105023da4047800d002e006404383cf0b5e08a42b384b91cfa122472d8ebf036d1e1e04885b709791b06046809100323c6a06bc0d70d3e090c3608369069a090c79146c181ae325a34fc205168d035e06b869f04860da4335834d040e090c32a86c08d3f1a7c7ab84ed089a035c1a68207012a090c0a18369133e08b43c383cf0ace199c30c89a0933f11347b0469f9eae13b422680d7069a081c1e084bd0ce219542bb873d0eb61d8434f40d781ae081c12183690cd619541a786c1845a268a06bc0951eae035c3604723840e195477240d7825a13b422682070782050c0a2872301ae15dc1f9899f008e023c7b4c5b70b6212e47b1c3cf15230ddc217499f94d63c2c54840d789da113406b4723840e19547728b148d8313b422684bd04860da4103834f045a1e1c2d7899e81af19447b0409597920f64391809518360f6406b8c9902861b027aeca0d07d627ca360c655040e0f042bb873d0eb61b4c7b28231011e003476f40d7825a035c6658b8102861b0206bc12d040e3d740a182070782035c32c85770e861cd435e815915f5035e5bd80d718e13d7609683c1164e33140a1865918521b8e7858576812b2f241ec8c1b1eae2f243918095028a051c09683d904860f041038f5d069a1b8c32a85770e7a1d6c3698a8f008e00c4799823104ae075c03480c7053a0902371c34d040e0f0432a86e29ebb0f645d6409589da113409683d9028602546658b810d83035c63b4095840e0f641e08f610ca215dc7ae873b0e7a1d045938b110eb21d6c3a6834d0d821b4c3728f65012a097a7b0c12109191c8e5e48f610e463d8a7b3c1e104bd1c8e1ec83bf011a02440068231010e07f47b38ccb1b5e3d94369875b0e46195c78a4f67810e07f432a83c10aee1d043a687270e7a1d6c36983bf1eca331426d846e9ecb0d3412d4f639ec22f241ec83c31ec6332c6d78b81040a01f435f86e70e56195c1df8f149ec73d845e483d91ec6081c1e083bf0aee3d743a08b2716f61d343938f149ec7081c77083d904860f0c1e08659198a2dec56d834d00fa1af439a87430dae15d412d825f0a2208c40eb81d901263c9c6844f619ebe3d5a34fc4e90d3d3d7e22684ed097a024477a83471c8212227aec3c11eb715dc3a187350d7a05627acc17f02f60af41b24eed87f2184276fc1250109)) (q (ReplayFast.packedGroup 6 0x37627c1c69f0c22158c1e74f8186e60f3a7bfc5ff0b253df62a08f7b8c1e10b2792c3d91e493de60eb805c9eef006c0da4f7585720a4a7b9ced905023b3a7b8c51b0a420e1434f848f1edf160c1e74f6d88b6184240ec65f0cb61a7c40e86109ed70cfc3214f69850201e27a8c55f042e3d42783c0351e0d3d9e1d6852518d93d8e10e8e129ec300ec292839086870d0c32486869ebf3ad40468091009e08e41534f5d811a013c1534f5b8ca211c27abc55f1ea317cc2c94f4f8c563a9a7a4c44508d9370e0618dc29dcb11147724f439df201e279ec6b500f13c9628b8f249e6b1be43764f2d8a2e0e02792c3810a6e1bb437c839a85a30cfc1684f2389423c8639986fe8aa314842cb8623072106362ab818d0aa13c7631186689e371be43544f0b806e08540414f0987fa0272783c3ad009a01aa614c64d18513c1605780b300413c0e09a80ef1e030b3c321860d1dff181420c848e9dcb13142364ebb8c4e14aa759c6530bca15da58fcb1f07013aae35486f9073139e6205837e9cbf06140104e5b8aee38fe1e2846e9c2b147c29386109beb370422380d500161b826f9c537073537262d2874f0e0136ce01981ed00d136560128078998b08ec0474cab805a0dfa3b1c2091db11d7611d80908eb7014c04947598c920d0c16741e983d207c4153475580a602323a9c0471be51d3626c8f488e8b0f441f1473780e63d0a351c36f0d451cd60398e788e5b18ac20c437f86de0dfa1c1c36f07050df61b7837c87030dbc1c0439786e20e5a1cdc3710735035603a80d487330dc41cc407980e601e203ec07300f901fe039807e871b0e341e88f208e0b1d6c382444b8e6e112a362c7370d890cce3ae83328e3f1cd43b1471d8e9a1c7238dc7550e351bf63aa86fc8dc31d64370470b8eb21d12384c7590e59180e3a9860288971c7c22543c78e160f1a383c709078d1c1638383c68dc31c141e342998dc20a62654c10d010931b601a838e98a3100475543a986ea0ea21d1c375074530961ba8db2880b0ddc20243a586ea0e92287c3790a1d0e2e1b9838a87230dcc1c8438f86e60e3a584c3731611308e1b98e14983f101c24545a78b4e128c3a5c74b0e671d343994b1f8dde1aaa584c03b0822149c1c8469f88a21a7a582c2371c7d2bf611b82a68e9f1cd43a74add86e60eec1c74adb8cea169a563c44d09de3aea025c04900960a9a54dc55d0b4d267e29b855090e71cfc2ba479982363c5a373c43500b51ace37386b28d7f1afc373871707c501c61078cce80df01bc00680708f0f18843334743808a3b3a393c0450f2906ee14c86031b921b820d9c1bb002206ca369c051047a023a361c3fb08bd1ade09f82a68d3f113c308438d9b2a0f5c1ec8da8855b0e3408082ac871b2c7c07d8c22812b2f2c04a83d107190f0e3ad86c2871b179c6024257845a06ea06bc3730719025604a8bc90786035c07980951eae2f241ec824304ae3c0c07987230d3e1b4c35b472388b2050c39146d3889a13b4245848d07e6188c3608667028a1e6234fc0f316be32b434f80f5089a13b42458c5302863bd235bc6b716322c1407c8b5c8d6f1adc07a810318a11ade65480fd183d1a7e5af8d7d020632b206bc09517920f5c06b8bec87870f5c5f642818d56053e3ad86b681af02547ab8bc90e4e035c278813d07e6024404687870b6e013c34f40d79eae035c04a814f04860da41e186d307d60a04655873d86a621ba140c73d0986090c1b48f5105011b960d181f48da73d5c5e4809501ae053c39382431e061b940a181248787090c1b4866b078632ac1a9887a87871cf41f984c304860da414083c306a628321e1c6531a450a061e083bf0501053e7ab80d7012a1134276814f07e60f0c36081450e8212e473e84890ca221cc5f786d30e7b07f41018e2117651b4e1e085770e7a1d6c3698b9f0e862a02439cf330b623d8a40ec377079d1d0e1a98f668e8316bc2db8019011d0f0e04a87271791035e04a8b3b012a349c5e48f57012a035c3a0881d07d60f0a140cca905022c221e1c20907860f0403e86bd0d6e1cd43ad87430d5615dc2ba899f0a22145443983731d660e3c01d8aa48e830fbc10483c3078201f435e86b70e6a1d6c3a186ab0aee267c43983b10e81267e79e8300903b082440e487986e600ec1c74873804a1d423a0c653158d0c063298d768503194c65440d7812a3d5c5e4824309da053c393836901ae1d04655835309d221d206bc44d1eae13b41f98787028a090c0a78369012a2f2458c83531ed2035c04784b900a239f414083008e8311347ab84ed179202540a7872707e61e1c0a183c10412267c3288f5a8e4f0f645f8425b8e4e1d343794159889a122a04ac0951eae2f241ec83d704860564079825718323c0c12d8133168a03ec5ca425b81e60244046823f002a3d64279825b01d203ac22e82ce8e4703ac17fc0150119096e12d8b7701fe2c3212dc0fb020e31b212bc4f1027a02440bf83391eb105667ab809517920f5c12d8d4907ae090c1e0820702b23c0c32a85770e7a1d6c3698257008e3b840188f3302ca08c4034834f05fd095e12b8f0901211b8e323868284af08c41a7825703c22ae20acc3d707b23064371824302b23b8409d822d0cd61d020acc20707ae0f6460c86e30e46056456b4723840e0f5c391815916ed20761218f068dc7) (ReplayFast.packedGroup 6 0xdfc12d846aa247031405f87eaa2431bd47578572a23f02d4216441b8c0e106a88ec0bf118d446e0998754a2330eac06b5117875e01ac88ac3a5015a3ada7a1c1030e5711bc7a1872aa227026c20251118c46105a877c4e7017e43bc1f447258e4a1bc41be510f86b644360f5827e9bef17b46fb510b827a1d52884c1430ea9441e1ea8bd29f6f01547db5105815212ea881c5e907d10f9e27283e6a203031447e50ff80720e4287ec4e9099e331a87dc4e902c543e638983e0a1ef0cec0a4829f06cd43d62f783e8a1e70dd41e741bb8a0206ea878c0f5211543be8128060a1db014c1d250eb857a0d9a065c2a30536032a7ddc00d1f7543a61ea85db07c5439e0968092a1cb139c1f050e3803606da870c4d507c1437e7dd8068a1bb0b6c42e50db806a0e4286cc11b0111435e24086230cc9435625790d386921a12868c11f0105266621688fc93273854493c03b0721248e17882f705ce273a176c2ed05c6248c16c892685c70bb416e82e31325265e10889989323085c837492587a613341f042ed924a264417689969347047419349998416336a4cad0d11346265416c8998a1a343444cb82e51325434616f82ef13212c7e0148b1f2199433e05580a700414336014805aa19700b403d50c9833e18b2863c513070139de73b807e9f4f00b47d350c581620082861c53b075143060578020a17f285c47a8437143542f62668e7b87a60f9a557cea107c5236e0f081db155d15c647088dd0ae2236a515c02d1cf528a62898a1c91fb23f450fca1f086e10d45154a1f945210e451b496592ca288c2a78a1ea17717b43a250b98aba0f5437050b78bce0f9285ac12d083e1292859c44507a61c12285c44701f2142a858ce99211542be35c814f0de21c3c1bf83e1080e130c24850ad868a0902855c4d907c142a6016903ea14f00c47f350a5823e428e10c8088a1430b040fb4ec59d8a01fa84fc1111c75427622c81370975426e01a83ad0ea511c612d8470a133102c84bc37f04b611b284ac1330119424e0998ee0a1233a641f24f039e0603aa847c0450731423626c840b07c23a841bf508b805a01e2844ce5103613a4e342867f05363a4a843c5b5210b07442a0508388b203b2840c02103960a9a320c63f0c820f3a83fc00d002e06e283ec23f20f704ec0484dbf805614546df507989e60fca83bc053011d16be2d78680a0eb2594510854b143d41ce1e0871107c541c62f38744a0df157c2ca506d8c7a1a0a786c4451e1941ae22683ce95bb00ec56e50698056083c03d50678be61702832c3d50ba60f8a815c3712055418e29b905ea0c3011482ecdf30ba6417282fc5530d4a1c0282ed0230e89416e0819021205941661a48686a0af137c82ac5d707bd414e2028f8ca0a31944244504f8ab619442ca504d806e382a756cead09720d24340504b8abe1642824c13d0301411e1e68592a08b114c2455043a0823a648165041804a40fe0818078a07b046c7d1503b88a603ba1e3c3c71bce11aa7c6c5990b2618fc7c650399cd206ca81bc13d011940d63078568a06708c4048502f829e40bc38783e0a063158c2b08411081e1842817c0450d6a1ae437c8e9500b610dc1cc502d89c20f82813c5df204d40ae6f9855d0e0d40a638683dea04f009c7d68745204b1acc38b5013a0260e6a7dfc5251f7d2b762928adca0471bf438850219d3201e280fcf4708e536fe2ba8dbf00f540763a2901b9d3201ea80cc4470e09405e09e875ca02b1d7411d8eb506c207ac13a50138a963742808c503074d403e15b80c68d9f00a473c42918abe170a0c8c629052100261c086f50dee1b3c359819100120172806c3bb1845402e3288596a01300a4205850b04b60dfa803cfd5200b0514046500388ae11547f050018a0e3ffe0e5818a8e0f1bf43834ffd8a161c843928dc10de20354002837e9ff71bbc1c0429183560a427fccee1068a3cca7fbc1471dc13ec60778fb101d53fce7f9837e8ea701341d3875307493fd608a80849fe7096c2654ff18ca63fbe27184729fdb0a941204fd19fa238ea7f5c48d0916188c31f86109fd3050c7704fe7843a021a7f2c36d0ad10e8e02b854107453f8e22e845b1fc13bee1b9814308b2023404883cf002a08e477d80f09fc3146c29086109eab379c1e34f539ea601aa285c40b1ea907360e6850b03153f7e30d852a8e3302d4218443d86fe1c6421e4fdd87b61b827eac08d1faa023a7edc4050c213e467c8807e9fb30cfc1674db3808e36ca7ebc145028e0a9a7eac34515f93f4e01980471b8d3d26200842e8997132c7a44fcb9f961c9a755c727008a0f5c2118eaa9fa305047e7c3cf1df603ba7e6c44d09113f2e355814f1b293f2621384049f8f06740104fc5853605227e1c12f089203527e0c04f00a20a9a6f9c3d91be51ade0a086b69f7f085c0d94fbd9f1e0f3a7ddc017036d0a0614087269f730dd46ef4fb780ae0a9a7dac0c50fc53ece2af8dd49f630d043214faf8a4a3d427d6c1dd1ba13eae15b80ca9f5300b42898fa79f2201e27d2c223006e020a7d1c21d01113e86100807a872f108c1cb4f9f857607ca7cec13d1dc13e6e3698eb51dc10e5e1ec8537072d3e660168f9784023e5628b8f9380f63e4673b83809f1f158c7c6c5610c213e2e31482969f131bf43924f878d4a15627c2c423073137661e7848d0ac6))) (q (q (ReplayFast.packedGroup 6 0x4a761ba80530eaa41dc1e78e0109660ea294dc0ef01363e3a6f4cde900fd40160279004a533111c07e846ea52f0d7c1955295879a16527afcf5f25270a940288fd4a52308e4048528f80a61d5409c8fd4a51b014c1d4528b826603b2629cc5301f6041c6384c5398a603f46be51338b3244cc2cb4eff82022faa5cfcba7020e2e7a088c13308a6044471d80ed002a026c94382cf0c863bfa944c0fb170d4a0e9418cdca50f08e409d8092a50b0f541e98dac95a70f541e88ad2a507082c6944ad187a20f4c56840b38be602ca940c21b0cc6166293fc02d2037406c1f150c1a0ee08e43aa804703e2430403283a7074a02d46dd50c183e241dc11c82370eaa0dd48e580470ea649041d4852d218149f61d9806ca4f7086c8d252798206132a93bc591079a122282ac3d520a949d61e89273808a404a938d21d21c11b8622486e0a4df06cc83f926d84d2023a935c0451be549a60f5924898d3111c2228c68a4cf011c803526589c213546a15263811a04fc7ea52618286023292fc11102660bfc71d525d83de01a292dc6bb1bce3b927b6c45d1ed939ee26a8e7aa4b30dfc92bcea107d149561e9908ca4a70f342cb474da152040c0a7870f0e9a4622928d09100f1493e1de83a6a49b01ec1ea86bea49704f40484dc98a6e3722924c2870365491e302860b0a5d48ae029875524820ea27aeceb51eb902ce11d855f245633142e1827904f602440598349057636ea922d24107520ee2921c1230641490605a82a6a47f0c8c06d832aa47b145c90c523b84f209ec91cc2bb03ed3a8e331811d1d452b6e1ed8ada94c714dc2e8867514c5430602381e900ca430291bc35b04fd48d633a88baa46713d40bf51d7a3ae1c32918c38123933a848f751478422451a6fac0751be93bd63aa8ef49e4739ac8e4492387ae3c8a171c92305c548be1e8902c9b7f083c6df505787aa415a792c02f1e4948b6014879480e30844038522b8476419a914c02f1e59489e0138f2ca34f143490a487390e60e02187c30f234d489601c80d6815b02b473e5223a43a0f8a910c35f04fd487e22990f2a43b3a841c0521b8cc6482290cc3811d42419290bc445094148563258568a4271c2425152118d06170a736ce6d0b7d470601991c08a07140c6db50c78bbe431a60fccab183e422a907c039010531b61d68c6ca41b0ec4636520b88a23f82866c045219944c61e89130a413114c08b848ea40f089404352058a6e1692901c4d108460f5c250520189da0fca8ffc5f707e1371e0198dc6a3fb3b848568f32a3f71bbc3a351f989ce43d28fbc2291c25445e018804d222d47d62e791f3a17240a2373c6e707313b962058ee4a3e311dc1e751ef87a6131c1f050e187a643828f6c41f087d47ae01f8794a3d3040c39b51e7879e3c661bb8f18a2f745ec35c4fd1822a114c042800f00263f428f2c0292119402e237855b2015478e1118596a3c3180444551df87560fc28eec61d0c5d3cbe1b9840f08ea3cba8edc3d50b9e0f8a8ecc5f507e1475e1b8844507ae1b826dec5c10b8a0d242b38dbca3ab03143f250f9808a3e12236c46d07a6379c87c4c29806a0eb406b40e781ce30a28e9c0471dc200d41d883ef23a305b40354fdd888a3f72740c36f1d01473e2ae85cb0ae947362ef8744a397011c6624e5f86ea015c72f4f8587ae3e128e4c6850dbe0cf419351c78b760f3a8e2c6170509470e15f8dcea38307b40da51bf8c3218ba8dec3470d0946ee19291b9867e0b528dbc33f0b8546d675083e4a3670d1c83651b1891e46be2888407070546b63158e3c932317cc4c851ab8a223e9a8d4c5ed07c5469e3158e5ca34b198c2ca476b8ed60082031c2bd02e2018a8d1c88d1c12384403751a19c223824034519f86260da28cec033050e07bc0d8519b8062454a8ccc11f2309465e08a8082a32b0814083807c9f4300ac7d0519380f6053c38790e8a31b11348c6519181ea01e28c7c4550971463627684bca31707fc89c5185806e46128c4c4e107c9461e01b821f010d461610f8082a307114c0a4518185760daa8bfc7111dd145f681283e8a2f73a547a6405d808a01743a25179827a3bca8bbc2b7051d16a602987150b521d3c1e285a29e8f3d1c2375175879600828b9c23b20ed0ac600682b0a2e3005c29683a69f5b009c7d6516f87b244c26e4c3d91b9244c28b6c3af009a0e9a8b5c88d22d30fac45451678a0614fa8b2cf1b00bd0176812805ca2c71c3c1f2516187c64094767515f8e8a40943a14233865e08ca8aec00d010d456e01880869ba301146e88f1b1be53b461af8ed0a2b3046410c8082a2af045478b4131812e04c40755155856a0a3a8a9c119010545460828f28a29f07b413f514d8a46147430845a7811a023c09682310b4d16a638a870d0e9e1c24251849f025a107c04983a9046214cc2d4514b82d21d528a4c4c71cf5451e32c855d1d89451618a866aa02700a4387870d0e221bbc37c8e9520260e028a1c3d50b9e0f928a0c3d507c544fe2af906b0dc60f3a863caaf218d44f60da81b3030e0a34308513b844a022289cc34d04bd44de0238f529e4701142118f2307313d4e7a98ee0a26b0eac1c55133879a15fc2475131808a0e6a897c20900f544b628d85210d3e1222895c3c1041e15d260fc0f3183d44a627683eea24337bc2899120a24f00940818fcaa24b) (ReplayFast.packedGroup 6 0x4b7e3878ee291170ef444552db808e49747cd400380062f44897c02d225e053c38785e71dc54b161e984cd1d3d47d619b83070c851b861eb86e0a3e70de40c38020a2a7048424850b983a21512839c2310ead3b1e14382c68eaf0f543ab4d49823a1242654c2b3054d31263789228958b177c7404aad8402336a554c03722a52a8e83b81d12159025604a8ca888e3102c238400380062f2a238c4710d9d2a5e1ed86e08eaf15742d240679d8e15ea001c06715d21d5c0014a958b9e4b6a3abcbc317a21d5c01b9073175d1d5e5e885e70052496476d8bcc8cf30f548464095801a4252001c06715d20dbc04a8bd100062aa433c8ac50b9e1d5c0068037206e2a8c54a8ac28eaf173c6548edb152e47cc5604679812a2f4400185e70cf2003401b90371a922ab233ccbd1012a000c3ab8ca91552179c33c47579db62f4404a8ab700070dbc7ce80310f3232a43ab8c492172000c2e78d1ca173312c6b8902989b24b842e79028989335a49428c491ada133403a844923e91d5e0188ca90eae179c7ce836f000613646228d4b25c240a61ea902895bf111c5ca4757806232a43cc87570bce0dbc85e870d172601d422490b91a8d1d5e3cc8f9d1821025604a8be115621e643ab8d170bbe000a3abcf9d1a31025656f85e70eae02540068037206e2ae46a4caa1152b4b1485e40958eae3524029809515294b6685e8e79a0463e1254acca90bce39e433cc36f152a13642058075088e0f7c38786790e09458e7a283de812b179c1e083d125b2025273ccedb1511352676d85e71a92000c55b4d49a06e2a2a3abc5e70eae000c3ab879907a6179c369907d06f6370c96e84cd07be1c3c3778de519ad1d5e77081391a92179c1e092d900623e7402387572612497466c4dab89b2458a6a4c0471f3a00c43cc8ee10272350c2f3837b1a920ecc984925d09b20f7c38786ef1bca33626a4c0470da641f46e1806a95bf2a3401887991dc204b409c85ed1a920f4c56f84c707be1c3c377870d0e12485c21180471f3a3014984925d19b600bc73c4d499f3a352256fcf9d0da641f41bd8dab1b864b7498c8d0695a703344574aa987aa0f4c569910b15bd025604a8aa922a7087c8a94aad955a4b7c56f531b8e1e47ba98cc5ed24521bc46a2871122914c5e22487050e8d4c5632c80ff08dd42ce32386808007102c26c836f217a1c3c377867906fe000c859509f8266427a989c71121794c463788711261f42f45a2530d876605ac3aa530b9e9e0a4c3128490a6130dd483b875502763ad484081d1260f31441d452dd808e497401992dd00d21d540f38eb4a4bb00cc061925ca60b07140f953039e8a15ea980c33906c94bfe19c824080cf019c5e552fd8aba3f7297dc3c31f854b9e19e868480cf019c9738ae8a5f300a486352e7a5ce2f0a97bc64b05a54bd629e83a8a4b3102c26c9258a5e749d483852e7a5ce2e6a978c6ef0d9d4bbe01492ed87a24232975c6f70d663d32973cbd120e64b9c5d752e98bce081c89c52e797a2179c53e8ee925ce1c3c37786cf17994b9e2f38ee90bce466401487151d7a2f141a687f304621c5c36687111d2a02fc273879502c2439e01f90e6a5c301d497052e58aba15da72dc2070cb2041472d4679878a1bbc368856d86fa15b4235464f8cf2193a839c5e720e54b8e06282c680cf019c5e552e1888e42e28f9c07509b2111c8f952df8aba4b627f6c2a31fd94b761d9806aa5b714649604097812e008296cc02f0a32080c43952d787a20f4c6ae52cf8a0a0f3a3abc3d10ead019e03392cf15d14b56017908ca5a7047c1144ed387c63b4c12c52d18766222a967c37b1ea70ecc7a952cb8bda1d14750cea124514aee152829d018d4ad615081489ecb07bc0f382a69e5343845a944a1884612826f6c0a9054d1fce1038f648ea737941e88aae81c702bc0714157825e4ad2033cf29257637b45f08f3300621d4c6f68bab06f603345df802f03b6145c41c838100ce07140f982bb0de21fcc43b871102ae43d26f6d2cb191200c42ef84e71762379437a86f11d5e1c441ef83c11bda4b360fe8086a597179c965851318f237940ed8f879f0e1bd2965c5e71dd21c3c3778de5175d4aee95d8b46a59300bc2f6851722ff45fc1c052bb9e524aec58b8b2b258f379437887112587177c77452bb9e52179c95d92c2a58b3a846f252c38bce2c4c839cde5005e146410186f120e621ca960c55d10e54aee774870f0dde37945734f299e522ba27fec40b088e03e47fe4f2997863b8409692bb25823fa45d585ed09ce3ba43878717172e1b443668f290a16304a960d2bb1dc204b45d585ed06f6139c77487170d9a3ca427b841518264afe20588929e53466478b8f2917dd4aee770812d25754af626a8ec0a5772e6c2f3917f0bce139c77487170d9a144c1be840b179a466478b8bc51e5303cc794517f8de245fa95cc33f04814ade00d81b0a56b03dc79452b3828e08fc3ad42ff82860bfc07852b198a20082957c23120ed4ab611f814701254aae1a984d702bd4aa685c870ca54f044c11444a1825e112425046e180ea1b827f5cfeb079d42b63aa90ad20ed038e1a080e302913d4e02380311ea54a960898148a5470d4c12f52a18202057a94fc04700a60ee2725c23901220cec13d4e479c8e392c5c94fc7835e3f1a7bbc00f1eed3de601f8f790561)) (q (ReplayFast.packedGroup 6 0x4d8e0f88047011a04e49b1536581e203ac08782cea6c7011c7ea53619c6a22329afc02d247a2f4a80ac02d247a145c80a41178cc6045a69dcd3b041e334a9aec667132f181c2b4407180e2265a9adc2bd018d4d6640a88090d22206a4cbc9971a4d4d5e9a98ec8a6ab102c609535383d6079415351338a22101c899508187a20f820e7d081039e0a9a9a8c10317d54d3e5e6810317354d365e2820b175d4d2e8f48c08a357166494a91ab09194d2605f8baaa68f016c5e85341a1e60ee299fce8f2386060a56bc4df09a62b5a337c66f01d54cce10d85990cc23e32996c6571e194cae2768ddca633108c98bc4cf0cea28e2817c3d1205d4c361e6848ea59f1c3c87251ab81e646aa0acc4ed02b1495e07a8c6e983b03f460e5239998603f46135053a08e414a90cc51124e13b2e92b83809d33198c2cb46a38cc644ca02dc02d00b61a8c74c91cb1d96144c43983810dee3be403f919d82022fc2875c27904fe0ce48754e998d464cb2457c33d0b8521de0808bc48d471a8c02d85f90ad60dec0fe933f1b663ccc77080a90472031c8ce828706b649a428385290c0a188491f82d5064509ee74c90a882ab11347e68e2706f24b3a02dca7d243237bc37b86b300b63b2c7d486a301e6040407a81fd02aa0244047800d002e00fc028804f1d9e075c13a81b1067632a20aac23b17a607f46f786ed0df21bd4757851306f6172c52f926b0ca22f1411c823704760554457910f1c0248ac972415584d60cac5e48b87050e014c931405ba43237bc37b86b30a2615ac016837b019a3b2c7d486a303fa016c45785cb02aa023c13d827900a248e20aac23b19b9016e44383eb1146054c0aa805b10ee00fc135808ea5cb0ee41f852dd9b9e18cc30e848ea4332f2c90c8a7ca583014c0f2853d1609486601692191d96144c2ef8def1f5249c437880f50e220fa40a98b1f007e024c5c38143179d486611d802d0a2648645e951fb8df21ad28ecc0bf09d203d48a7c15b1cae01e2859c4e7220e3a7a80ad2711a953b2e2fc8b9a9c070afc1b34d4990fa1a4c4544d2583e23ad2568c10f02f12af6079932a945314645d74a1da0fa1b4c7ae49bd8df245ba445c45f079d1cfe2e58dc88bf31cfc02392871e6608dc2fc8dc31b6517e62fc873f1e6608c484991cb1f3a15ac016837b06de033450e888b0a260e0437a86f71d5e3be403f80f30bba26f42bd4a1d80e6083c66e8cd9185615742e68a1c8e7f17e41bd873f047641dc1dc91d8940b0d847ae473f805a281439f8a290a2617741c086f51d5e15ec32a8ad10caa08dc11c8d291eba0d7c10982871a4928a6445873f8bba08440fe8a050bf200b4514873f0a260e0437a86ed1d5e1be455e8ad1811e02440288d2915a23ad255ec237047234f455e8d291eba0d7c1438d250ae60f04847841f1a9243e46a54d49827a13c470190b3097534963288653065604746a3473f945208442fc802d06de157428983810e7e1bd437686510ca61d3c37c8d25011e492c048803f026637cc61f8a971a7134961188adb1a4a34e49358ab89a4b40dc01f8df31a4234dc226811d26692b460f58ec894532f4c83b8231221608440fe85f9005a0dec2ae851307021cfc37a86510ca61d3c56d8d251a8613cc6a4811d091a0fec3969296943b0f6c98b8ada940b28744458bd2937b1954694835f140a09944de4a1d945228742e68cdc9453083c016851307021bb466e86f9154249ac6694a1d841e442c83b8cdd15423364118855d15b647ec6f745f98bf21a8a445c02d10e7144c96045f990e607f410785f90da6405466a45f990e608445f4835f041e07f42b585f904f609fc11b823919aa07ac7ae4873911628a450e91cb1f3a178c0168513070221cc37883c10e224d046a54a1d94523b2c2f1802d143a08ec83b924b15a2406a50ec37b077a15ac2fc8513143a37f45114ecb8bc600b41bd805924fe4d1c1de8ecb00f62124138814f10de1c3c34c83e89453222c2f1856b06f607f410792dd239617e48a78a28a5bb0dec1de92dd157a1b4c80a8aa0a5bb0dec9a385f904761d746629077249600fc96e84d307a622148b0816f03ae09d296ecd39158b49d43a2488b8aba00b44458ac4a5a31954972488ba5a215ac2cd85f906f607f4445914f9fa6453c98692dc911715ac2cd85f90bc60dec44552d18bc615ac2cd85f9005a4c64514c37b266628a486092d0945315ac1bd80cd077a28a29a3c05911154d161099268a6871d3c38a91da99bb083c66e533383fa4ccc13f473f805a0e0439f8a5e9d930d7c764534189a60f7a99fc20f175d4cf632992e4a677047419253398c1a199299bcfb708520ea299ac4f30919297e2ae85cb0ae528162ee857b140a194434c868d148a383c52f84f11ca21b7c19249bd8ca24a5c72889bca6670d7c038533187d617e2954d2a923b54cbe32988b8a65b08445e2446b878a11aa995d09100fd4b962e692e493e31a344f852c18b9a4b02992ce9126493e4e2888f92a65303cc03f53278aba172c70f53258aba173c2bb53238aba173c2ba5147820e451a990c40b1a7d307e0a786ef183d4c7e0818f14a55703d409792aa9e2b194c78a531d88162e9a08bc453022e1232373c0450dcd3f362768fcc8007000c5e14aaf8b9e0f5455753198b9e4932984c04724ba00cc7ce93088007000c5e552e1829e) (ReplayFast.packedGroup 6 0x3aa6e8c0271ba13c5622380f91e293d4e02283d9205537460ee8dd09e6b0dc422287078e0e43e2741cdef1e6a49aa6f9c65314bd36ce29b85cb03ba1454693d05f22dd2b4602281dd22ca37ca557cdf31d0615d2503c65908e527ae28285688c4b189414b4873950603060608872909f388c5fd40c1955e03047e983ad109e2f224eecf8f1d31213e4ee8aaf109e03040f68db3179e499c15b8fbf17a1213e899884e93bb213c8ed87150e9e173c29b90731e6522ce0008f84909f2abc0f48bca83f71a942ab41e9a3a643aa060c0c110e505567048a468183011c0aa928703d200c49b180c083d32b440aa91d3155d05560aa9183214e336c0aa88b321362edc8c188b31c26086484d85cb02aa00c402391cb0a6e213c80292611fee3b8479982cd03d207ec132826313d601a4503917713ba0b64667484f8a6e172c42748b3a02a05568c18031214e055402388b31e663b848ad90eb04c2099406680691d1a0b147f98d3291672abc84d88b317912966296818b1ef60ea2459d1830062429c02391cb07263d4c70982190a6e22cc915900524c23fdc7708f3303d20b340fd826504c601a48bb8a5913d6281c4ee82d91a4d48ae45985370726429c4278a598ba63032459c5371c26086471483930062429c02391cb0b96145445992611dc23ccc09281fb04ca11347c08a59234714142b486050a5522ce2e585370726213e7098031008e472c427809303f6468c034826f1165213e70981fd239608dc2a2884ea34738a41b980311d1a02a414e829b0292455c06c80210316183c3038507082e0e427a9c3931ea6460e568815521d62f1a860d09b15dd389e52a8e09120d2b465d78ad102aa2f1c84d8bc895a32b445e585d30a6e1d1438a86a503192b465e58ad121823ccc84d91cb046e151459f85d31c4d43065e58ad12306426c8608bb6a3072f2c1ea802b26d144ce2e986fd072d37c66f8807a83f707ec2a28069053a3a32713c537109f22cc132884e95a305547138aef02aa2b442e9924ca183174c86050eb806a0ec489b46fd8dfa4c4a860c3d5203600043a290231be53fee7fd8cd0a02b05546684ffb841e2cf27f9c5150b96297273bc60d0ccd39be27e8a509c4f05545fa4df1829e4b3a57ec21b246d2b46577802b17692abe0aa8bc683e33d14991415583e241340aa41f183e22eba3a4c7470e921bbc37e8381000237ca0f8c15503e200c4023915b1e2e3ccc770826102ca01a2060c0690186030457e8f3283e307c4439d1cb17a507c60aa8031005e07c40238ad122b63c5c7998ee103fa098410c826501e608e403483f3015234947e88fe910e600bc5574d25824a13b40a44c49805e48f2568cad11796055401892cd14c12b460f88bd0955f305c6098bab26aa3fca54acaaf1bc929860178a94927714dc2e88a608513102c57a41f1a14e0556574934705123b840aa8f33046e17dc6ee816f127607f40f8827e92770a2477081551bba05b46d985f720f2424c016893b1716312249dc2891dc205542fb8f33046e086c692922090ef040c92b42bd9ff61b220aad34702aa0a248ff91cb1e6608dc1d785451bba13e47f48e4700ee048c1bd8415179a2f4c5e4840b0a6e24ea0aac87703fa0a241bd8f3304723b848e58ad11fa636cc01981ed0152031c15e82b704fe06cc0d885f72662061c71385290c4205548c1848895a321dc144805b17a207f41bd85f7269a198c940927b252a14442b0852f0c4e37c243bd34705123b842fb88771b6607b410b80a926b609fa43bc2890bee00b41bd88770436198c940927b252a14442b083810a5e1bdc3138ef92652123a43bc02d15a239dc43b8b9a85130a249a34ad1a4522eba55ec13315a1268e3048e6e85132f2c80a837b23460ecc8e580471f3a1d5409c89a3250e41dc11b8dc3261204cc883934d05123b445d78da526cd268e5e5901506f6468c1d991cb008e3e743aa928f06c24a1c83b82371b8604cc860802d21d6086c91085c9220e2af4144c21b251e0d841ba914b09ea198c4d1929705aa0a24306860b1f052af676881831b4a2af2875c75502724c24099802d178a4a24624cbaf189201fa5c9c47f0b2d2e2e5c580fb020e2e4a859c675115940569a38f33047208dc8d1837b216607f480a90eb1b660ecc934923ea1d7405485981fd06f63ccc8d181ed1b6608e411b804723960ecc3aa80a9054e43ac15b81b31c0215f41d4922f253a0ffc216437f805a053c377807907020dfc07991329be337c47d35015a4564054023808d0286391c5e5802d239601e40a7870f26be41945e0522ba02a011c0468143216607f47998239046e468c1bd91cb26de4d3280acbcb245613dc5cd8f330472472c95e90150d0a22b45e08675177948ae9b890b303fa3ccc8d1837b047208dc8e583b309fa48aa9b8d34d21672e6c8e590b3179549a68028db323960ecc0639269221e15f494e523f8eaa02a40a4923f054d4dbe331844d07660dd41e785610ac6150416a83a9095a109c24484190c5649041ad8322a4571d5408b8149053e48ac70085410a123a6291fd269050e443c15e8589247d48be1d980c706ea0adc1e7857d0365479e32f91e684f709ec9174eff82063bfa9b6c1031821168e3a785a2a6d702a40a453698ba6406a624cc490d714d9e91486f10e222f2c2f483de83e307c402392871eb9)))) (q (q (q (ReplayFast.packedGroup 6 0x246c24b891e9f130144046489780a208dc049446388ca203c231880c88cb206444b8465115507560ea853d24f9070e0e381c29dcb3b947c48f84a7e742141d453f1806e02129f7c4cf21653a867508924a7db0eac88c848307dd4fae2e88a668b770f3426085bb27354fa62b383ce9dfb0bfc77e8090a7cf00ac74e53e589c24a660819328a0cf136c32992989e1b194c78641f183e2476a6e2c55f0da608ec8338e4f0122170c6e28590a7c718bc6fe86190b21070e0e18020a7c3120420a53df8c8a19fa994c40b2652423221dc423099e10ea9eece151326184431581b8a03f138480f902ca5f71d54046804f08614b7615f92dc95574bec67281e115554bee0ed81dd15811286224812f1e41001e224812f07ae1284790872f000e4bea9edc51518f94f661ba837307714f5e22380751ea538c63028e308a0f141c0c549db93b60b645004f35895a1c62392c60f0c16117a142c6d11d220a12239c40b0e4a11ca445c3d71e69143600f818b0c1e182c286888a8837183c20d53c7895e05224c1c54d130531fe63f8c850a2e32d263fc5130a2a31fa7dec37320063ef28f3c65b0afe479a25dc4f1027a401404883f309764f1c21753d58abe3e029e9c5c30b7e07442a1531b829e4c6a065c0cb26d5396609780f51cb243c29e8c0251d554f3e26892bca6fb3cac9be53cd8a6e24329e5c4ed07d94f263118e3ca78f183422a939d097912ee25d84bf08ae4e729e2c2b5054d274e4e982e105f20bdc49849d3a78a24a417e89d2a78b0ba4173892c939f0be417489cea7871a444c44e439c8633329e0c2db05e60bac4e953bf80e22cea887c3730a363e0a0fdc1fb0e01374e0138dd2954b07840ed8aa49a1f08046874b0583ca2c12370c3710dc1084e109910ea74f14749d34631857e18c27a4c00d1fe902c60588f488b4f0f6c2d34f7186e63dc275ccfb71d7116a61ed85a8a77b19141e753bba1aa46f404853b98b6612e2358c6a50d614ede72b908a95a3009c56853b5829e1c3c87a502f804a40bc6ca4e79899a39e29d9c4cf089240523abc5cf0ead4ec6016901ca75f388c9af53ad9d4246a29d5c02f0bda3b2e28b8ecaa75308c40fe8258a1f7078487d425b8702096c23753a7830e14ec9c053a5804a406a9d1c05b000543ee2f690ee8a57183c29550a98b7e39b43714fef8bd64a8a518c40b02063fbc8544a2f8c1e181c20b4a2d86a602fc87d49f98b6a38024fbc00d011d27d64fa89f713f21a5c51849f78d121a444fb49f5945a27d43468a2e955b082455651d19dc2011c8e853a18bba2fea9cfc0fd171d16962e585370aba0f642d2539d8b6e4e6e1a386809ceb39d45fb5399a6f60902144c28915dd38b69aa8bfa942322fc71686910d1228429c4cb3517f614545964b358a26145c59a530584d24c127bdc5111d310e9e8768053074e0fc43aa808f016a3dec84345b98b72074491f520398da0eb40269011271139e673c83e09e433e147909202a72f045471453958a2243fa9c9d29509194e46282852aa71f1164879538d844a4342281c04d074e140c036538b82261c8a95cd26102860bfc02892b9012146269128f419e824df272dc4e10bce462438786d11d22396a9c4cc6d1d7630a29c3c75507de12b48764a9189da11348028f330b6e16c425c8a9120d54e1625483f2a30b17c41f94e3f81fa3652676c02500fd15e60899184850b38fc2bc4109850a042436286dc8c670afc30d8632925f18bc31b8607053a1502176c2ed040a080467642ed9a9a082c66f42e385da0b8c497892905b624aa497c2eb05c224ba509ca1313fe1a4452a4d0f8416343a509c68f0d36284a055c0a9015602329c1cd4911594e062b0850ea6ff02bc06c8f08a02701141e8901323514df61b9906aa6f7023c1a2808ca6f3129c1e7404b806606d415a8f650096025a9bbc0fd00f14dd620080b1013920a641d882f049a20a26dfc55f1a690f062ef802b041e36fc1e0901aa6e7014c1d3537183b220c29b7c11922754da60ec8df8a6cf157c835536383e601a29afc0c100054d6e434885f05ca22aa99ec10d1e2d42be0168fa700f603cc8575331817e1fc2766c5ed1d994ca61df9096a62700c4903530b817e1f9202ec5ed03c2017242ec85d10ca0b9443f5309804a177c80d52d184320492967c43707c1419e11d855f20cd4b3674d8d94a57b04bc224892285ff116417f4937926e0b9449752b189ce21d294ec22501054a267c6865f0b31370602983751b813f0e0ee8060801703d40054dc1a1da45c4958400b9b822a5c0058fc2940f0414503526986b618ca933c21125a1450e8a191d31791450e8a1905ea4af40d47c051439796014c27391430e2a1c443a7871b017e47b42e792af0ead48f691e809ca3db14cc8f683a8a06b10b43069034a49b14442b947e382461f8a91fc5090a8148f63068568a46f0f5497c4fef8d76379c7f7522f9fae4a44153522b81ea3162905c6750b47168c3804f01822a3fd4229800f01d603bc1a08f00a3a72f2c060906114f9472e2b182d4a3070adc985516f8286024a828cb0900760e44288851f0ae61a7c82851658ca211ca875c51124ed3d1682b8f45267941ce227920a8dfb1bf487c505f818229f2815c4eb20a940561ec842321f219d47f9c6ff0e66127a7e9c12f0945349e28b853703ba349a7dfc4590286) (ReplayFast.packedGroup 6 0x4c2c185110a4a0f3c22184c3004619447d3872b17ed2bd6a1980330a4a0ef204bcb9f012e04040828af4a86716242c193e3111916fea118e4f0b7d507e0098583079e190422a914ca83b115c8a6451d8a3a188434f858300260f3a7d8c477090a3ec2539c033006e14945398955169529d6019803714ea2d444aac5eb0cba160c2c78589034e07844a881af0a3a1884a0f831712b6091ca0e8955068e50caa0fc013283e256c3188988a86741b40098aad079d507e4a8834b048e0c844aa833f283a1a048e3906d08aa3912a0ec98b0c5e4f0a759d003071d11ae2358eb2a6a30b04a0e421f843e483a5cfcb9f15c92d7646f84391359025e04b9351283e2d7204bcb9f163101260248096a8630fec209433186760ce404840a181420cc435342678672099c1b5542f890e14c2a16c30901b550ae0cf915484db0aec13683649e1f05c47875429857609b41b154279c6a1662a12c44d09193f0635f807c8b5f4ef42d746179f82024a084c61705f60422a11c5bf03a2170aa10c5250b25507e0828aec9b1700ac105807a99e7362c28a8cf2968f080459e4a5d9e6607148fe494594ba25145a34a5d928a29724e3c03501ad26864d089c6a24b102c892541d838a37b2a0dc3eb071d277611089dc947f0fac51f5419917e22f4346887ca12342447d050119852103c2088c6d009a0eb422890110c21505e2f38209203550566fe91dd0721200e203880283a7151472681d3011d168e29b85a324d5504e2078feb8d3e3faa839d07324a5482e0228f8507ae14dc90554118402406aa07c70f03fa0dfaa06c5f320dd4f5634f840f1e563e024e2c323132a2f524d0c9a10d1a27126abc6631aad400e80193d4a8170acc15d81b6a81307f480d54078052488aa02c623082515ce1e28572801300a4004540382260864907540185420a6c0fc425b8b2a164c328851104b53e4e0168663234a16440fe8f92a23f12cc88f509fa13e04cc00a8092878f11141ed83c6a7ff157c2f893e2a09f1b44382904f08dd4ff676d907921b24fee0068265011d4fe622c80ea80cf194c0338f0c88db131c222846c874f0eac1d34503806a140a107c20f16294fde1b690fe914b14dc452494d88aa0f3a49ac935128725343498942a7eb4dec0a4510f881e443a9cac62325e30fec20b50cfa19e031a79dc48308fa121c79d4daba5e236aa9c9c55f0be649ea968ce1325a238a2557c55d0b962aba797c4111e5d4e460a483490b8a4bd62e185090a853c960228f249b8b17dc6ee823b20ee371239bc4611c8e1cda881c4df22054b4e01680fd088e425a642c1dd190949f61de90eca36b177c8da8dee874f4e1c1d3524f8ffe205412a88088ebf0cc43af8282a4730afc7174f75867a1b8a6f6c3451bd90a0e30b82ef05053a5e18e8e548c3f187c7ba40db81b63a5a862c61f05720a5205bc0b7218948ae86780c8838f071c0d051c1a7be39ac2ca51839f4a14947b09031090e478a8bbc4072729427670992d31c514056112811f0cc64e4a807c11f22753ef62679014900714444014fab82661d723abc5330ead25de21181dd12ed3d1605f87f89dd7014c927498d89de04f4775495d92ba2634346869914a9228633a8423114120e628a88389d830f4c80d4ea7823238a2742c3eb120921b643182d910d939962908fbc9c8712c43714dc38ca6293a401c02d1d0a0e0a122c803048a20026d4c57d272135de5c380f51735355e98691a4984f0ce4135836a98432d0c68b820119ad2e2e0818c1c929325245b24b799c8e3992556c6471bb529be3298b5483cf00cc0f34a5d9c86080c5944a5b8062020a43bc8772471083e64b820f18f1261e19d833908cd260e0018d5692cb0f24010494b88a6113c04e4945955a390a0f3c1e71045032615b80c9128a252c06383571b85252e4a280c91f560d5c6544949a45632c2232ca6f03ba2caa231c46508c5251e2af8596928b0adc063816b1f11247e92984bc9137247c4a34467808e024a122c2450ffd032623380c906d205c47288816904b05dc1b44467856e226c233449d893a2fbc08280ff184d20862668ec0893b2fbc66180f718dd126624e8499196203dc62c449d9aee313407c8ca68933041407f8c2088cf3d3c734846501e6460c5e6446581e6119c2324497893a126441284971041126e5f684d317d1126624c849b114109e615b827880af015c97a493f820203ec610489b82ee031a411c185036907565c581d515d91276456889b093a208a180c93f06022fba49fc6570caa362a490c2111a65032672880c89237397c2a043599242252c2a6894883cb153445a40c981923a9c31488b0819345dc06481e512360d649e2491b819245dc0f68faa8193032480741d597162b8c07f8af4819345dc1ac8511056e07541388ca9030a470406442798526182404e41d5a2ee144448e83591952074413c8217035207f40e9816b030a25947a7892702e23c2c0bb82b707e607541498e692306182430286070d0214fc72f839d013a42744a2893f1236252c2e885e91b5125165f78be917da144c2ee84d30602293a49fc93f268e041c5fb493f927e2de42898b64927f2bec5798f4515f1075629e81d5076d24f607a8c2e923f25242a58920923b261c52e898314b5119e23484671125246e48d891d127a12744a2491d8936126449f491b923a)) (q (ReplayFast.packedGroup 6 0x1e8e0098fc68f43004c7c1479f8026471a3cec013227d190600986408f37004c835479780263f3a3c9c0131bb11e460098dd4883b004c20e41978026065a1e7c013079d068600981a08043004c010478f86921e3625a863c8f17082464447898cc61e161e8878503fa4ec45158e9f215e172420384c321d51e161bf870f0e8a42042e484c323551e0e205837c8f03089c2c9477f8122013c1a481488efb0f4496a477b9d2249323bcc5df239a14549814777880e11b23bac0131bbe113c2288fe120191dce00991571ff2011c0188ee10da6388c9b38149053e02ac9b1477180263b846ef80dd1e2d1dbe32682d28edb08c4799476b8816136484b476980262c241c780d70a3e3cec79794128ecb108c591475f877646223abcfd70c2d1cb6227840f22251bae967908e8dd30d3c12f46e38a4a166236fd0ff080e483c2cb80f322c91b7632c85771d7e458a36dc60908bd1b662f69103069e3b5236ac1b50366061c315861088030ffc2008fb912351b163138eec8d4f13dc453469b97ba102c5eb42fba04240aa17bc2fb05ee215231ec0130dc64ef4341463983b6236c2898aa68c2b185407a8e8a8c2b3a945c145c180a641dc1188757075112f62ef8eb086f307840ee8ce686ef26cc4d8854b129d0dd60e285c086e70a7c36a40ad81ee2e5204fcbe91d3e2bb200fcb8917aa03fc5ee401d972e2fbc07f8c128033044c94e40138ed200641b983752872004a00cc09f06ee02b43b2941f0ed9004e00f8013003200743b5809f097a0de22a3c63d0c3219a2294c31f1cc50de60568765013e1a4c78c877086ef18f41bc83770c2212f630c876e89574a0c5a4417782ee372a234c02d1f2110668c3812487ef0a7c15281f8879710bc05a84bc879301641dc4355879a3ab2157c2af226d0cbe0608a5c865b0ddc4a642f581822a020a8c3dd02a10abe8e883ee85570bcc4e74283a8063bea13cc02d0701091e05382788393014458241c18762271a0dfc3ff223d06f60b48d2483770a7c99b41518ad64e8a085c3cd2535027e04f80ad9c2e1dba04fc09f0ec9029619b82b306060d92051c4ad029102860978c46813f0d2c04f86710d1a1e5c3eb943b0f59027e04f87d9013e1e743d6409f8d321dbc050809f0f8e1a6c9ce860511fe042a04fc0a1013e1dbc05680a502a250ec2a387af09564e7430286390c92381c47f877f0f421e9c3b987a30f221ea415781bf0c2a028c1fb832d03750546052869706f20dd43eb87c91b721f347089088814b1a5c30d8e07014a1f5c3d88775095622ba050c76f0142054470881bd0fae50ec3d741bd8d2e0f2c1ba90d50f3a06f472980a50b8106f63d5877f0f4e16cc2a587a882a31a640a840a18ede1a6405081518f8e1a6c708810b82a21ee4052c10b014905463c089210a961eea056c37306ee1874056877908250286a1e80a0814b38d43e840a18ede1a5c1bc83770fae1e243bd84ab065e1ed405281510f9238d430d87831c0e391415781bd04921dd43c9814d05be028437441518d2e38443c18e51055e06f43c6818f0ebd042e2c58528815b0dcc1bb8483286d027e3be83c914ea027c396878e813f03cc3df87dd0dbe0d2c3cd82f506f20dcc1bb83750556471436c810b0eee02b43db84190c0a189c9ce87cb0f160cbc141878503920b043e7809f03821a9a085c2f50556471436d86eb0dba1b1453a8461080e1f741a5879b28660dcc1bb815102161064302939d0f160cbc1aa824714550f2607983c9091e1ecc2348bcc8efb03cc3de8a750efa1e7657a93d88efb1a643d287a10f5e38242558773086a1e8a396c0f307920dcc1bb872c813f027c05280c702da1df2141c32f0556063c0de824905061b6436d86a70dd6027c05283550efa052c1a493c68f2f1f1c3cf879d0d161e5a3e0cbe5171a03ec57747bd87920dcc1bb9435091d1a6e3de87d30d361f023dec6970d321ef214ac2b505291b7e1e4801d01de1b7c075472d8e5a123a294c37906e6186c294543d8ed250ee1b9837528730fac1d944ab86ee0dd425554378c3a104a3bcc3c906e60ddc2478779286b187420c48af886a1ed219cc339115d1b7e25786de9a9b3fec5fd492186f20dd4a1a47e1967a248468f454786f20dd42da85468f8f1f1c3f086930f811f1e34c868d0f8d1efe3df87d88fbb1f7434687d89937326c6a68353194d326e1a7835119351efe34c87bea86b16cc29f4e19853a3862255c4ab085542262a4854b0f053c6631e8f1885070aac14147d186f20dcc00f80132112186c297479b8f361f42a19c373178d1f5e3eb86910d2e1f823ebc7d70d1a1f4aa0fc6910ee11e6e3cd86970fb137a66f4846e84cf0aec13353e98bce3f02996c5db203548860808fc0a34318ac14b4e898b9214449114e8183ae02e40344e77887225ea73ac55d1d012e7e08c808495eb004c00c91a094eb0dcc20a46218c4214a2539c45727d106a60cc81a9004124de14f8e88926324dc16c82ef126125562298fb88a3b182473b4405882a101212dc1052659069e2c481a707e62bd20d3c5890c42163c2c185250a3a507c26181a700260f3c32084430cd2453422d84f92442096c4aa8e7514e5255628e8033004619448928bdd12aa2a2212dc1a70c42147400986410cd2163c2c4941f0b0613e491083cf0886130c0118b9f14ea096c5394b9f8a3a) (ReplayFast.packedGroup 6 0x33a42fe85ed0d4d08d68ad8f170ee24a9a05ec0bd154241845e040bd94f6166c1e88007012a2e6c81687170d9a1c4474a870d0df21c5475e870f0da213848479131177e2ec43af87f30a721eac2af85ed084a018422d845d017a3f8411a86df044a2eca17ac007239a177c38786d11d221de45cd84e10ae615bc81386391236500c17a491ba04e15ac4a68ab08adf15ac003894d0ade2a823bcc10d1c511d7e5e08bbf0f522ef2356d2731769001e356875f000e41342b7c0590add1db68138bb08ebf417c00346ad97a2001c1ee87d923a62f4a003c0071785097e28b9270840f2f5c5d8802f1892145c5f192710f4a2f7a003cb870ef20f4400385e707c61c5475e870f1d221ab45cd825f0c721db410384e71241081e8cc839317360f445e283dd201a14449748a5d040e078454593230ebe2a3a3b6c56f0eda2a4c5d9463987a2179c1f187150d4a18e23b6c56f0bce1db23f9c1e11d491db63b687f28ef3001c2b5824311b50cd60668243076e07d419a4007800e1ab487d8b9a800f001c5038779000e1ab45cd825f0bda246c54e8c3703b63ba438a8ebd23162fbc549c11f1e2d246e35680391736090c12f938d14f2011c78b8773138e03cc5ca84d5123630ea3bcc779000e281e7118b968ef3001c1e88779140e31749d68c36940f00c43568b9b0486097c1e8938d008e3c5c3b980f31526246c26a89c7140d246e2f690f50e2a1c5c75e86cd12352a4e62693ad185d246e48d8c2a940f316c9d68c34800f1ab45cd825f000e46647118bef069a03dc2f68a8d09ce3ba438b86cd02be04b47704007940e090c12f909d0d5a097c5cd824314fa3c5c3b980f3138e2f3c2738006940f1df412183dd1c46281a3becbaf25962f1a356c25f1c561ab43be92f3178d1df6356856b04be1e646ec477995324eb454946ad84be38ac12f87990d5a2a348098d328d5b090c12f879902363e940fa83dd07260edc1e88ec315064eb453d43c384862aac356425f979a0016002825f25a2097c00283c317a2384c0fe904d007245645e28baf0cb21de22b7cbaf204e29f21e1c005043a384c12fc77d178d087e08c821e829b13845cd40d582324a72002cbc3000a374c3be8b87178e42ec387837107a203545cd84e11d59035636884470f9a156c76a8bd125b640a45e9400597862e1c85d870f0da2374c3be83d106e2111c3e6855b178e3b546e58b9b09c203e423790bb0e223a5438a8ebd0e1e0f0c2f68a7d17a201740f0856f000a018412f814d01a9372e85d870f0da2111c1b883d10f9a156c76a844721761c3c3688bd11d4e372c5e24ed59f4a3d8429280f3080e3d6c8f14ead8bda2482752c1db14f5374e5e18dd321761c5475e85ed0062021c0fe876d04b23a2e0ed8bae9ba72f0c53e90bb0e223a546e98bae9cf33a9c8fb477d9cf21df474583d101822a2471192f918253a2e3be8e7907ba2f7480993af15111df61ee8e79275e1df45cd83d1205a49cc38786d10a1629e273cc3d11d1639e45dd802f1892431c60a87d9182539e674583d11cf13a060188e809cf339e45ee4e8b8efa2e6c1e883dd205a1c3c93986ef245229ec018935f1d03481c76f477d8efa41343be8e2314e91df65e692ef0ef922ce1db88308fbb102c441477d8fba3e745e6877d11662ef273cd3ad17751f763ee8a889ca70f4473c4dd984860f746ec47dd87a21f726f0c5ed03b6394c89c8d228d5b348c2f68cd7156e462c02286ad1bc1394e75e8715217539162708e448c73145431c4e458bbe15ca31cc5ed03b6156219ac8871062078431c423589c20d348a8825d066a08d268fc5ed0e2a3af40ed918b1a3d377e6a28d2599ae409c55b4ad987a22e6c56c902d24e62a3256ccad9158a404c2ef8d6a95b30dec6928ad88f07144c3c14dab8bce36aa459d1ef0e1a1be41e888b29bb7000c55f456d89b2102c2b64dd980062aca6d5c3d11b5537568eb91ee9b97196477b4db988ae0f3a0b1d04d233200dc5cd8e231fea2f446dc91db178a2f0c0b180f7170d058e1a681629b732fc45cc80f717e22f8c1a6907102c71c5c36684e702c602fc53e45798af22f1246dc3dd11b534966978d1725e62ada503c00317f515ce2b99177140d2e367118bd0916722cc8464b05805249c257ac0c1151d236e0018bc68ae719642b988da95db15e45f249219e2e456c38a871701e607f475e86cd12412b8627e8884954f03045464a7587ba000a539cf491989297626a90b71e62055a4e7c35306a22f524e3c03113673fdc0238f3304823cdc14e81cb0f5a01a24d8c29d039d253e4c39428929b030478b92a722b5248601880471e663b84118812d04b23a040ad491b869a462c740816291ff0db45178569079d236e32c8ee6915f474c57047dda5aa29ea3ecc21d01651f5e1ee91d318291f4e29092f08fa3376c1e747cf8bfe16623e6c07520311f2e2f6927e8f8f17cc3e347c9842e3d84292840f2062165c32d86d48f8f086c32e906e8f7f133474e47bb8bc61eea3dec8190c4a20123ddc4df24a106a6320845e8027004c0d44049802601223dcc01314e51ede0098f6e8f6b004c7f545af802616ba0e3c013038d1ece00991f08f63004c78241cf8026073a3d7c013245502de00980b68f5b004c86741c38026070a3d5c0131bbd1ea60098fb28f4f004c9bc404b8026012a3d2c01326cd))) (q (q (ReplayFast.packedGroup 6 0x2f0a0b1cbd10182063438f8f610a4a09ec0b1859b000a0f441ee85d320ba40c400094091efd1c7e13d8163178e2f0c0028789005a0f449968205178909ee5e6800504f61c7c5cd80fd21262e1a2b7cbcd178e15bc002471f82062f3213dc163000a417483280012041058e060827b17a20634292871f0ea62f8c1e8818d000a1c7c2928753109e221c5cd87851f3a001460c85ed02c6000496c488797c617b43508bf0909f1e04584852513b91d4e0c6855f0fe64b6c1ee8b9b06d2273c3d284fd25611c7e4438be3031a00141e8884f0e3e2f542af8f61080e149408088a50ca21d4c5ee4887800a0f4444388db0f0a24845cd891b2126314a490c91b020604046be491b8bda3f0246dc887031a149411081e723f922be9cc808e910f063400283d1109e4b6c5cd855f1ec2149401987ab07f6221a452c5910b2e17240fe8fc0910f3bfc20b85510c4607f42c885c91f81213e427818c90e7250c499484f8abe08847b080330aa2105c1fd87aa8f0b0814694427b84f62f1a350c205244109ee13d86a114e91c7e96d8b9a8d432f0c00287850ca21e240c683d10bda42ec3e58715040a1c7c3508b9b25b634a2350c9cf09d61a8213dc27b17362f4c96d818c84f72f1c002827b17991fce1108e988faf0eec3b447bf8cae2fba3c1c44726291e062078f608efb003c87147798ac636e2206c1b907ee4f12204c637116d0cce206840906651db61ff842a8ebf17a4771418d831a0012212c0fb17d906365d7818d03ba17a48af418d884a0e4c1e8802b031a11841ee84d907c21c3c0a7807926ee03cc06083bb14f2221439184f4884b0f44015818d20b62e6c35684d907c21c3c0a793771562424c61c418d831a15cc0c683d10d5a345a0c6c75f0eda0634015842503fa02ca212c5e9203906363bc8b9b00560f4421284e707c21c543528af50a6e174c0c647798bd20f44015874520361c3c105814f00f203cc0fe87450e2a1a940c685370ef2198c751835f1e464a5c72894188ef30304564476d87a21ab45e1475f8ebe0f04553475f87a21ab41e08d1a8ea7040c80f46ad805617b4a0846a7a0e6123a31cc451079d17f627a88a68af3175c453457381822ada2b7c02d25d915b68468b7a800b0014574453f8abe1e02265c4e7173510961e88df0878713840819250866b18ac20b42079f3a2e6a0b1c3d10f7d02f61e88025282d001e1e8820927d100160028163000e00dc103400782c60f742128f170786132c0038fa3115d001e26580bd084a0cd40038b9b000a0f44830927321c23d249308c18817b10941e180bd02c60f7426591d3011208746c944cb800a058c5398006884b001408a800687870f4478b85df07864be43a98a7a878702f40038163000a3c5c1ee8a7323a62b3c8138cf6866b058c00280bd000e3b6c00790a508a63c0a103c215232e001a0b1c005000e455c19a8005000e04540b183c31f4a02541034163884a0cd40028007022a058c7d28be314fe37445d84163800a38ac2128335000a2f8453f81630ed91096003800522ae001400384530f560f0e05e8335000a001c08a83dd1bb6260c9f8876c866b00140039157000a001c08a93f1017a0cd41ee81f50bfe0f741c983b70bda1fcc4b14335800a001c08a83351f4a02f446d4335800a001c8ab80bd000a001c22983dd07261eac19a4207840e2e6a10fd1dd20e902f60029397000d00165e680bd006e382c1e180bd07ba4ebc002821f109e02f2002c21f017a10945cd91cd000a1c3c377878307a2344472d8aec884b02f41e1821f000a2f1c0868a5b03fa2aa41e88bc50cb22f0c2f383e30e1e1b4474886ef0aee0f142b643c3817a413421283c3043e02f47118ad91a65109605e8005021a3e941e1821f17f64bbc54643c3843e2f0c5e38dab14f9087e10f8b8d0179087e05e821f084a473438786d117363a4472283c2884b4cf4003421f843e473438786d117363a4472280bd078715e4002421f817a087c002810d241e07f48e6870d0df21c3c74885df178a19642bb8a7d0ab61e4487c8bce85eb11142638f47229108d63ac80ec817b0bd406082f5046a02f41ee839307860edc21287d90fad109606688870a2e33ca1e1c0391fce377a17ac2f5017a08d45ee92cb17ed0bd600380bd05ea3fa44a68771078635b48998d688787456c0fe80071e2e044c04a8b9b046a02f46f042f58072001c05e8095173634946098bdd00320f0a11acbbb017b0f4405e842505ea08d45cd902d0e1e1c443778e9524523eb443942f5884a02f400383d1012a2e6c81680c105e9109605e800707a21094265933d173640b438786ef245214fc688870f0dde48a40188bfb0032347a29fc3d1205a1c3c37792290c723442265c425000e0f4404a8b9b205a1c3c38886ef1d2a48a47d68a82884b1df45d842f58d5a29ea05ec2f5017a109406083d1000e1de45cd902d0e223a547d680391fce2aea212c0bd000e0f44212933d173640b438a8ebd22b607f45e185ed03b64a8a212c0bd05ea001c1e88235173640b438a87111d7a3a547d68a8d14fe00e400c85ed03b6462c5404235812a001a05ec2f5007202f47f38bbe817b0f4400382f5012a2e6c816870f0da2138401c83dd017a08d47f4915b1e2e03cc21284cb0bda174c67544cb872613dc453858b0722101c51784cb0a7e2294686442587ba) (ReplayFast.packedGroup 6 0x30a45fa476b95da142a3a6c50b040e157c61746298a16081c3e98b6288d3081c2348c910c52142a234c50b040e03042348c8119c62cc468090931f3a426c6188d03110e33c407e802d0ed511a610386a10e9a2d04648909308d11dae92d807e88d334fc100846901fa31023a6c2070a16426c5fa46a181823452285c05d17fe081e060823d040e01742af850b0ed617b43b9874d12361e943148ae717361a845498c348d4300b41e984d524a21a845c6893c8e9b081c3b5805d0a161dcc2f6898315ce1f2c5cd874d18662a4e5a590f08f9703047ce87cb005a2a4a4c1c5ed0182424c5738b9b0e9a30842738edc8f9734141e987ca8c53246c3144773a13633423b5c05d040e2eda285c0c119c22cac2858c2d0fa6337c3b587a519ce18a463d80f521624382314c0c1008e41f47708f9b0c52023a3b5c0c119be00b4616876b19c9142e060855f2126246c55d8c7b19ca2cb466f42078182081c11ec7730479081e4c1850b040e2cf40608c370056145c0a58fa724e2185407a87a51895081e1038b3d0a1600ac7cb8aa697134fd40464aa7967a142c553898301822e247508ca09713011c060907d1dc23e6c04786291712313462946299f7211440df82d50c51314e0608bdc989b00ac3b5c44701fa1daa5c4c0c117112cf62858aa7167a31323e9c55f1f0240443e94c4d95da2a9a59ed2af1d992bb6060909b17ad142e4c180c1189a2cf457687a50a164b245a8450b89c248a43798de72756142c5814aed967a31349148c530de21c445764b3d954e2cf462e8fb920222bba62ec7d316c92cf623087d31679313655380c1189a3e743d28b17164217b45df8b1b005e49625dfc035177d313655390c101823134629d2290bda4c42626cea116a518a67dc844f0abe430c1d487a1103a421c2c8906f0c52089c1ae933a98770f4c9d64c379f422d2e0a7870f23f12a9e023805d011e08c44b28ecd01822f624c1c0c1123630dc4c1802f15d22a9c6108f9495db03047944aa789c200bc94c49838abe1e4461b80c10abe260c55d891b154e17b45768fa1029e1c3c73d8d3095db246c55381db0bda2d945b391490e2a3af45a38fee954f35546a98aed1695260e02e891b130617b45538fa1029e1c3c73d8eb11b312a9e4c181db0bda246c0608b6f16da4524553871518733af47f74983923603046ad8b4d25ae13844c193e6986f424c5cd4c2f95762fd25dfc3ad1d652e360168f930b92406c91181fd1ef51d7e0a7870f0ebd2cb601693e495eb00bc5624aed80562b761e9905a95b307341d44ac98de21c4449247d38abe30a463687d31f012b168e48f2c95771bac6364aad80ba2f62553c983167d2a966698d2103fe344a52dccd314b62cfa3ebc7d708be0ffc02b4383805a3e8435c86f10a2e4c841c1437d8a2e076c2f5840b1f0e0df254ec517243a249254ccbb1040a2eca549c5ed24b12a369da8fa08f9730843e54a79837e0ea253ac1ff167129ce6878ce1040a33ba4a0c5ef128129b602e8bc894bb17a480d4a5b84163482503c36d0d89260e1008d1292cb017459f494d842e02ca4a1c60d013911a628b846883e7195c7a390aa8387070c0f9493384424922490c6411ca9246e22987aa8f3b17cc11d907d0f3a0a423b9c7990ee5200e2c8880309111f463dc87d08ee30d4c271815e847b1dc4740803101aa08f43d548db82323e8a2bac55f0aa215d42cb48a587ae108c2629216910f080466a4785a48e1e12427cfff12c91f5e22f850d080600823c4c7a709f51e16392845f0c1214ba3a9c17d03b629b23a2c725079d1c7e09587ff28562012382c45b0dd643fc88885908db7190436d86688dd73f8c1e746e983ba33a231dc5eb0dd107960f288b68c272a945ea46038a42163c14b856e8af743fc9ca85908adf15bc41f45758c8219a22b7c82b05ca20b211ec0471e663b840188f17047a03740928f9d0272140628683d180420e6e201809c831b1054144880c82fb0784232415182a22d2a0b1ca2f21fd05465a38b2c80bb00145e540078542393c7364005800a0e6c8308bd2800b00140a8818d0076001c1ee83930fad00165e68005073605f40b180fd01e601740398b8717a61c8c2ae8dd5179d05f602e839302a2001c0c683dd15ba0e6c8308c1a817b13d40be405d87a200141cd805d017a058c07e904317362f0c7d58b8680bb01741cd83d1000a410c5cd8151031a3ebc0b180fd0eba04cc5cb405d800a0e6c012805d178512fe2af90a90f55112e6df91a482a32f1c22581510009112e1cd83d108960e6c5628bd10736001437782790a22053c86581fd0b9215bc8238c1f098649d4840448f8bde175c68e444b8d561bec38786eb219910860eb8ec88737001c53e427b955a12fa0b1d02f0009001e0608bc3000e058c2f38745000a058c104870f029e01ec0008e531f3a2f3a003cb9b000e058c2f38ee8800f001c0028b9b01ea040c0b1820907a21c3c386814f0df201ec0008e5307360e64210827b089615745e9444b9d2208242f3807307a20dc438285750aee1404309863b0896180a13dc00502c60824387814f00f6000413d80070e3e394c74885e701e6063401983dd091e0e442078bcf031a2c249be448f961215ac288851f0af6194434f848f070a478238fd34f0009001e5e18163000e001213dcbc707a2058c002802d282e)) (q (ReplayFast.packedGroup 6 0x356004805d01aa2eda0a8c64d059d03560048207154203540088fb92216054422a87b90012097c18780391fc215d2187c00901aa0044885855f0f723ee40a8820704be18ec312425f99ae07f466681e104be1b6463e425f89c2273c25f40d581aa081c0048a7a81ab03540088e130012335c004801101aa00e4187839f043a2ec40f0825e873f131c2708c82861f0254280425f8bda07f43e590f481ab002466b801100121f645d88bb50bda00a492c4009840e01741878a85061e0044004822504be01742af83a1073e00e406a8b9b1a6e13841e784550bd23ac438786d11cca1b7a1cfc4b11afe356c9d584eb073d12c61cf85e91d621c3c377922717e50e8618780110012089412f855f040e01742f988db1eae0e842df8b9b076e1e9c60084e1110911b63308610861f0024187834d869a00421d0c55f079e11547328f56861f081c008800904be157c1e784550f7208940298eeb0a76184433085950b6a1d6c259870484bf081c02e825f150a081c12f8a89040e0044004830f03ea097c56b82250abe0e8401c920f0aa2035407984fb018a18bc545846d14fe076c73b88cc87432b5c25883a115ea2aca1d0d3ab15990e7e9b78b9a84bf29b4008800904be0d361128e1284bf0044004830f069a4dbc5fb802704be30ec9648cc084bf35a412f8c9e869b2f1c26f80270bd23b2a187cfb9044a157c2f987c71eae503485486610a7614bc7b6861100720fec3eb83a1244905462af83cf0f7217cc10e8624801301741cf8207156a0044004803902a20e7c10383bb1d6505461cf820700ba2ad42878011073e081c02e834d0f5634843ec8d1303b21dbc0fa8e291c2620b4301815121fe20bc1fd830f08be19042b7434d8a1e01741cf80110fb22a942af8095173615ec0ec86a1069a1d346cc84d5097d1d3604a8b9b069a138425f46a180ba2f9a2bdcd5b17aa357437581050eee43fa287c05d073e081c55a805d00220e7c3ec8207004e07d428781d91165143e6ad8d4f158a357225fc5ef1dad00261cf801100ba1f64552820703ea0edc9b88d4f0a2e00221cfc207097e00447dc850f0f52014c0fa910b08aa1ee42af875f0072400c75990ff0e9a18442bd839f0c3a18ac06283a906d20b1c350474d9f72014c3a690c28ebf081c2878fb9077a43b43a6c4b30ea912c62588ac08a7f1d648db82ce8a1f004402984bf1f72081c28781f50a7e00e43eb86050c8e190428084f710421d3455586130c5e195c529450180a63ee450e86d3053e14023a6c4f710420da4100453f9f72081c1de90ed037e1d52287c011097e3ee4103855f08b607d43a680390a1e1bac29f85748e9b025441084f7077a2212258cabf15ea2b0a1cfc39f073a12c49ba884f0b8d080610089588e0b0ef41d246a1a56614f42da87568c773bac2da875b096649f2312c5931cc24a5229fc58b21fe369427a84170c56063a287c55f0e0a3ee20c7c85f106e063c451400983ba002225fc0110abe17cc10e8fb9252a19047308592889717cc11d87730eb60a44176c34920d909e67b68fb8847b210c42282d9108d00460088bca840325f4346897e82a30b6416f882b0c4a20fa059c3bd1061004602e8011176e00445738011040e29ec00880b322e6054401287ab0402172411e81fd1532198c8398cd0847b4b8476c42018f56113c22887a50b3608f47f0820103fa112c176423d8abe1d7a100ccdf19ea17b47604151816600448b987a502a217241008663047a07f41bf92de847b009480d83d319b108063d28a99004a3b6480d86bd07a63af467383790c762fb20a8c7a50abe3e4c29f851104f21bdc77c90cb03fa165425f853b10390046103801100ba054455a417d869e134c76b4151802208f40598011040e45cc3d286a115150046008805d04022bc2008c74d040205f405987ab089e11448b9855f03fa05447f09073103a11ec29d83910022143a0bec20704021e748b9817d0bd22bac49287cb8e2a3af495782588e9b1d343cec20101661e9457b4201840202cc02e87d307a61d343ce87ab0f961ab40fe8a731a9e198c839479d87a6009c9c98a5b0f3a3a7426a8b9a8fa70804059850b80ba1e946014201816645cc10083d30f56142c35687cb03fa343c33190731a211f2e0138a5c8ebf1644331853e8a170f4c013855f258a07f468791a51d123a62100c0b30f56113c22887a522e6157c285875f03fa08046878d551fc23a623afc75f1db1142e3d28f991a3102ce5d782070a1602cc55b47738be61dca3a6cac9244d02ce0598ae90a1645cc83b82310e9a345a3b9c23b0f561d6c25a82908ed745ec81f474d83b217bc6fc46a187a61ab455846298d761b2c7a5450b89b22ba40599173151a2f0a234c41f093d0e0e05f8b14847b081c53440b38166017460040b392ca081c05984df151a2ab2059c38303ba02cc0fe823d1ee50e0e02e8a84847b00fc6624207818208f410384690706246c3d2874d0a161a843148c311a0643c435d86cb255518a63a686a11f32142e3a683830a163ee4808891b08d2081c0608c571aa233c407a802b0402076c03f8c390d790e0e3a686a10c52081c1c18bb88d43081c350474d840e2bca314c207177218a43b58201005611a43a6814b0a16081c5bc807f0d76379c3b987cb177e2fd23b9c77318111f2e28582070fa6361a3b9d279080e) (q (ReplayFast.packedGroup 6 0x187c0198135032a0084052809d26ea0a8c1d483650b665062052c195009a02f473392530c3e012c0cc9419014a0cec07641998aa608d209ac04d017a399c92981e70c3e00cc0348f770d4219bc74680ea814f002402680bd0066157c0cf819900263ee403487af048e029c072863b0f2248cc06340df80c6172402b800901aa157c06f81b31c2204d40798129128e19447dc879101c213d46d282f5109a21a4170885e826b002401981b9003606cc0f7894701ce04d41b291f5067603a43504135826a1ea4350413589ea36949c140df80c6015c02680091ece4e9c2c68fb901be04ac094925d1eda105431b862c81bf015c03180e71f72163402680091ece4e9c06f81a108063844a0c826d0546105425f809c81cf01342d9841d0751037e031858d0012015c019804d1ece01a420a8e090c4a1a8205ec03303de0adc03440638abe164c0048057009a03541cf81ef017a018c06f8128817b0a44136406380c6075440a88090d2e4d6440b85471031018e004819303de075c01993a70abe01247b282cb068a03b48418f6d0b2218640bd9233012e1e2438f8809100e0b642ba4057826a035405e86411caa3ee42c685c90ca2018c70d855f00ae03cc09480e10f2208f417a405780c6384435080d500c6386c09a80bd0b1a190472a94011f72002483f85010cd21824708855f0f22039c0e381790e7236d402b41c7812e13ec49a40e781ce08f45f484f506e902f605e812b223604a20bdc87d116e1a4445f40bd80c6384435080630abe0354a008329058204d415580bd012d04d609a812901aa018c70894011c36157c3c8817a826b03540318e111c3650643ac86a11c22500470d8135210605ee31e941882d7202440c82f3100104d6004855f0b2e500470d8fb901ca1e340e38ea9283103265f48bd50bde22da031c0d500120e7c177817b1c12192409a806302d620947ac82a3066e0324350877d01d104d609a839f01aa00240bd82ef02ca1d5229fc86910ea0b7c455413582f6002406a839f05de04d492981b31eee187c40b81d501d603bc0b68759096104d60bd813503aa382440b4135873e002406a82ef0abe1e44919839f1f720354004817b05de04d407380e50a7e0adc7db80128a7f002406a839f05de05ec0b68e090dbd05ee1cf80090a7e05ec2c6903882f714fc00480d5073e0bbc0bd81670ea905ee29f800901aa0e7c177875f02f61d3470b86a08e9b1d3422c84f48ebf002406a839f05de0cec0b7836505660afc7dc80e70dbf1a8409b86df1b4a4d6a36fc49b11511a860ea88168a7f002406a839f05de14fc35081810252157c3af46a18252157c350453f801203541cf82ef030605e47dc84a909e90bbe1b48097025620243ff89cf0a7e192440c82ef100a187c40b46498b1a24840d9453f97aa078454f42cb8a7e19241659423054d0e7e36f8e09073d1b7e36f8e17073d1d3607580ed014a1df236fc6df0abe1d34094813303021d7e3c884f48e9b1b7c0c1910b09e91b7e04b812b0ffe20442a788148db3493c2b78bd48d430374879423d85d608f2321c9e113ae0b9450640df8abe037c0d042f597d22fb417a8d22817b0354a0086431c364a2c099845901791a565f490f517a9193e20a81290012189431d92531eee03c43ac891f1b4a135231dc55f0026037e06f90f28c4b4e9c2af862d02ad180e9ba80208be71d648db82cc8b87293452986970d2a27fa2bdc6890d2a280a2bacbe917aa126c4a0456f926224a449682df1255154e02685b31bf60ea22a8c3490c7914ee2138455075216cc260450f97d2139426a450b88ae193a280c5b31c860ea226aca5514a61a344ff44bf8c5a3db2258cd49117d0bae17582e121b90bae42d82eb10c90e861d089db13d10e861d082ef05ca277a1d0c9d105be27521cfc83d116e153c458437597da134c9c1434d90ba21b416f82ef10b50ca61fb832903f10a46980833d05210d161a483450b850ca66dd8374855720544088549102614f4754881684bf09e409442079eda03aa0ffca131499076e5f2840b17d505f60be89950556276417089e282fb0d2c9e0899482af3db487940d5929a0022059c02305360cdc724832a80470ca419382b31c9100260048bca8023114c1e7400980ba008c5db820700ba004400480230fb202cc1e980d5275a1dd469540d580462ab2059c0090a16008e00880090abe1e9405980d5044a434474c8023007214449b785e902ae0f4c9118bb482af33d48bf8c8281ab02cc1038a7b0166004400480d50f4a2ec40f08cd907a6157c90f80d5176217b402991a90e2a1c5c75e86cd02ae023c9d490d882af333c6158c7909a6055a059c20700220024059817d044a434401c80d50f4a29fc12f8a8282fb0044004820701661e9406a8a7f0bda076c54081ff02fa2ae212fd3ad07a62ae2059c0110012403c0088fb90abe0024029820701aa07d422784510f4a02cc71580391fc20e4427e841108f647741b4869f0b22430c20e81dd12b902ce0088009040e03540fa81dd016503567dc87a50abe17cc10e940d103a14ec854400980ba00245db8009040e29ec0048bbb002200243ec80d50bd23ee411282070abe137c1f4825f0e2a1ee41a684550d4a3bac5d885330a7607842a986110a220c3e330859684bf004406a936f09f600243ec820703ea2ec40f084df106d) (ReplayFast.packedGroup 6 0x3d84a10863f1e3907fe36d83ce83db284c0ff81ed0d26299a0f6ca13141506ee2f481ba83cf085c2928f61081e4a220efcc1501fa2e620e3c8ab0d1222b20ddc5d10bd6359a0dcc151079d06be8ee8f60835b18bc50840b7816e300202bc8a900ae22da0d5c3d90b45069e03b8614814b37f4052419f8d2e15ea0cec20b14e906669ff8008832b1d042db878f012105c601d93dc826b2a449004131870a140a083c4d92651039e88584ba816f4e7c57840a7814e041c07f8b06814f2d6c62780fd1af5026619a877c80fb47cc7ed405d81f62e3a02ac9bb13361a344dc400980ba00245e44049869e190a004c0490f4a002402493a70abe207403e81310132002402493a70abe01541b440999f7201f40988099009a00240198049274e157c228844f0d3e45343f985971c2e029c4128475219201a2053c0090092026403e804d08a2113c8a68e170262157c3f9925d06ca0a8c216833b1eea125c45484e51a81027e8d6848880fb029c098809900123d9c0248955274e157c40e90f308a2113c34f914d23c6165c3b7809f09fa02dc0fe807d09fa0e84090856f09221f041568407145613ac2678b22813f002496d809880fb2fa45f6849b0d2a0f4c387809f029e2d643e0807c813301243d28098816f18ac8a940a7809200249d3855f00ab1fcc29180548133002405380491ea24e9c04c83f71f72113c34f842d161249f204cc009014e012404c8b09077a02dc06fc637111902de304829f051610b47dd83a48133026400440a78012148c04cc049274e01562af869f21e5012600493a70abe012411080551ece00cc0268099033202dc27f80e701be04d40f6836b067a0cec19c80a7123e14ec23641358442157c0d98f771cd20c0c20a92530a163f2489e40e7801213fc9d380e70cfa029c09a8611084e463a09ac221051a19841918341123d039e00484ff01ce07bc11081e71ece4e9c1538429037604d4330865d0c2211540ca4135a4a64ee42cc40e7801200cc110804d274e24cc0d9828d00d2031c746842904f605c205bc19901da13ec45480090092088404c80a4814f157c32e82c90a15026600481350332002429184fb013218c407688a881330024024819909f64e9c02a8523006609e42af8dfd034e026415180a70cba16248a68e6d1f7210041fd80b6814f0024024822100aa06649d3852304f237f404c82a3034e013407380a70645039e004804904423ee402a906f01ce0a8c6fe803303324e9c2af833f0592171c8a6840107f613ec05bc0c711f9026600493a70a4609e40d38221009a157c05b865d0b1241b48a69423054e026416a915b0f46490a05bc009274e148c0198279034e13ec0268f67033e067405380b7082a1eb447e41a784420a6c143819f0cba0b541908e230245067e110832305aa19347dc419980124b6c02a4195885202642024171885244120b5c8b710fa1a5c45e405580aa00240248221274e157c0b585970cc21974308845521e505ae02a8009026b4e9c09a413788aa507209ac5230abe1f4206fc2bb126502967288e110365015627a80a500aa002402482210abe04d42cb865d062238940d982bb01bd04d600480550a4618c46d288a8814b01540048049274e3d444c8835f0a460c5c8e182791f4a2de440b405589ea0154004804904424e9c2af8fb908b611747b6914d061d01560988009009208842af80a50b2e19747dc845f07fe0fec7b083bd074a41fc02a82b1050e500475c40a58012012429281350cba45340528fb8826b002429283bd111e221434c886e82630024225899082130fdc21640ed89962f2a06fd40107ee07e46dd81c50b8d03565288a4f0d1a27f2067c875114e1a4445640578d1e22fa024c0091c4600249d380490a46015c01980cf04f204a435040cf9c0e013471a806881930b8c5ea40a78f460e6c7dc40578012012429193a704f204a40ea80570c66205a02bc0490012148c02b8293033a06bc14f805307a21eaa02bc1d50092015c2c4858b01aa3ee43b7817d17aa2024400824f102e38d43ff406390f621ac16f88b880af015c00480490a464e9c12f40578abe002402485230a4a035402b80631cba029c06481a70f6e19040d8914d002e0ffc38240c98012015c024852300c639742af80d5014e037c9d380c9019e0bdc43182fd1085033e402880105f22062064ce5d17d22f54064809703aa052c06782070bda04dc0b78861117220ec5f688a703be131c08440df801e4ada064c801102a09443ff40638012012429280630f6e19048a680a587fe49f2031c0490012035402b80a502d6025c03181d4817b02f406482f105ce2192064c84505ba211a05ec80710020b6c40440a7a8020aec19440a597d22f5406485ef1c6a21ec428824f1075018e2af8523274e3db4099928b0f6e04c407587590596003c00d80630c3e3974508406383620b0c15d8a1080af157c00480490a4603549d381a3033606ac0d6858f04f217cc0ea8fb90db2015c029802080af100c04e829f143a0dca025c36502f1012602b804d001200cc06a806301be187c05e8e670526182431580a7014a04ac09480ed032a0084024804b01b204d4a0c81711d0e247c4cc41358b6619f498340ed8012015c01980d500c6037c05380a50256013405e8e670c3e3d9c034817102ca05cc32740a5809a02f414986091cce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19d403f40cf804600248ee8dfd27c618dc317941521b60e2c14f829d0c1200341dd842d247e0ea2059ca5125ce39ac059407f8bae002403f8e6b117501fe00485d700f622ec973816a80f73a4c45d402b80fe085c0fe85e900463d8c1e984d300122bec1f2870f029e01ec0158bc081673a4c2e1407f8bd2008c7b1807f001202cc067865f0c5e22da067c0090046134c03f8f630bd202cc10384f5095626d2059c5990a4a12ac42840ada5263d7203fc0ad0bd2002410d91c109a601fc27e80d4815b002412f807f8bd2134c2fe404983be2bea011c049181601fc011813b033e13ac05680b30bae0b22059c19f004604ec03f80ad009213ac0048d710bde0b22056c19f009204ec00484fb1832175c27588a680ff01246a08049033e00246a5807f17da34c45a2810104ed01fe0048049033e352c03f8663015a40ac387814f0dde091c57b40ad809234c2011c049181603dc067821d009204ec004819f00460454044402380462fb41a880ad016613ac002902b0e2e1b340af812d0eaa300a059c21d209a00147f38da1001a093a011c21d0cc649ec9409199023e008c05991ca81ef012460580cf009204ec07b819f05822fb41ca8049033e00245fc8c1904ee2bda0cfc04902762ea207bc0cf009204ec004819f04a22fb412d8d4b04f2040407b8b0c84f30f545f6835109d609dc0608a7707c21c5c3668f1084ef00b417d425b96ce364449f82fb004a0304566425180120124067813b033e2fe460c85d707aa13ac1658b4481ab086c33192950912293491c80d4833f2c8c6648cb317060f542eb84e5005a0b2c2129250819f012409d800901da13ec6058579183101fe0248af70092033c004807f17f200b49b682fa819f04ec02480091646332465f8cc1196600b433c407f9b222dfc5968dac809304ec06782ef04a201fc0cf825b06d2273c5f4800904ee303c33a80491a2909de00491c1181e19d413c419f85e201fc12882ef09ae033c09d800904da19d40cf82c117d20da44e7827b009209dc5a740498bb2283c342834327be012213bc1fd139e0da422984fd001209da13dc009238209e61798a0e833f033c177807f04da2d041ed86751a2a067c620427794064f7c7358802833f135c9558449025e484c363407f84a20bbc067813b0012067c03f821d181e474c8268fe70112003408a824f17fd01fe17780cf02760944178819f17d20d4426b8009181e474c13b8af303fa00b4080807f0d761b2c950812d0eaa2ffa13bc13b019e0bbc0048c0f0cea135c27e8009238222b20cfc00909ae09b433a84fd043647043319295250209dc2448a570c4e067c9348a5484a30bbc26b80cf0276002427d825117d20d4413c827b06d20bd432b8a011cd6280c33a8c0e85eb369c2ec8d6284f30bbc067813b09f609e410e80092382135c859826c84f30bc417780cf04a22fa41a8827916ea04040608ad521161aec3658f1284f347a45a04251819e0bbc09d84fb04a20024136867509ae0bd413c83531a290bd613682f38bb22f6a13bc27914a20d2c73591bd0b86509c13b4251843604ec27d82ef09ae033c00482f105e64704136867507b61f0c89d80f302260944604836f209e2e443978fd285e70bc417780cf26962d02178c0cf17e90bbe09d80cf17490b2627e901504f50a469ef867f0c8e0f3a123c02d2196422c0fe80f30b324a548d840cf8276033c2f7824684b713f480a424f818241dc3aa8b89046e43dc14f81f704fd033e09d80cf048f13f412d40cf848e093c09d80090bae2f8c2eb84d300120a4410e91c1201e3f9c044800d022a033c2428599011a43dc13f8e3514210a460048afa848f04ec27d824704b509ee1b489cf13f9096e26988a6848f04ec27d824f0012175c1238be30bae2eb413d84d307a62eb41f0870f0da2096c067c21d2382015c7258e03019d096e5bd825b16bd09ee0608a8f04360f4c2698029160a14442cc8e6b0ada44ec18b80ce849f0f4c269813b00120a44127827b05922f8c00283e505c22f62164c02d07a6134c00482c923a62e6c17d83e5059604045f382e180a619d41e984d305e10b2601683d305c109ee12783d309a6002413d8d590cea00141f28d4f0e1a014c164427b87a6134c09d800901822ff433a91d317360f94387870d029e1c2417782f300a60ab413d85a885e735d456581011b290bc638682c9855a16a4384827b846214cc3ad90b50751093e148813b0bae093c13d85d70012326401682f107a6134c0048bf102020b22178d21925010b2e10d802d07ca494438780f30dde0b2a177c0090436470473742e199320f94928870f01e6053c37790cb03fa4674165d281235e355a160c4fd022d0a4609d84fb0522134c2bc429182760024160829085933a6c84542c180122eb460a802d15b90a461e98cb71ab236340609043159d06461df872a827704ec5e740499cd60a6c02481910b210946634844918cd04ee5e5828d0012175c1288685237a0a4409d875b1d260ed451142ad80a6175c26983db0cea1c5438685a90e9e1c242998adb07520f1423442ab88462902128c25105190a4634291bd0276119a146c00917a509ee0048be284f3294497389fc84db0024607425f8cc649ec08e821b06be4a5c9ef8e51142109462eb9234849f0024123c5d71a6908f64ad93c3131508d65ae89b6840f) (ReplayFast.packedGroup 6 0x3cc966420b87ba0cf4105849a873f0f7424d86bf073d0f467c78596874341cc244439f9b2a03ec6c58b84867b13ac2698c8285d30cfc0dc424f80a61d5483b90ad01b34dec09f80d91361058e01c80850da6461c0828021013a4dfc127408391d2020c46e41058316141c0b140ff820a03fc5c142d9837e039655183a881070ba448940198072006406c80dd00423e04296857d075238dc87f40198072006404182d90b0200840728f80850702fc5ce41cfa8023cda0afc05320ee1d549bd8139215a2a8c14e83a918a2073a053c5b91c023dfa031c0631785025e01c80850eaa014c662904d0505018e53e8bc708c2029c13680971c2600e48268f63043241dc3aa808504ca098413180db02be018a141c28301b206440104063867a173c031883b03ba2eca19ecbef0ba6018a17ac75500a60bd204bc0a704da0cf404b43358c960cd219ec39f04da0f4427083dd04da0e7c19e846107410f6638b86cd1e950f4619e87550286415c5c1870f029e38fc57243a180a649845bc812309fe203a1cfc26d067a1184029859b0eaa0e7c17ac2f517110e7e23083dd067a208427b80530eaa04fc83b859b07420ea48428607073d0e86230882107ba13dc2168609073f18bc454439586420adc0c1433da21611842cd911b20ee0cf402983a906eb42142dc8744867b442c2cd8053250e4a3c14f842d0c1a1a1c304846106be0f7427a862f0961053617185870add02f6290814c812f02f41ea90ab08c2025c387814f061f365457442f5854a02d41d48541247e1d120dcc2cf0c9606e216cc01b0a5a29e43cb428b853e0a7452c419180a641dc3aa8237027e296205ed11b00a64a1c166928f06c211840ea8129178a2024403829f017a0b6416f88050f7a20641458013042e250c336414d9f1e1baa053cbc7014e053417a830f0322326419e84e1017e0dd401c80850eaa03cc096815b0d961c4c25e437586ea409425e43759f862cda0c8c0a7061e00945d6810303210c3e1878373975a41040a7870f220e42aa17ac2f5029b45cc0a64357a69e36520a6cbc7014e11841ab814d25a209da0a6cb9b029a11841ee8277050613dc062933086af2f1c0538b9b029a08ec012904102061ae435d8e950d9602fc3ca90e702b5029e0538bd2868b41dc11b911b0eaa442c0298039209a38a4286802126ea4dfc1d48dff21fd0cf68268afa861f2bec7b18c1a83e70bd4885911b03e6053c38791ef1a9507ce71f8c46814f029c0f9901722e60cf47098ea71c5207f4079834517da196426f830e868b131c5e28659061d0cf65a285df0dfa2cfa0f9c75d026604b480b917307ba00240f98b71161e0cf45be41f3a02e0f740048ea71c522fbc60b80f307a6131c22281f282bf1904a178e3321fd029e3ae8133198a00fc80b917304760d5c0af8005004a177c053834518c5029e002802500ee11841e991610842029a0afc00500ee0f740048d3b1db2053c38791ef02bd0d5e002875d0266405c8b983dd0012367c632931b1c7d0d1607e819189be194c0c887ba86870d848864341843a0494044433d888e131c491433ba4d6408c82a420b84164e92187c5df061d0cd632683ce83bf011c4a781df00d10ca67f48e8085e34dfc0104035826200d2102c0210c1e062a09dc205232504c630080090bfd00d6098813b006a505400481bb116d04ee0988f9d027504c61788be10262426c0988035065217bc19d83350f320ca42f782f1067a2dc467e84e5114e42442778d96867b00141944335865217bc7ce84e50bf90ca660682f1826200d417883350652178c45b433b866a22da19cc0051a6d0cd67048e511c2237f486f42f1826239e4178430f8dba3afc1e28f4707bd0bc61878b3902620ca418782f1176231b428885e320d21af40a78eaf0e1e44ac1f342f186520c3c1788329061e178c0029069029e1c3c85e8f9d1ab90ca65ed830f826200d4a0a85e5116d07b670888b682630cd4098935f17f504c6194813117961e6455485ef061e013492e840882632f2c2f783290f3204c419d804d2216369427a80cd26f60ce45228119233633cc0f68dc2867704c42f78799008e3e746d284f5067204648cd937b1dc21c6451a81ed149e194c6bf84231b1107b699f914520da07b219cc3010cd6293a098c5ef02610c3e00285ef0cd60c3c45c86551af50ca61948335a6be3442194cbd1178e2ba48978bca862350143119338861f179c997430386ba0d5c15342fd874a45c430142fb821e05fa17cc447088a318a17bc00516e50bd60028c0685e714dc2118a3a814f131c05392508003000477242f1800a3382177c3d70e0d0b2e03a888a859300145f942c1800a301213dc053215a2a8c9838e5e84f30c5c0744277800a2cfa136c0051791097e38c92fa84b707842ab425183ea209a127d0ff048f182429542078a6e26120efc9871e1d071e2dc83a8833f00947a1415f800a2dbc1e08cfa8263144c56940f7806a01341d691151e0d03567f68616816719b42988527072100ae10b86e28047008c015826d0cea133c0048e6b1159008e00480d50cea008c26780b2804704c4011800901ed04c606a8675001204c46d280b28263174406a40f781ee477426785c325ce071a07bd12d24ed0356015826c819f31b40988c28805700ac06788b6805700ac004848e80ff14842c8402b8056)) (q (ReplayFast.packedGroup 6 0x34c06d837b03cd03fe0028c01020e036c07f8c132276044c17a40ffa0ee08dc3aa810706f60f7407f8d45043a022406e83cf247e3baa083c00518020b7c06dc26d01b600a419c875520ee08dc1ee837b01b607ac083821903e23bac6ff923f210a183c60d913b0b2e4ccc1e7831d04d212a45d684e1031e2f020f8c1f101b5041e029926100520d0424e810683d7442c81b83b5082a00344418fe71c59036e00280db1b3636747118c4919f1036e00280db0eaa04b40f58f0b1c4603cc6d78cc307aa139c1ec90e483d70b2460a40ff8682351206dd10b206e366c0068fe681a7034c8b9826c81a707cc03180d301fe036c0f88bd281db014c3aa8b89016a2b643d840dba50a036c10c82e11e16044c60a800500520dbc2ae85cf23b6501c38687110a223a549a28f791faa023405a83e71b322a5c63040dba50a0dbc1708277182a3c2c10a80290ad60f742e791db280e1c5438885110e9e3a547bc808f26f602349318231046e04fc06d81eb153606cc338861f195203b427d866b0a7e143a13bc0051a860d146388c6100a61d541f380b5171103fe06981f300c600a41ab80ff27160ce41b98bd281ff00a413b833901fd09de01482770e4503fe1b98c4706e600a408380f901fe32b21b9c36f20522a54615435781a607cc031837304320b8460a802907aa173c8ed94070e22144474a934506ad0dce1b982e1024a3c2a1b9c00502861d5460043579ef2401a170cd47152a335a069c1f300c600a404a80d305c20dcc5548357145248c21b9c06303e6034c17083731e1603cc5e784c7088a47bc38786d108de19645e2437380c607cc06982e1012a018c0148357098e48c48f785190e1e2ecc3688783170d0d5e1b78c1920522a5461a42e1812a00141b78d43068a31c463085cf05c2476a1a2c07508924aa46a340d3812a0dec1b783dd2216492c09e9037076a08e440f800d0ece4564166886701a610543ee40d3800a367463080d325510cf60ee92ea86733c2c13bc0f3020d082e1b783e10e1e1b44223900b0f9907ce03181f304160f7400493468417082c0f9c06304ee07cc5e642df86f60f740f341f383e207cc1b942c99892335a13bc06316862bec0f8c3d523c9078e0028b73152a2cba0e4c053161200ec7b0878120621e847c091f301ab252c14f82a3015e0352031c063178505c677583bd0a5a0724876414588923c82031ca7d00c609b204dc00d1989018e8b98062812f02fc5cd406384da018c5e3875520ee384c8268f631c5207f410c8263285a099413080971c56031404d934917de1fa43f283511909026e04d80bf0bbe1fda04dcc990b9e45040f8886b10f61c3c9ed82df2649025e04b834525a101f60138bb480c7018c16491730289018e136814504ee05140318ae902e20cf41ab807d07a62f3a03ec23b0eb604b402980250b360f7419c84531f0203142b385650bbe0f0498483e303fa1c3c38887171d223a5438d86cd073e2ebc27380bf0f2a3d3401d8b0901360584021804103c647b43b493d500fa08cc1ce88e4873f114c7c085650ab631e458493d509fa41421abc8210bbe0fa4387814f06ad0cf611d875b0286177c5cd8b8701ea36540a78eee8673177c1f1870f029e35dc6ca417187ba45cc1dd8cc5001a1b4c8b9833901ae0e3c208840f1c9e3cac0b8427787ba00245e8420ba2e609da0b8d07d0eba08ec7c0878d0b8d026e00d809b02e10726029844d084e1de41e785610b723e3c6db875b0cbe050c25681c9013e1e4c9bf86c5024245d401e821b0365079e1de928f26e643b414f829d1ef905165e3826d00c62f340a283e508022f441cf8bd303ce0f441ea833d09860e842eb820a8743086c33183a0867b0f741e883df09fa0cf482243df87be4dcc1c584031bfe10163ad82a525690f46208840f20621e847c0851b08ea11ec1e885910522477413884b0873f079c029928f223641dc14f828b080a10242018bd307aa0f7c2eb839e88074dcc700838a88030f9420041e796121e040f382170a4a100c93789dd052510062008afa8813086c331811d0d4d1016029840f013a10b4010838721d9100e01d81eb0f9110062728af70ba60b841f443e5841e2f421efcf61004a3a741f081fd0e1e053c6ca80f31ee21a8c9a641c9889a0722107c44d1f0240c42b0844d00a641dc3aa85b90752072621384ad0f42197c2444145979a0f7c0a281c917a615ac20083dd2286173c8ed82e1192907260a283e5041e33742018ed9029e1c3c87081c887cb15ac9478755053e0f941f38cdd03920f4c98443e7a68617020e4c3c11a1905162b58053089a3e04202803b0eaa05140a182fd03920ea42968509247a00820e4c143161200ec226910b00a6109c256839d26ea0f9c0e491f3070a3f5c3da934502411016885820f19ba100c76c814f0e1e4b0a201c3c1190d100601d8053251e41dc3aa829f07ca0ea429685b90042252c7c043df87be0f742008b1522862d22200d28f053e2d242e787550ad60f942e0874f0e2a4c3a1f2c1bf24ad0f7e2b58053221611347c083e500760f7c64c84e7017e177c1f487110e3610fc20f83a90a5a16e491f850900421d6c15285690286250a1f3c9930c8212221f2d10b07be2cdc64c84e7017e177c8be8fc287bf442c1ef420f804a15ac1ee83d52286173c107901a87bf0f748a18ae4867b) (ReplayFast.packedGroup 6 0x72400c83dd275e090c002819d15e107261ee80190262090c01a815f0012013402380f70062271c8ab80ed076637341528eb6833b006401983dd006a057c00489b304f504c60988bc2820f041c0af418b83160082031c01907ba090c031417180320f74098806282bf0f740988003027b01345e340f781ee312457340f795de0136136801907ba013401a80f680c700d45cd404d803209b403183dd001201341d68dc7240504c6060801880c7001403140cf827a3702031cbc9019e0062020d3751cbd006653e83dd0082018c12181310082018c0f080190bce07b441d413da6e60bf4700916e822b19d43ea4109807e023200cc01904d903fe2dc83ce8033006453e40d58486251411581e103ea2542053cb790fc5024e121894504560784128401997a2014c0b8804100c6090c1ee8009014e04f401c8019230614947b0822327ee28bc0e483a907f2042436a40198082018c12183dd0012057c01c8dc100a6006406a83a918a203fc818840f1f0210b40df8fed012503fe01c8053004243fc0ce8f7101fe141a06ac15f0072014c0e68021022a43fc81880d51f01045601c8dc11ee238046ff80ff822a101200cc0190082018c12181f503c20f74004815f09ee03fc41081ce80330104031824303ea07841ee800908c2057c27b88210032073e06288cd020b02fc5d6401987ba002401c824302be208427b81e100a6176c87489790e2a1a940e783a918a20084082828b054a0a840e58617003205220e7c5db0a66096a0afc03902bd04f60538171027a0f7402080630486002401d827a839314b46db8541036e06d414e862b04420a4a0cec3912002008209ec1070082018c1ea8ae90d5a2eba07fc5db21de324a053c04100c6078488583dd0012029c2f690ef1759029e0b8804100c6029c83b81e10462384c2ed83d503fa3b4a053c1710ef20f7400480530082018c12190770462029c01d81c90a4a3d840e78a2f210a0ea421386d503fa17bc07f8c1507aa4e945a140ff81fe37dc57d40ff95d243a4387814f07aa00948c990431b2a38fc0fe8b9b01e63ddc09e93f9170d029e0b88107041e010403190770462176c0538b4326d2335a053c04100c6176c82b87151d7a1c3c0a783dd0082018c121907704621de40048053033a07640f180ff03fa029c0f383a92372109c05e938f1f1e19843e741e784620024029824303c2029c12e83a90696109c1938e650cc217fc7c640ff8e2a3af4387814f1db203fc12c41e381e60c3a0eccb3b1f42333a0cec7151d7a1c3c0a78243232a2ca40ec819d04b105c60208bc681ff0764573404194fa03fc1ee80410486000a09dc02d21d2503c8c940ff81fe29f2088c02d027503fe13680ff020f0f7414640ff87ba01041bd85db21d21c5435281e11dd614cc2ab40db807a0082069c77902864e2c17f8fd90121010e7f68b8880832f0c031837b07ba034c020804301b640f407f40db80c6034c020804301b600146028b9b000a41349638bb681b72f4485280951db6003494382cd020e331486c81fd0236010c826808f04ca098c1bd83dd076a036c2e78a6113de279449c82dd1765041e021837b07ba45e407fcb9b076a448a021d0a506f60f748b9805320ee1d549bd8fd1046e03fc10e903d0112010c0a480b5184a37fc2dc8b93079d010e83b80430f3503fe8b98bd3246e2f4206dc1070bc61bc438890bd1a95010e2dc8eea8083034c031804101b6052c02183dd06f613ac07f40db80860f74004802906f605c45cd838d03c600141db81111b42134c54e8e9f19fe07f406d411187ba00241c6837b0bae0f8c93f870f03fa053c1bf908b0cc6196c735811105a6224443382e70cea2fb20f1c3dd001205c417b804302e22bdc269833b15e1063e11c907a82e3010c1ee800905be32641ee8009008605c416f83dd06f613f41de90ed20ca1d5438781bf183d05c602183dd06f62b9400481e6808705c4021818f000a0f7400484e7220e0f8474f870f03fa053c1bf908b0cc604045f3418f800a010c5784171889a0f74004804317362b1c4c684ef2496401473e848904723902021c3dd00120dec88581708083018c02080430582063c02d8af6831f0f4c26691b48087010c8b990770462305c60d82ad20c9010e02d8053031e173c83b82310085063e6628b4880872bdc15690bc8083018c002804317a20f74020818f00c6016c8a18afb04764b0495987570eb6018c1bd83dd09ce02fc1de90ed095a23cc1628a1a8083001403180410087010c602404180822f42021c00500b62cfa020c3dd00c6063c029837b00b6450c5a4823b255a1d6c7758b35019a04b429e87570552018c01483810dee1acc37986cb06f60f7427380bf245a0ef40b08043008208cc4e5418f81a6018c0c781e31756016c57241e3827a13bc9259037200a225c11c800d002e00fc9a982a706c2412405c82b70dae2c7a0c7c063000a2e6c80b910b180a016c0f1910b16262a5459341079bca2f0207fc3bd15c1036e052888c81a7018c01483dd000a034c06d800922e6366c07f92551b3d03fe3ae812d000a45cc1ee8009202e050c5cd8ffd18c9036e06981f300c6041c07f80db06f60f7427b8821082a4afa083c3dd00c607cc06980ff01b60254083838d000a0b0410e8fa301e634e40028029098e48c4288820b171d041e1ee81f300c6))) (q (q (ReplayFast.packedGroup 6 0x10c006808508fe11e410084d71915010e021808e89c3184c0fa8bd506d213842728c8b139e255a272c3eb253e010c41444e1879a0fcc2bf895d23ba122225bd00f1c461e943cd9179240213b4226857f03ea12241aa83690c2639fc77a84b712b90b6616c8bc4899b1c6c39844b3a0b21a1c194c34701210b660af82d90ac2157c9b7913b240e044c006808f011a0ca45c480b51fda47fc84283a926260ee21d1cbad14c62e8a194c2d902be481c006808d011e4dbc2b0855f065242141d484ad096e3774856829d1ce218dc258432982be481c006808f05b244ec08991b926261334903800d011e157c9bd936f044a388c1e688af053a0ca41d1857f0b5e309c19190c528310e8e903800d011a003c11283f30b3212b433093e120a50ca62af9207001a22bc14e808d26de089471185831c9239c419142d982be388c1e782d90c12183c196845b09660ca45f583a30a5e268c2c843ff9c9e1642072c05301c90e8e5f683ff0c1e1824711826d1346090c33f81f50c2614bc26484d907d60e8c0e9862f20e913664bd8631040112ce9b79207001a2e2415284d90bee12ca26cd36f099713e41f944b384da22ba194c0c11f4617dc6ee834122964b9216cc3cf09960b642598bea85b30f3c265824309b20b6410e8fe70bee0a4c266800d0b2637fc53c875485b312cc690805305b21d52121cee11e2e429c0238f3304860ca406e804289b30e4c1e784cb0966388c26681f50c2613641f985c909be0da42708cad194e31f46938a9e89c3273c271895889bf0254073845e89b30f3c26584b30726133426c809509e2117a26cc3cf1c46184c0fa84f9095202447c482410536134e31b883c899b0ee48ff44b3a62644ec9038113001a117c04684a909660fbc6ee80e50771132e1e78273178a44ec9038113001a117c1de808c898f150c15644bf849e0f4225ec64121ad12ee03f83ce87030f5c1c044ab84da412a24dd1dd237e3f32000c4450002425a24bc627221d081622c814302263bf41e741bb935e26b421a88de82e302c4102842e801306ec00485eb0bba05c2247c89f08db225421a87f88803410435d86cb080107460e8857317b911ae2118ff31f090cbe1f58a1884873b840238f1700620594197806883a32a240af859b04863ccc023937b048207448b6829d1a6e14dc31b88b486ab0d541e74469806e3fd2233c24f0c82265a0d5c55d0b9606aa1aac35508ca12e222bd155051e0acc13f43cb8c1a115c23283cb0971119622b8645079d11463078569065910fe70e843e8897111c7aa8f14888329ac9358b1c884b1574212404d809a169221fc51314bd10a6320935c884f395c3b843a5977a374460143a387460e92212c5cd15b510869358d5c883b15742e5920a881340c493d44059c324bfa13ec82904fa2f52201c4490581100626e8f4a86130c2417f81228223044402f43ed80a6442c83b87550e4a06fc9f943e981c20d3209bc13704ed0bde03b894905ee30721f3c75308c90f96331847b1ec2089a003c26d0abe16fc003863c87c747746fe90fe809706fc1ff842d1b6a0a7c151804a87c34bdc3b783ce87bf31949bb8d9a87bb182499c439d8df20e721ecc8ab237e22a21eac6a50bd615621e9c65309b611aa1e8d16914490a1614286fa878f419c5c142ef85de1eda1e1d31d17410f063a0838d097214741fc8fcc877b157c25483ce877717dc940407f87f601fa1dbc55f079e3c5c23c8272835306a41e743b58b2216fc34182ad0542393a03fd11100fe105a1d9c4f904e50eb632987be8743203c1f58814873f0ee4894439da1f22f221ccc5b124010e560ac93c903b10e36276844d1e7246320f6d39703d90e06211830e86ff505427489048033177400c40b38c8202ca1b9c6530ff50d5e1278a64868b468c87f433b89da1e6c1d7916d0b5a0fb219cca2f1fc90c3e1cc86ff0e3a10fa17ed15b241a0ec42c583f085ef01dc081894885eb49ac6cd40f78756446407b838e85df116c22e914d208d0b9e7c582970c5643fa170c7f705bf1fac1f587f085bb05d450841198232428a169c675099e041a0efc31303bd0b261ae8394816700ec05942c186e20bba011c49300450ab61e690a880fb00a403e4293853a4a4a146c45b22250a2e6e2800884ef375c0044273a30a0022136c5f10011097620893d484b715745a4425180761da204cc3fd0131093e3208664846f47746fe89268467136c26a422384e612c2110c4f907dd07ee29b81fa80f7174433a807b116d083e2ae820e842b29dc5b78db316f9083e32983c6841719d43fe4111817e04420f9c0bf15a107c60ee883883db429478041eb89d211020f3c7871421078e4e6895304aa2722013c29112290066013801883b313b4a1241cf8ba222da0e6c5d1133d072691284831c5100160028be8833b00146064171800a35920afc005179504f60028c6a827700146964131800a3502088c005150d041e1488a5481ef28bc50340ed80724fb47144063800a2f6a02fc005174901362898748806b0014579401983ba145402f86b10ab1001608383d50262176c09e8005005a018c00c83c317990066098813d000a057c088813b0cc62f12002c13d000a00641ee93af15d10016002813102e20f7400c8243006a057c004804d01ee00c41948f1709ee499444283b3049e03b2002c131027a) (ReplayFast.packedGroup 6 0x1f92091c0e71f69029e073814302462de40d683a1014e0e0c0c68a7c874303140c6c1e90319029e0738143014d0cde0f08b16835b114403b80e7035a050c091833708b229f219bc0e700ee050c09181ad066e030408184dd10160ec45eb85eb0741116608180e700b202fc7da41ad8286039c19b8bf703d203140d68a7c866f01dc073837b082a0cdc53e8fe91c8e048c22c81d1182a154c7d48c1288b3102c4064337866e11460738b9a866f039c02c80c5028606b605f80771c8e1f8a0a1c0b1060a4ae2058d10908a211640a183cf0f3e16c425d80b11f7e03c41858337200a10bc30481ac8ab340142174451828602421cfc78b16290c2e1858f6a860b057c9308143012208ec182929f23fe050c22c801501e2013c02983cf066a0cec21785ba860b050c048823b24c2013c0068459002a0ffc7df80f100a60f3c19a81b90b761a041858305085e39f430484511ec20e443178da914210cee3068450826b15645e7833b026a1e6c1bd839e8acf17d41f9433b81ce017a09ac33b026915662ac8c108ab7086476f455981ce2e9a2a9c26d07e60ef477045478f66164219ec33d244d0ebe1d78a7c838313cc0628f2f038105fe267867502fd14fe1a88f3e87834804276844d0781002e0058f3c8a7b18f4508453b9296122a299c0cd0afa1e141e742498492258a013ce09004d05fe768811d06be38240bf90d314a914c6012852fa4d63c6c39342fb82660bea263c445098d14b633a89008a5718144cb42a389da0a8a291c4ed1f9a0c7c11a451d87564e1a285c5f50a164b9228cc2930bea08ec1f980911b7a12bc97a450f949246fc5234055936e46fc02a450b87e60e9c149823b198a02440068f2f1b7a393c1c843978cea0f6c029875520ee04b411883970e96109216ac33505a9112e03a844a8a13480427685f50545141e9a9827e8a07158c1e745018ba24f3227fc02b09023d8227dc1bf01c913de33a85d106a2283c13189c2817b00443969031017913d694f83f089e319046f1447d8cea11f2277c7a925710cfe0dc8141067e0242214c4290f6513ae044848502f90106856804101c913966ee829309c9139e0ee81e118f5139602983a70eaa12b425483a9247e4d02270c1dd03c233821c6c3ab054711341aa83cb08a210bc1c682a30d010b2608e82c881cf039c0af44df83c21ba2206c2bb278a05f20dac40d03690cde19b83050371135e2c580cc898f131484c427b806e413413d44c1879a42540998015012203c419f936489770f342dd84650981028e029875521da4dec05a80a285ff19d426182fe87cb1eac2af828b04da0814003827707ca164225bc36d0d85129633882fc817b02f41c84497879a497c03f4411899e127a207d1e709110626208840f092e1e840c49380894719d417f449f8cea17241f4449184da1b4c8ef84c6873f48042d89077073d121e33a83e8854b0a9402788ae88fb14dc525446b9f463f9c0b48ef0880b133c2d343ff828e4a421cbc4a3094a110c20f81c726810bfe1ed84230a6e0e5c38086ff0e9e1ccc24f84a5078a04b481985aa8487099410c824285d3050c17f938b05d202421abc6530bba18bc1ab43298d02051c19443e9915a22441f588ba86cb08cc4ae84d5099e07846b4430d802e502c1b281f905620c347dd40f784a203da067c3ab00a600ec067887884fb29c45f78b5f16b63a0c5ac423d80b20312102c15f00723d8c06982d71c460214709823d21fe09f404a8fd1040a0b9c1ff84cb05ae16047c0836907d109f611e90ff1c2600e404280d305ae09f42c08f8108fa0fec1b684df024909f601c80851c2608f487f83ff1c46034c16b82e707c20fcc241827c87ff161c2c684870975062600b8189115d0bf61eb846a847b388c06982d705ce384c2c28f810b160fcc01c808508f2163c11e83e104fb04940ba834c847b384c2c28f81007202142c583f308f2025410284f881a7080401c92070402001417e80d281b33fb40458b8901b222ba069c201000a384c01c80851c463d8c0fa8613047a034c5f6827d04da16042c58f8121fe308c23e91dd07d635f4262897a84fb034c0028e23040200e47b1861303ea02141f98e8704fa0f8c0bd83b7868e18f2069c0051c46080401c8f630c2607d404280d301ce0da41db8243a402049211ec0051c4608047b1861303ea2f542cd85d904862fb43bc80e706d20f8c1db823d273609f21dbc3e30ef2384c2c0858d0b163e0461183eb12ba4e7416cc4b50121090e1008f6317aa17642cd8e230c2607d470984930cea0a444c5858b21fe47744c74201840218142b182d90ef20ffc5f68e230c820f3c32383b70b2e164410e826d048607d43098d290cea18bc4c743b7876e08021ffc563044a19742cb83b79c46491a16cc2010c16181430687a084030b64100900f0009080616c900f1fa2080410e80c105163e8c2fb903d1bba0a4c7f3932b090a00342cc808d171237fc05a8c2525c9080616c900f1fa208040188047076e1e644d9804284030b648078e23096e080476d90791de64364279811b001a09b40fa90590b1a023c45786130922101414e8e2f12b90ab62af87ab0da60ab43d983fe84030b648078369096e2f5471181f50c2608042af826d0f5609cc15688290f6616f49f18a108403388c16c900f0c2607d41b484b717da3f4425984e1079e)) (q (ReplayFast.packedGroup 6 0x340a0830509f213d41c88083002a02f422e90d723ba05441af853c817b03c419a93648117020c00d808d002a022c6fe83f302820c1434283cf0022117427c80bd01d2043c0ba81e6817b0c1400d808d07e6020c00a808b002213e41e78dfd028205441af80bd0c0e093c29e40bd860a006c04683f301060054045801109f20f3c0a0815106be116c6fe84f10a79022e1e68505242a03c200dc141027e006c04580e3002202f46fe8293247e4d4c0ae40ef922223542a6890e817b004418280830526030449390350179038e09980e28117006c099813f01060304062808b01c600441f8810101dd05760f2883c81df004404180ef0a5618ba080c00d253e468c1c840ef83da020c0478fd504c2098c11782c706364822071c3050995022e0608133027e0c14149923b0116132c1498141060a1a14041801107e648fc7ea852b0c5e038c1ad817a81c70044295862f234610a450882bb1239006e099830507e613e4241801b002a40ec19f8293060a04cc09f83f309f212048ee81410d0a0574153401b81820a4c1828133027e38dc08083f309f200441f883870106006c07191a722e9006e09f8141010603041498305026638dc08083f309f23f54047845309060fc41c383850902477434280ef0036064404282930a7a32a4a05826310a6274c9df4191a3ba05761ad8a10820302f427c841b07ea150408083b8817b0044972923f2519020e14980c1051617dc6ee91ff060a09e409980bd010613e400883bb2436158491f86c5070a4b94080d29f075102f622e8502810709e409985f70516020c05e8217014a073c64c40bd817a0a2c182827902660a4c6ee84f9002248fc04181ed1746014c1d3830505160ea46288190817b0a2c2fb830504f204cc1498ddd09f2004491f8083052232541c983a2810737741828279026613e409684c30bee0a2c0608a7d01060e9c27f80bd004a05748ce8101074a3aac5f340bd84f20c1404183a70e32377409984f90bee13fc06080c505260a2c008923f03da0a442618a7d017e0a5452d8b5b16de2dcc05e84f713ed0a560228294855f108c29642958a020e045bf415d94fa05749a68cec82bb18a453e4083818209e40998ddd060a13e4062814105260a2c008923f08a607b419f813f025a47fc26185f714fa4b9494f83a918a21e5c7d880f30322085c9a9859904fe0d2c0ae80bf010635e403d8bec8107020c3fa854d0fc905760148511017e0af40ae41918182064406d4279860a47fc6ee85f701821d540468015001a09e419f80f10772114c27c84971fc60e4213cc08d009e05042fb8293052a09e410982a6852b1d542fb80c125ca102490d42798bee086c6ee82790b2a158c26084f884f317dc0468ddd0182086c00a829304f209fc850829484f30c1c13c4295957a13e20a0c23902820242133c0251bd10956276920104aa40141ff8293060a039c226879b0a12126c1aa852b0a3a41dc15383951c7a09ac13481211f9a0c741634255a00a0ffc149904d018e126c276879b2402429428481df0a5641dc153829704d60b1a121c52503e9058e0b193f0809b03041218d0719f20134684424394fa351c7928d3683bf0fcc134826f22ba023a0b8c08527f602220b1c0e702c505ae65b805b1995058e1748418828f024413082c6818f025c02380a701ce445c018900502863c5c0929187018226cc369817122b60c7c0ef82af03d2105402380c700d2384424740c7818e0b1444f841502d6048e8b484331129025e22880e70286029c53e801f012202340068087010a04941218097230e089418980c503ea051c6098be109ba048a0a3c0a7003e039c0a1808d001a021c042812514fa025c18f80c506e62f32091c2df04a9007e53e80e7012e029c0b1801f052a38a420a80e7018a099a00fc143014e058c042800d011e022414a84a9079e048c9f880e7018a401400f834104c2098c6628fd50a560a5c31782c6803f051c073836904520ef42c08f3704aa007a14ac0a702c60214006808f1c52048c9f8808901ce050c1f983ef09ae099414a83b90632160413984fb079d0c6624c8415018a12741d0851311f50a56053816327e238a41f983ef08b20224042800d011e099426b841501ce031489d83b111f223242a988fa82c7039c06280a7200a050c09282d7230e034c14a92d10a3a384c18c831302c607d419c90ff048e10bc1f188fc882f10cc465433987e6401473e8339096a1d0447f43398972115420b861d058e3f5c36985fa82c7050c0738125014e0a547098313063e147416b80d3230e401425784a9079e12ec51783390da6150c0b18ebb0116308c1f585c4897748941f583e314210a560a180e7024a031420a84bb04cf1fb405384a9079e0b5c069814701ce0314802814304ce0a5410c82d5010e003466284671faa0d6c13f832307d60ae447a429581ce12b420a80c50d360a5473882bf08da1fba14ac25507d61faa12ac7f70fd209543f24267814e461c0fa80a705ae034c8c3814301ce086416a8087001a023c662826708ce14ac14a832289771054053814301ce049416b80d3230e031406683b111f212ec47d455398fe137455544bb85ae034c8c380e709d231fa22cc1f5253e49b21d8c14701ce03143fc80a7230e050c0738e171ca20e8410c91bf05aa0c8a1d0c0c514fa1a6c0fa818d83c2) (q (ReplayFast.packedGroup 6 0x13b424d80c114fa07c458d80bf09d2031448241f18ad6026c0af879b0bea44a406083b90a560ffc11984ed089a0d5420f8293200a0a9c2d7849b01022c5453e802909da02fc274843d09aa101c32081590cce0c74971412f8102029c0af409b8102057c053815f0bea020400d825b014604bc04d83d706e2020400d80c114fa10745888b2708962dea097c5f50526006c029875520ee4dec5c4826924820dd461240a382be17d400d80c114fa2c345bf8b7700ea111c3298f53087e2dbc1d38b6681372c1c58e8b6d16e604bc07c855d07b637d43908f0c81072ccc59b841d165d02062b5815f0526006c060904d0106026c2fa817102f208641f780a303a609c406392d1014204942998269001a02040fb808f26f641d413582d503e109c62fa801b07de028c0e98179209a0a4c06084ed039209a406681f70c6e41d210cd04d013605e40b885f50ad6006c15e821904e22ecc1f0812505b60b741a642bd82f205c42fa904d0036021c006808f26f609ac16a82bd1766049416d817d05bb0a3c8d08fcd04d10b6e320847f0cce14ac1e742bd8036021c006937b011e384c14980c1214a031c1ba8269248907c68628dcf0645026e1f980ed209a026c5d990a509f103b690080c681370fcc27c856b05ae03041f980c5209a29f432a8c7901da1214214809b010903b616b80bf06a223bc1988367057e245a041c15f01da020a050c01b0ab6021a041c3f3209a15ac0509201010607c4714847909060d141e741f1a402030453e81dd0a2a41342b5829300364b9406687550bba09a40fb89808143030453e81dd0a2a0314826856b0526006c06392d1019a2e6c05f801b0182242c46785cb03ee09a43ae88c30142352a076c15f209a0a4c00d80c114fa05e407680c725a209a429981f703e103b685285f5018229f45e98bc51b6608345e4932701da2f1a12ac0c504a909a614f8fc484cf157402986750b9a1012078c6870c8a18e2075c0f1061603aa119c26b20ed08565118a250d12289a107d3b702b5006e00d815e83db030453e81b100b62dec7418b6c82bb05745b341b19afe362420e8d8c82f30234048800d04ca021a0b5c0c114fa016c0ab415d96c210745b54157887e2d220aac2930bea45cc11d80911b7a150c3058565242105466d8926b1b3d050610a8b7e8203050408088d10a9e24220a0c90d11a6152c48541018a92153446740e9a6aa28aa070c4c5088a099a05ec16b198d006e182801b047602440998083a2e601362fa80c10a16132a00dc08b0526006c0a082a7060a055c12f81010d0a020c0608a7d01c2133c0aa815d012a04cc1b0809104ca05e41f5804d157a19ac19f94191ca24774052817d277e26944d3843511ad01360a080c114fa020c1828685003604040ab825f01c205540ae8133212a0054267836102f202f422e844307d6024413282690462005c00680951c120adc0b981b101d2054494b865121ae035c03e89a91a9a4494026417982660bec0c0866b1c1213520aec4cf09f2326433a8e270172133c33a9317055e05743e187c5086a083c65c4155899e030453e814b017e13e413c8e270cea36741198da281c30a4c0ab854502020c1404180c114fa038427c81ed017e13a40bc84e9018229f405f82930a8a055415e853718310af62748d9f0467194c1ec41799b3236b429b815582aa240a070c3050202350c00d81330122099484a801506c20c1408081410d0a020c11983eb017a0af40bc8abd01c219ac5f683ad13e626ac16d89e6857b05040999095002a006c05e845d07d6024413282690526055c2a281011c120adc0b980e902a24a5c7399074846704cc17d81810cd6382411941ed89f2330465d8cc71992194c26d81e58a6e143a0abc101060a022c04180c122360e9c83b8157085a07920abc6090c1a183c2b4815683cb13e402983a9210a24bc307841b018a26620e7c053206a0ea2080c01b0526004491f81ed24be050418286850106030408083a7039e0792157c67508460cbc98c41cfa4be079c0e74295818a23da117cb6f042a14dc1178b3283cf133c2748ba8839f29f492f81e7020a073a13cc0450701079e53e83a724be127c0f38cbb1b6614dc641822f846e28841f58a4683cf29f492f822e83cb030453e90fd03ca00940f341e596fa2e042518b708203006c1498011247e07b492f8141060a1a1404180c114fa040487e8bfb0052079c5be8b810cea128c0f28b7083cf43f4149923f018229f40f38db1199602fc9e882df04f2368a0f3d0fd052648fc0608a7d03ce331c05f852f05be367c13cce0922d24dca0f3d0fd093d07969b9852b07d618bc083410183ca133c0f6925f0b92020c0608a7d03ce0404117c0bf039d079e267848683cb07b492f830515ee030453e805b196602fc27481cf818a0b7a0b5cb2300b632ca09fc0c114fa04fc014816b032204044508cbc832302fc0c88b71055e2e020c8c0bf27a2082c6d1416b998e367c6d880bf0ffa1c9c3fb86a90b3e26f20aec6752632241c05f8cbc827f32d46c78d8327a22da2087c4150cd638b44fa410182d62c9a071c0950995022e027813f0119006e060801b0eaa023400a800d07e6022c0718e3b25ca120c1c840e38116006c04683f3001a00540a083050d0a020c27c84f50722477405e845d21ae038c16e80e881c7006c04683f30116) (ReplayFast.packedGroup 6 0x20404e80a3023202b41b080750522043a056cf5f014702740af802700ea006c06080c525a2028420a800d011a2e2413480b509f218dc47e409d82be009c04080671836019c013815f27fa020403a90a5182e03040628a7d2692006c1f08bef052243f433a890711d610a464b891906a20b9447888e7066237aa03ac0810182039c12a80c6804f019c57c815f004e4cac053402782be47fc6ee85f70526006c0608a7d00ea13cc04183b909fe009c5bf8b6f166607cc59140278036057c14985f71bba01d42798083098607c4251815f1bba01d4279801b052617dc04181f1018229f458e80bf004d020e029875520ee2e2403e80b51849009e14886750ba2009c9f54075810601d457d408382be37742fb82930036014c3aa907723be4dec03e83a9016a31449208b8906c2020c10b85068107006c14980c10a1a036a03ac2930a8a2bc400d80c114fa01d45bb93b3161501d612f815f1bba130c2fb801b018229f4580804500ea111c5a2840305fa16741794081a09a006c2fb8ddd040a08047d18fe7043a03b423582d7001a04941f08457011a43dc275407d9bfe48fc2a3837480cf02040af80c101ce05540338293074e151403e818f0d0a3d741b0808309e6006c53e809d161a2dbc5bf93d716ed02760af808100ce028c06080e702aa0a4c1d3854500fa063c3428f5d06c2020c279801b14fa02745b98b1105962dea051c15f0102019c03e815504b502760af808100ce177406080e702aa0a4c1d3854500fa063c3428f5d06c2020c27984c314fa15741ed8675083a09c45b686530d3a1d843e687df237e1f6a041c3f3074e15ac53e808316de2dfc0a0822f0a6e06ac5998693046e2822041c25f099e22b433a8b73084627ec51b868d237e22aa03ec18f0526413408c8e291c260f8c173808304ca098413183f302e601f2041c18f052602440b3816902ca077c03ec2c71eb9019e0af8081031e15ac056806727fa05c40bc81690272088c1f7406780ce08c40af808102aa030453e8083013a01f43298655014610943a386ef1bde2d6408e8b6481472d7c08e8b7a80fb020c040807d251e019c0af815504b608c40c780ad0b92030453e8157025e057457d409d8106020403e928f00ce057c0aa825b0462063c05685c9018229f404e80a302ae05748908b6a82bb030453e843f084a3fec3a3877b2689055e70f857716d61cec385842481470274040807d251e057c0c780ad00ce099413580e70ad60554342801b018229f416680a305c60ae415b818309e604bc33589a0825f15ac0ab87e081472d6421f8b5e813b02040c780ad00fa1d5409c928f00a6019c132826b0526194432a8b3b0036030494b8327050e46e401e809c8107020403e928f02be063c056806704ca0554073801b018229f409780a30caa13cc5f682d5059101f6033815f0102055412d823101ce030453e815d06de37bc37a86ed0e9e08645b785a516fd019e0af8081031e02b42b5815501ce0a4c0608a7d011e41dc006804f031601f4033826f010e05740f69353278a03340419389041a09f40d8811d03b6194c0b541b183060cac1f584f306220a2450a407d8102063c1498a0480cf057c047804f012241dc04080e7031e055405685c90036030453e827503fa07b482693fd023205c403e8529037a03cc0d885131cea351c0338d4a836315ac0608a7d06022fe445584c9036107b683b80c114fa057c040815501ce05749938b4883b7057c040815501ce07b20c5c15f0122023c04080e7031e055405686850526030453e816d02ca05c47ae82c5253e224450d84cf0d1604ba056c56b0102057c1f99079015a062c08c866b082a006c073815506c20b549dd89f50a7a39441a681da84470554073801b01824a7c1dc808f07da0dd40e783ce8317057c0409079015a0d841f9856b02aa039c9dd801b057a088c304860f07ba15a41e7943103150af683c8e0d0c82062a111d07901ce117c1e7852b08ce104c0c5c28913e902b60568080813b1834305809d0315055683e85f501ce05541f9412f96ce10fc5bf409ba2e61462040c08105ba04ba040c2dd057a026c040815f0036030453e8b77161a2c8c07c8075088e40245b391df16de088c7a98b7e85bb0af40af809b2402020457b42bd813602040af82930036124c15e805323be45cc3aa8b8904d202d48768c251bfe1504303863507e6130c16e8e0f16d50b760608396857b020459f8081162a030453e80450942020400d8ae2852b006c3bf808e84e3006c0608a7d160e06ac58841f1964e13440f842238526006c11d8cc50122013c9c841f18036030453e8b11164e4af45b9409b82be17d404d822303e20a44040801b018229f41388b11164e4f3c5b9427194fa19d420e8b1d099e02fc71383eb0529026e0af809b052617d40f8801b00a62e243aa826926f64904612923f079e43b41f5863720ee37b411982230522133c26a847b11f9088e0f8815f01020a4c00d80c114fa2c8c11180530eaa41dc9bd82691bda18dc92080bf09d23a148764223810207c40af85f516fe157459185c90ad6006c0608a7d03a605045b78b331d0614dc6e48b67046208dc04880cb017e243a10cc01b018229f410c8b07083a2c4210cc6e1152e2dca0f8c15f013613b41ff844d093616bc111815f013613b489485f50ad60e340af80810136))))) (q (q (q (ReplayFast.packedGroup 6 0xe9c12f801d00ee01cc00d867500ba02dc60082f91e1a169c3948721001a3abc7ee8df30faa1444a0d405d8cea0abc155404f804e002c1d38155003e01341f982930a8a039c027805b09b6194c0f28c0280b7039c608404f85221042026c00b02aa2f4a013c00b02aa2f4c00f855d001641e42e483a7004e013400e80c114fa0094108804f0caa3b12027c01d00360172026c027001613cc1d3815501ce34e40bf8d20804f006c005818f05aa41e42e484f301ce0e9c12f829302aa151400e801f00e6030453e926b1ea606ac29b86fb0e02110c74886a5079e14ac317802724ce01344cf855713da2fb428881d701a2047444d404d80363112013c423092a28ca005c00b074e007401385090359009e00f804f004e002c026801b00b618dca0a829f001a2e2202dc01d074e1574148801b17060a4c2a28073018229f402d807108063252038c3a705a632ea02dc05b1976172c33a8a6700cf0fac513405b927614dc1f58a20809f009c005804d1931009e005804d074e009c69e801d018229f4012804f01ea3f2a026c3a701360132027c0c114fa007400d93d1188e026c62240278016009c0608a7d0a620072013c3a7003630fc0608a7d017e007401280f500f21ae435d8e950d961e5401f808d025a013a005c01d003e006c005802705ee016c033801b003a0bdc0608a7d004a32c47e58d7e80cf00740608a7d00ce41046464067818229f400e802500361ad435c86bb0df23a546f38067263e3c547f883bf0dce3152033c01d00360f1a02dc01b003a002c00f802705ee1d540968c8d003a030453e802500f21aec36580bf009f13a40ad402780b60072005c01f003a016c00e801b018229f40058b83017e013c62d93d118aa45cc3aa8c5f0522032c105400b803e009c0968755012208ec28480671966002c65b4067803a030453e802501ea01e41408074809f03040334027803e0304013804f00cf11341ff9201225213b424d85af077208cc258404f803a030453e802500ee476405e40278016009c26184d10ace32da013c449018229f400e80251246009c07a80bf229d009e6579173196d002e224801d00e6030453e855d0806002c1338cae8017030453e801d004a002a00fc01f033a0e9c0138bfa803f0674060804f047601342fa80912402007a027c29300e2009c0608a7d009e039c6cf8d8f1b6215140a887010a6e1744352855703ba342c11b88b4809f013c0608a7d003a009404086b50d721be474a809d01ea019c2008795025a0422040c04f018229f400e80250102464404e406780e2030453e80670a120542050c4ed089a0d5204ec0c114fa332c9358cbc81031c0c3598c9700e2030453e801d004a006c39383df0a12367a038c49300e20674026c155009901c660d8c05009e11240608fbd14f9013e00e801b018229f409e8c650526013c12f8c7327a22e0c0c781550d0a31dc2a282af14c5013e00d813d18ca030453e801d004a039c28c8b830a5e31da013c01b010201c40ce8293013a009c6378c7701423194051804f18e5028e00e801b018229f424984cf0cea108c9e8825f052228e42798b828143009c00d819d00e2027463b8293018229f4029928f20ee1d540519007170646f46f68675017e1ff2013c0270146009c0298071251e401c87e8c97003a03040508a7c814701c40ce928f20ee0274029937b05261d5492083a9210a181c31a8ded200e030453e8f45198d009e1498071004e013e802922e804f06741498071014608e4153804f011a04b40558f5d04be02741bd80c10c6e1a141dc80268147067412f8071013a0a4c1bd801b0182023c048812d1d6a032c14a8637253e009e85f84c30146009c66340a380e2067404e801d00ee030453e84491246064465e409d852608ec0aa917301223f5c0264071833a020400e801b018229f404e8071198631bc43b90f1017e13a410786b9025a3a543aa90cd1b3501c604e8071053603041bd801d00ee006c90082690c7a4bec3aa80910476031409f40a1817e396204ec071010241e46094071813a039c03884cf182d01c604e85f50536039c34280a101020dec60985f50536039c3428361003a006c2798f1f253e023c13282d500aa0b240388bef014a03ec26a82db10e5028607385f50102006c6378c7718e613cc9f7409d8b92030453e801b013a2e0c05f84e905c20b148b5409d818229f400e8c9701ea0cf47d3809d19b614449a28bee813b00740608a7d192e43c405f84e90a7d020600d801d0e6e020400d8b968103007407e80e7182e030453e801d004a131a013c01b018229f4639815123f6009a005c0f5001501d600e80c114fa009400d8c551b0236142ae800a80cf0bd46d74027a1e20076013815f003a3314006815522e6030428580a0804f009c0af801d047602440968cc5007e0a2c0aa917300ce0a4c00d8b0f16e22c947eb814516f9009e0af801d198a003411d809102aa17d400d826924020284053401d80ce057c00d802701020274051818f02320b545f7866b015a0a7c1b0801d01da01d415b856f02e605940bc83f281db0204149801b074e0fb411183cf247e4dca03ac0a3015a0d840af802702324134060807503be0fbc1dc83e305ce0b1a03ac0ad0146009c076807502e205a40bc40ed86c204648268e291c260f8c1738169028d01d60af802700ce) (ReplayFast.packedGroup 6 0x48e414d82411051017685c854500a2023a009c3ef002e0eac906805d0102004c0058a7d03c207d441b8841107a1a4c3458e17237e257a040c01707de0eac02e80130139017614883cb0651004e005808307de005c1f983ab03a6249c0c481af0076483402e8081013201fc009805109620cc4186407f801601fa02ec00b010606bc01d920d2802013402e830d096102761f98083040a0fbc1d58017241a028c04e40a583f649aa051c00b14fa0f9c0ee84e119d614c402780e70522097c1578378813b002c1f7920d03ea0eac53e809d04be039c14191d4813b002c90681f5002e02748ee883c813b002c0fa8391001a22bc14e86371c09024e04988cc813710e421b89688127105c46440838016005c2fd83f28103002c0db8fbb030a22ba03fc823056222ba038c00b05490176005804d002e22ba026c051038a023a00bc00b241a017400b804d20fa1b4c31e80711c2207e415d84b080e3002c00b804d04e601c403f803b124e287404082571e9e08b479382b31eee42548f9818304ba04a2040c07f0076013400b8237124e0fcc139907d00ba2874143835d036e3eec17d8ec7030e023404782d502ca09742d8832507ba06a203fc00b002e09cc0388945009a005c038920d04e601fc005827320fa29f47288e091c2e46fc0c0813305aa024c11589c480ff002c115885280fb002c14e82a106d501ee2a883b7012101e600584b109b20cc48c0404d8016017400b83a704e601c49068a7d018a01e403d82370c6e46fc14d863d04562514026407ba41a29f400b807104e60e9c03c80c50ff101e6005828326920e0c3b186b91d2a01e43a180bf174501c60058e29002e384c038919f21fe0fcc8ee8195096101c671490ff002e0fcc8ee819500ba043471593f70d861b040b384b0802f002c02e8017040a308c87f8e2907d6120c0388e791d4e05d483e8237016614f2038c05d00e2005a03cc00b03c20a0a038ce2921fe120c27c4017802e017403c817520fa05a431e808d001a0e3c1c883eb23ba01c425e8a1080f3002c00b920d00f6120c23c8485124e0e2c3d5822b07d607d403c407b80ba13e203cc00b128a031453e80790ae2137c4624079801629f414193490bc2035200bc05d002e0fac1c7838b001a023c2d883cf08ea0db427c90950d85005e005805d002e249c89a839104be00349bd863d00f207041f2822b128a01ec303862f037501ee9e9930d237e06ea03cc00b26f618f4046825f09f242540b7816d05aa01d49e9855f0456251440081d50376431419040758aca1d1200bc0170c1609741b6401780ba005c79784f8802f01c425e805d241a13cc1f8907d23be28bc1c391dd0c7a4f4c2608075001641f416a86d3143a0a7c00b822d050e0c0c1924017801606d400b808d02de14f203ac00b0456251442940718f56157c23a807e80bb017427680c680bb039c906805d124e43fc06280a7001602c407381591f9a1e9409091bf063e251411a405d9e82031a02dce4d011d013e00584e6809b2364471868b11c100ae005822a803b002c575401b8eca2c72005c04f003a00ac00d804d1706002c14580c114fa325464793b3193100ae0af8293001617dc6ee828b0036020a00ec02b00b6057c00585f720f20a4c14580c10a8a00741b0835f1c2e07dc03a401d831e0a4c7ae802b00b6057c149800b0516151400d818f05aa17dc0388e11056a007410d8321064603cc328805d00f2306449d8c0280f3057c0058ddd0986030453e844508de0e74390405d8056016c0af800b0bee41e46ee828b1822300417f8c14803b01e40af801b0016063c16a85f720f200ac00e8077018229f4094934d03aa01740a6865117da03845f5407982be002c2fb9079003607fc02ec15f001617dc02e40718056016c005815f05260a2c2a285f720f22bf403893e300eb002c0af85f7003a01dc00d812903aa0d62038c02b00b6002c0af801b031e0b542fb90791bba0a2c00e8077025207540388e51029a2fb45f382ff17e101c60af800b0bee09fc2c3805d831e14f202dc15f0526002c00d85f720f214346ee828b003a01dc0608053074e41dc03e83a918a2036a015c15f0526002c2fb8ddd0516006c10b802b01060d0c947402b8016057c2fb91ff1bba03041dc8f61005613fc3208f1d02be002c6ee85f709fe085c725829304263d7427c404f8016057c99580c6809b052c0af8293001617dc8ff8ddd0516006c060804f06f60132027c0c114fa00740a5815f0526002c2fb8ddd0516009400d804f2656020c02d93d10a5e352a02dc00b02be17dc1458d3900f634f2027c04f018229f400e800b02be0a2c0128d2f1a8e0e9c2978d36809f030453e801d0296009400d8b8b2082100435c812d1d2a47ac046404d877213940414027a1da4dcc83b8755037e03fa00fc0e70261002e0af801f003a006c06082930016039c0c781550bf2009c7ae829f009a013c02d8443088a316478f83cf247e073c1dc405b803600742fc8c5f0aba013403980c114fa0b041338c54809f007c0058155004e013400e85f900e6030453e844917fa1574201826717e50136073801d0bf22fe2013c04f004e002c0aa80e70522007c0268293031e3d7414f83a701ce00740608a7d004a01cc00d855d0b9a017402d914717da300c7a98db30e7e111c1189357186901762e6855d0986)) (q (ReplayFast.packedGroup 6 0x2c009804f070a006c07383a704be07a401c8e130dca081453e8067002e07840058be080cf013c00d80391c563a9c714820501ce0fac0ba83e300f619ac508404f8016006c01c8e2b012a38a410280e707de0fc49128169096e1b042fd4039815a002c00d80e703d229f403980130072013c5aa80670a3612443d5404f8016004c0f48a7d00e600e4027801b01ce0eac12f838500f2090c29085eb002e0fac0534079802607a453e80730072013c1d5801b01ce14445b88b7d21f20f54380404f801629f41f3852503c22d5201cc0131bfa177401c83eb116d00e600d80131bfa0eac073825f070a02c41f9401b83d229f403980130a2200e41d5801b07e617240498081163a013c59390630881013e04d804f0026006c1f981e914fa01cc049803907560f2c70a84550a4a2c94040852701321d0411b824f1642136c03c409b80720eac0f48a7d00e6024c040801b0026013c292838504be005c04d80a48127006c009804f00720e141d5809304be02ea05ec1e9018902ee0f482372201024e00580131c26013c714801b07e6149428f852700720eac1e5861108aa0cec3a08237233e12c200dc1e9012600e41f5801b0016013c0f48a7d00e600e41d580130a4a097c8b38527070a026c05280bb017a328c2ea8cca817b002c05d85e10b96329205dc00b014e07846508c9d05e63292053c96f12ea10d44698e071311026e00581fd1c260e7c592401b801600e41d5825f07d6004c0278525070a07a453e807301362c5c0408b25003617844ba839f0149026e0058013009e384c8c38e2900720eac3698e4f04be0fac2938385071201ec2e285bf047e026c2429415233e14f204dc125051a3caa027c00b002600e41c283ab03d229f402781f5014e081412380b3002e026c84e84f88137002c01c8013070a07a453e804f03ea0eac0538205048e02cc00b809389da025a00bce050c36381c049809b002e25aa059c55904bd029e00581e903ea29f4027801300720e141d5807316262c7405380b307d609b46fe8b2712e239dc56840b38016029c0f48a7d00720eac0398b1d008a2c5c0fa804f00260fcc26180b322ce2c9c2ea82068167146c58e855f20061eac9e98b2308861292053c00b007207a453e8073162e2c4c0fa804f164a178406a81e914fa01cc1d58b1d008a004c1c283eb1bfa006473b8970807307a453e8073014e00e457240a7801607a453e80730026029c0fa81a31c262c52053c3ef014e014c00980511c9e02ec06b86270a4a02f405981c902c6088205dc0a700a6004c0288e4f01ae189c1f783f103d229f4039804f1b520f3c23a80bb163a2c844b08537164e09b405e8b250ca6259a05dc3ef0026189c1f88da9079e11d41fd82051c6202ec063845e8177002c7148e13040a4a9a053c01301ae189c1f783f1011e02344fc812d014e36a41e78443095211d405d82051c523aec06e8724817707a453e937307de130c0398b1d12462c8a053c3f101ae029c009808f13f2023431383ef0a4a02ec05980bd8902093a05dce131c52066c17840b3802614949b981e914fa01cc58e8081164a259c4b08537164e09443298b20814f002c046937b0026189c0f48a7d00e601340fa81a3034a0fdc0fc81970a3e384c15d83fd26fe1844278832b066a103458c407380e6029c5cd40b18246227a053c05903c2029a056c0131bfa2232053c0130146029c9b08830814f002c07383a704be004c1c280a7009a38d439c81f9057623f4236887d07d6094c44e40a381ce0e9c12f801301460e1405280a7906a20cc21a87e51c1220f2052c00b009a1b9471a87390375028e00588310dca212203bc03b075603dc876407380e601dc00580e70146133c68c40a380160e9c689800b074e004c3698e4f01ce097c03d8dfd000e028c05283ef070a287c13c8bde814b039c00585dd014a108c5ef40a5947e285a051c00b01ce35bc6af84cf21f2108c1eb8045143a1bfc5218a37061e0aa451e871d0cee19cc27980bb0a6a14e421d8299066635aa04cc00b00260fbc1c28dfd0ad60e9c1e0844d091603141cf852280ef002c64440738016004c2888073194a0e9c64e853724d61c043528555001649ac37d8e9100ee1444027852519460e7c8e7407380ee01cc033c00b01ce0e9c02e809900b2004c6fe80671aba35bc2e8893b0a4a028c052406781ce01ec33a84cf27d6019c083409d899e128a04cc00b01ce01640098d731ae2149412183a719d6358412f8dfd12ed01ce039808380162f8a039c00b0ad601cc2fd907880e7039c1d3807300261444005856b0bf601ec0418df30e761be421085cd022a4bf2041c00b1ab610746b4408180160cda00bc43512e5004e041808110f2005c00983eb241a0264005803b046e0a440bd833100fa0c3445740998106020443c801700260fac01d920d046e0a440bd800b02de0cc40468f890619020e040887900260fac9069201012d02060058083010248340fa8017074e01740098a7d123a0f8c72891dd1c12385c31791bf07220404302800d05060234047909502d246ec16882270191020e005920d03ea005c1d3805d0106004a040c00b241a07d400b83a700ba004c040808387d6087c1c540818016483453e81e103ea005c1d3805d123a02049bd808f04820a7431b40818016005c1d3805d123a003402883911c5e) (ReplayFast.packedGroup 6 0x1ec36082690c6e005a01bc46927e200dc02990770eaa01049bd809b018a05241f980b5015e16e49464025812a08f45cd8079004a028a06cc0950016036405280c7027e028c0f0807901ba02fc20a80cd078631fc4b640dd847a1f9206cc09501b20374063800b04420f2406284ca81bb036400580c704f60f2408383f081b34fc401b8095008e032c04680dd018e036206ec0950da6461c9f88125008e023406580e301ba0482052c141014a021c0188151014504fe0238031011a4dec042808701524a9204acbd10016050409f809502ba00c45e38bcd01461b3c20586f50de63abc6f383d2812b0254073800b27e205540798bc7179a194c238844515bd05569f88037008e032c046937b02aa05620aec087173e02920acc12902ca01a20aac6d31c424fc401b8095008e032c046813902ca05a403483f303420e6c090413f80163b6c78f813f079200c20a8c1e100f2209a07ec0fd00d105060fe81411c42028c5e88203175d05065748bd10412028a09fd079018a041a099c1a300f104ae0f1812b049227ba095c24b049a255a057c47921e502a614f80af01521ec4034819302a904861e7801d0b62041a062c0c520ed044e04586d3054d032606482cf02f9003e023808d02664aec31b806f00d20fac0078fb114210446894800b0791043e063815e81ff0a7414d80d08197011c047407f825201fa036c06d26a201aa02cc3af004d011607384f304e60114065403d80b200f2040c059010101e602c807880d701ac53e406d80da29f2034c06914f901be0378a7c8187030c53e40fd83de29f2032c06514f900c60188a7c806700cc53e4047808e29f207dc2ad04e503e62c782ee81df0c24095404b81ce012a071c2e901c5026604c829081db0cfc1f040e1968e01da00cc583003101ae023806a80db011c0364069808e01a206dc1e10145035e15d80ba819f016408840ad87e641dc3aa8053095a071c05640bd80a602f2062c5b101890116022875481970fcc139840f01ca01c471b40c5a0ee1d5402985b5017b0ea40df90f2815b1d549c290f2813741dc1cc879a813311941944097894e12bc3cf809080ef035c0058062808b06fc072403b84da41ba01cc14b028203b407c80ca803b1eac0b1401b800604ea00cc5050c41005e44889f107a1004e259864508ba0f3a005c3a70026002c00d86d31c9e07a4709810f1c52081400c8017029629f405f8039027e02940628113063e01d400e8fdf01dd00e60059187002e07a453e80bf001638a4709814b018a0f8c086814511d9007600580170296006c00c8221002607a4709810f1c5229f41f5819507c604340ae401b8032002c1d382050076005c0a581e914fa02fc00d80fd0132026c26885cb017a0b8200dc1e914fa01140058e1303fa081400c803b0026144400e801b01f5007600b81e914fa02fc268827880372abc06d400b801600ec00e401983d229f4005803b074e01dc00d8019007249ac38086a5002614440e64077818e004c00c8205074e13b43cd83cb13d500661d38019040a38a4063811f078100660099003002e052c0f48a7d017e02b41c4801909da03141bf40198026002c01d801703d229f405f80ff074e006c022801900e6149c2748dfd01da0d5c09084be80cf2b9c5788dd115f500ee00b81e9029603140f48a7d002e02fc009803b1c6a1fe201dc1e914fa005c012c0bf0319002e005801703d229f40a581e1004a024c0a8912727a2038401d80d4804b0094033403b802e052c0f480c500ce00ec276837e80cf002c0f48a7d03c20774033402580ee033a005c0a3002e052c0f48a7d0026059c0128407070a002c9a48f4d0d5e1c740f5400b8296031453e800b2239009600b814b03d2031453e8013004a002c9854025804a059c00b814b03d229f49a480c5002637f424781e90026025c03c824708560eac46340978076446412f402582ce005c0a581e914fa4d2404b802502b203cc7b4806082d711343b6409782d60eac8768053002e07a453e80bf012d05ae00b81e914fa00940b5876b180105ae01287510d56053c81f8bcc812f005c0a581e9018a004c04b8c51118e065c03c416783d229f43b186b91d2a3d3400b400b8016090a06cc00b01b1010e005804281cb002c0724163801622ba020c00b00810576005836482b7002c277404b8016012a0abc00b25fd055600581c282a3002c141414d80163e7a0a3c00b154500260058008828b002c4e741418016069a09fc00b213904f60058176825f002c64d412980163cda091c00b126d04860058a6e823b002c610411980161a6a001c00b0005045600590ac821f002c372410d8016467a084c00b1d0d041e00585fa8203002c62540ff80162d5207ec00b1abd03ee0058d6e81ef002c6b640ed80162d42070c00b17b9036e0058d7081af002c5eb40d580162f7a031c00b00c5034600582408197002c58140c980160d8a060c00b06d102ee005836a814f002c11640a5801608a2051c00b1785026e0058d608133002c6ae409380162f62040c00b03f101e600581f480e7002c595406780162ec2027c00b16a500e60058b568037002c5a64017803600e470981fd03d2028c005801700360e9c01c8e2901e6384c0fe8e2b1d4e039c0f48a7d002614440278bd51a2e002c32c8bdf17b243e42628284809f07a40f08a7c802f))) (q (q (ReplayFast.packedGroup 6 0x2fc010c0130016000c02d8ba0803b00748df87f8803b004c3fd81d9000601ec3fe868d0fd2011415f87f8803703040a287e8802f011415f88528027000c0088013019e005c03086ab029e00d40318011000a1d8c0ce401781b60042009c0050081000e0028013178e005c0014011800a004c00d8011002e2f1a008c15f008e0074055802100220fbc02492bb02c5008600e804726f6032c90083f3076e382409e817a803b011c9bd808d0196002c0028041003a13b40088021025201a401180330055008600e801109da011c046800b000a0104011802b004200cc0548b88804700140a08851274201544294021808e4dec00280410056003c089401189da011c9bd808d019600141f5803d020e16c4008401d8196011c9bd808d000a01041f983ef00b2007412f8021005600cc0548069009204a2010c141109a1f9c21b884a803b0fcc00280250f35003e01980fc800b003c010815f001600141e4801d04da026402e88891122037c07f88590b4208f408287ea8043057c00280230016003c021826d0042039200ec01d002e057a00ec013027600b400740138016057a007c00f01ce057c005803f1a62003c073800502be016412f804726f609b4078803f09e6002c5f9931917f9003e007805902bd003e023800504da003c0af80cb26f6058c0138129022e0fac95d806e801f012c0af80c102b6114c023800504da032c0048013003a03fc026800f0961012e023815f004f0014136802680870014136815f201e3f440258047010a0164013c08d0086009c050404ba01e388c0698205014601e40f0804b0182014c1e4834f12ad014e8078fd11c46034c002826d00a641dc3aa80e5028e4dec02180ff037e02f43bc828f23ce1604064404b82be403c002820504da436408d8f1f0b1a4cd402580e5079100f69b5826900d601bc0199304804f001479a816b01660fe4207402180a64dec3aa9077000a09b40df83cf23ce027c2be8581022a04a424684890366072c9bf803d0041008e00283eb004d002600480ca803f0afc02240058146057c0028663003e0fd49e5802300ea0a440408a1080eb0014331819900e9008e0af93cb20f2048c01180830f56001c227842d21d9020e0af80230c664f2c002866305220852011c15f20f24f2c00286630b22166425583cd27be043496e8214803f008c05180050cc6007c01d84ab033204cc038c1e11079007e038815f240241e40028663003d008e0af9079000a198c065920107e20ebc01180fb00fa055a00fc01f00fa008a02fc00b178d0016002815e803f002c94f8b8908a60072002c01f0296001490080c10045007e041801f010641e4900800b00bd019694f804280bf0194659401f803e017a041c15f20f2030424980050045020631b8e1101fe04aa03ac53d14220d241a393bb0cf61d6c2af83b50f55008e00583f100f64a7c508808f0332002607f8636800b01d404080050182039c0118130800b020400291bf00c60d3c0048a0a81030fcc03ac08108ee057c83c83cf0f6e03042c38074810313b40af4075812a024c13b85930cbe026c03a808309f90146028804720fe0ac415a8080813741e4002809b05c6399c15a80ff0562023a049c65f012641e40028297012a0b8c04dce391ed6427a04ac48500e9024e03a82770b26197c27e84850107002c1f880ed00e24a7c0858b8880eb0fcc0af406588a2005c5d4405b802e2e6a02ac14100821544728862f0c6e0afc8ee861b237e0a6c1349209014e06e40be8bef0a2627044ce868d137d0126062800b07924a7c06585b10f3600445c44045866202ea018c33101ad005e0008017006200fc023937b01ce41e4065809b09e611840a580450da604d40a08049099e2874061809500d200ac0a68054809300fc00b8001006201140a0814b08c204d478f804720f20ebc02d84f3001600cc03280cd0056133c1bb403180623b6a022c00120f2041c01fc017008e00049bd80cb09e609cc094800109e609cc00b8047011a04e4065925f02c6072c01f803300d200840b28f090a7500fe01f8e8b000213cc00b8273008e3c7c83c83af00b6032c073937b0136035404984cf08fa020a01fc0170002032c279827301fe134a00bc001002e00b678f800b008a0f2200bc00120f2005c5748141007d000606c80a501ce011c84a807b00b201d400081d11829000606c80a501ce011c84a807b00b201d404280cb0462136c0168001009202dc04e8af68003102c57b800115e100b626d840b005a32ac96986f50e9e038c26390990202318c63a83bf078a17ac90240e3809202dc04e8b9481bb2294266843a814b028c06c80e700f6029460884cf0bd60fa433a8c1504da066445b40a581b6002c20a840b10660294161889481b3005c06c8af9028203640744085808e02349bd80cb0062056404240758abe09b403a93d281b3028c5e6840b01ba2ba410480d881bb15ac00b40d994562ba201fc0a321961ae474a86bd1d7a172406d82591d9e08c401f808e805300a405ac4db224902be09b87aa814b013404040958066025204dc5b701e1025606180fc8083005c0af4037818e13e200bc09501b2005c02380cb0062023404280871fea02a408f8b89014a1e6c9008037004b16c4151401781b20254005802527e2461c234803702220f241f883ef0986121423c8109020e) (ReplayFast.packedGroup 5 0x34ba003c15f008e02340068033019600140fe8013001e00740368141075e09dc0578006801f005c5cd84e90006057c0068013002e2e6c1a9800f080e00cc0658047011a01b41d791bf025a006c1078e4701164984218802b09f202c402b401b817201a4018887c801f000c023808d025a00cc65587350de603d43658161017201a4007804d0d6e310a009c01717361944518400d8006005c002815f0016003400d811d0026011c046812d1736008401180278206109c845402380060014006811d002e2e6c0af8013008e0234096800b0036008c02c840b165e3ff406e8aff02862cca011c003004200140af800d023a002c1be801a8043000c00b8005001a2e6c0af811d0016006c3288a3100e600bc28b800309c611cc05a8039088a050c0274013802e2e6c001800d02be001408e800b003605043288013004215fc1e78443005100860af800b07e202b41e44013800600140a080170766000c002800d023a138c0518353002e07f4010833100fa00c4009811501a2091408180668043000c27c8874801b000c00281410c82005c0fe80870112034c00680131d2e0b5c0478f6b05d5007600181d101ed006e0708cd0802f057c000c0030002017a002c00302be002c0028001178d001600280170036000c0af80c70006057c01084f900f600b4011401b8006005c0af801b003a13e40f3802710e900b60018e6307e5009e005812f028a016a00ec0030286049c013401b802e001400e802d003601ea016c01d00f6009e001872316f2009a015d1b305da0242013c00302be002c20a8809101a04641a983c2803b000c0af801d063e00dc001815f0016009c08c83c306a612c440488751d1e054c3f440278006057c0058415113221c43498892803b000c00e802589f2008e011888110fe1a2c43a40238046230434c88ac80471a3434988aa803b000c00d872316f2206c404868d1031005e002810d0182011418a82bf002e0072010c22500810076001815f0016105427c88a908c613a45d340178006043a002c15f0042215c00288470d221a4c428801d1099001600280168043057c008c07b0132025c33e83f30b5e16dc16c400581ce001403d8856800b19c4008815f000a214400ec3eb1091001634486910009006e00180e701dd004e18b80c08023213442b86930d160016429884723862152001c0030022007400d823d023e0084051802301e6004c00280bf09d228b417086c90bca053c8458af88047008c00e80130016006c08f8aee8037008400880bf0042000c008823d0035008e009800b000a2fec03b80110ec61aec3658021003a03cc516401d8006004411e801d0022)) (q (ReplayFast.packedGroup 3 0x1e005829d1b9e005c03e815f000a004400381fd001a3884051817b09620fac39e8ae48017000c0af8005028219040fe800d002639cc1f8800b0032005c8a680f9001e0cb4032401384ee01440b1400f800609cc05784f8800f005c328800701462e6c0078013004e138c0cf812d0886111c0468091002a03ac5c3401380062f32007c00302be002c69780070146005c5cd815f0ca2002c27181032082067c35d8443088e1b2c3b8812d011a024400a80eb1879001e002815f001a005c328800b008e0234096800700ee2e6c00784e302061dc436486d108de110c023937b0066032c0fe81410f6e1eac03f400f8006) (q (ReplayFast.packedGroup 1 0x32a001c15f001a000c063400d8146057c000800d0062007c038400d8006057c008800700020092005c007000a07f40af81410076004407f80452831) (ReplayFast.packedGroup 0 0x281fd000e050401d80030012057c00080030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30208 : (runProg 6 (evenMask 217) (s30208,get4 s30208 0) p30208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h71 h72 h74 h85 h102 h103 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6181 u10 10) u21 21) u74 74) u85 85)
  have u89 := (R (R (R (R Z6182 u10 10) u21 21) u74 74) u85 85)
  have u59 := (R (R (R (R Z6183 u10 10) u21 21) u74 74) u85 85)
  have u123 := (R (R (R (R Z6184 u10 10) u21 21) u74 74) u85 85)
  have u52 := (R (R (R (R (R Z7223 u10 10) u21 21) u74 74) u85 85) u116 116)
  have u64 := (R (R (R (R (R Z7226 u10 10) u21 21) u74 74) u85 85) u128 128)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u60 := (R u64 (R u52 (R u44 Z3069 44) 52) 64)
  have good : Claims4 f s30208 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4753 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1107,Z5736,Z1107,Z1107⟩,⟨(R u121 Z2106 121),(R (R Z7259 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z290,(R (R Z4858 u8 8) u72 72),Z290,Z290⟩,⟨Z1307,(R (R Z6753 u10 10) u74 74),Z1307,Z1307⟩,⟨Z2367,Z7403,Z2367,Z2367⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z685,Z5035,Z685,Z685⟩,⟨Z1526,(R (R Z6919 u21 21) u85 85),Z1526,Z1526⟩,⟨(R u57 Z2490 57),Z7540,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3649⟩,⟨⟨(R Z828 u72 72),Z5404,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R Z1735 u36 36) u38 38),Z7034,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2783,Z7736,Z2783,Z2783⟩,Z4288⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4776 u8 8) u72 72),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1139,(R (R Z5780 u36 36) u60 60),Z1139,Z1139⟩,⟨(R u44 Z2172 44),Z7297,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u27 Z518 27),(R (R Z4882 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1387 91),(R (R Z6793 u21 21) u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2404,Z7429,Z2404,Z2404⟩,(R u64 (R Z3290 u60 60) 64)⟩,⟨⟨(R Z718 u74 74),(R Z5085 u60 60),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1547,Z6940,Z1547,Z1547⟩,⟨Z2584,(R (R Z7579 u21 21) u85 85),Z2584,Z2584⟩,Z3742⟩,⟨⟨Z921,(R Z5461 u60 60),Z921,Z921⟩,⟨Z1801,(R (R Z7192 u10 10) u74 74),Z1801,Z1801⟩,⟨Z2824,Z7789,Z2824,Z2824⟩,(R Z4556 u36 36)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4798 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1196 u85 85),Z5834,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u60 60),(R (R Z7324 u21 21) u85 85),(R (R u44 (R Z2249 u36 36) 44) u60 60),(R (R u44 (R Z2249 u36 36) 44) u60 60)⟩,(R u121 Z3137 121)⟩,⟨⟨Z596,(R (R Z4903 u8 8) u72 72),Z596,Z596⟩,⟨(R u91 Z1428 91),Z6823,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2434 u103 103),Z7474,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3441⟩,⟨⟨(R u71 Z764 71),Z5174,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u91 Z1591 91),(R (R Z6963 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R Z7607 u21 21) u85 85),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,Z3814⟩,⟨⟨(R u27 Z954 27),Z5498,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1880 37),(R (R Z7213 u10 10) u74 74),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2855 u103 103),Z4668⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4834 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1228,(R Z5863 u60 60),Z1228,Z1228⟩,⟨Z2329,Z7364,Z2329,Z2329⟩,Z3202⟩,⟨⟨Z654,Z4964,Z654,Z654⟩,⟨Z1505,Z6881,Z1505,Z1505⟩,⟨Z2450,Z7503,Z2450,Z2450⟩,Z3574⟩,⟨⟨(R Z802 u8 8),(R Z5377 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1649,Z6992,Z1649,Z1649⟩,⟨(R u101 Z2732 101),Z7658,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3888⟩,⟨⟨(R u52 Z1008 52),Z5659,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7235 u10 10) u74 74),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u52 Z2872 52),Z4732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4757 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1111,(R Z5744 u60 60),Z1111,Z1111⟩,⟨(R u44 Z2118 44),(R (R Z7266 u10 10) u74 74),(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z4863 u8 8) u36 36) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1346,(R (R Z6758 u10 10) u74 74),Z1346,Z1346⟩,⟨(R Z2376 u102 102),(R (R Z7411 u21 21) u85 85),(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u64 Z3266 64)⟩,⟨⟨(R Z694 u10 10),Z5042,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1534,Z6924,Z1534,Z1534⟩,⟨(R u121 Z2525 121),Z7555,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3665⟩,⟨⟨(R u65 Z872 65),(R Z5412 u60 60),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1754,(R (R Z7176 u10 10) u74 74),Z1754,Z1754⟩,⟨Z2790,Z7754,Z2790,Z2790⟩,Z4408⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4785 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1143 u85 85),(R Z5793 u60 60),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2214,Z7305,Z2214,Z2214⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z544 91),(R (R (R Z4886 u8 8) u60 60) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1394,Z6797,Z1394,Z1394⟩,⟨Z2412,Z7438,Z2412,Z2412⟩,Z3351⟩,⟨⟨(R Z722 u74 74),Z5115,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1551,(R (R Z6946 u21 21) u85 85),Z1551,Z1551⟩,⟨(R Z2588 u116 116),(R (R Z7586 u21 21) u85 85),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3747⟩,⟨⟨Z926,(R (R Z5470 u36 36) u60 60),Z926,Z926⟩,⟨(R Z1817 u103 103),(R (R Z7197 u10 10) u74 74),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2831,Z7810,Z2831,Z2831⟩,(R Z4572 u36 36)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1206,Z5845,Z1206,Z1206⟩,⟨(R u37 Z2291 37),Z7337,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4943,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1477,Z6837,Z1477,Z1477⟩,⟨(R u64 Z2438 64),Z7481,(R u64 Z2438 64),(R u64 Z2438 64)⟩,Z3470⟩,⟨⟨Z773,(R Z5184 u60 60),Z773,Z773⟩,⟨(R u91 Z1598 91),(R (R Z6969 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2648 52),(R (R Z7624 u21 21) u85 85),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3821⟩,⟨⟨(R u91 Z971 91),(R Z5532 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1898 101),(R (R (R (R Z7218 u10 10) u21 21) u74 74) u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2859,Z4680⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4842 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1234,(R (R Z6714 u10 10) u74 74),Z1234,Z1234⟩,⟨Z2348,Z7372,Z2348,Z2348⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z665 u69 69),Z4998,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1509,(R (R (R (R Z6904 u10 10) u21 21) u74 74) u85 85),Z1509,Z1509⟩,⟨(R u64 (R u44 Z2454 44) 64),Z7509,(R u64 (R u44 Z2454 44) 64),(R u64 (R u44 Z2454 44) 64)⟩,Z3614⟩,⟨⟨Z807,Z5382,Z807,Z807⟩,⟨(R Z1656 u128 128),Z6998,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2748 u85 85),Z7673,(R Z2748 u85 85),(R Z2748 u85 85)⟩,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩,⟨⟨Z1021,Z5691,Z1021,Z1021⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z7240 u10 10) u74 74),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u64 (R u52 Z2876 52) 64),(R (R Z4740 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4762 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1115,(R Z5750 u60 60),Z1115,Z1115⟩,⟨Z2160,(R (R Z7278 u10 10) u74 74),Z2160,Z2160⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R Z4867 u8 8) u36 36) u72 72),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R Z1355 u89 89),Z6764,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2381 u102 102),(R (R Z7415 u21 21) u85 85),(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u64 Z3273 64)⟩,⟨⟨Z701,(R Z5051 u60 60),Z701,Z701⟩,⟨Z1539,Z6930,Z1539,Z1539⟩,⟨Z2541,(R (R Z7568 u21 21) u85 85),Z2541,Z2541⟩,Z3691⟩,⟨⟨Z906,Z5431,Z906,Z906⟩,⟨(R Z1763 u102 102),(R (R Z7180 u10 10) u74 74),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2800 u102 102),Z7761,(R Z2800 u102 102),(R Z2800 u102 102)⟩,(R Z4476 u36 36)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,Z5816,Z1148,Z1148⟩,⟨(R (R Z2221 u108 108) u123 123),Z7312,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R (R (R Z3100 u116 116) u123 123) u128 128)⟩,⟨⟨(R u91 Z554 91),(R (R (R Z4891 u8 8) u60 60) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1402 27),(R (R Z6806 u21 21) u85 85),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2420,Z7447,Z2420,Z2420⟩,Z3357⟩,⟨⟨Z751,Z5136,Z751,Z751⟩,⟨(R u27 Z1559 27),Z6951,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2593 u116 116),(R (R Z7592 u21 21) u85 85),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3753⟩,⟨⟨Z930,Z5488,Z930,Z930⟩,⟨Z1857,(R (R Z7203 u10 10) u74 74),Z1857,Z1857⟩,⟨Z2836,Z7846,Z2836,Z2836⟩,Z4608⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4809 u8 8) u72 72),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1214,Z5849,Z1214,Z1214⟩,⟨(R u101 Z2310 101),Z7347,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3158⟩,⟨⟨Z628,Z4947,Z628,Z628⟩,⟨(R Z1496 u89 89),Z6851,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u44 Z2442 44),(R (R Z7491 u21 21) u85 85),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3539⟩,⟨⟨Z789,Z5323,Z789,Z789⟩,⟨(R u64 Z1622 64),Z6976,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R (R u52 (R Z2668 u36 36) 52) u60 60),Z7644,(R (R u52 (R Z2668 u36 36) 52) u60 60),(R (R u52 (R Z2668 u36 36) 52) u60 60)⟩,Z3835⟩,⟨⟨(R u91 Z980 91),Z5591,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1959 37),(R (R (R (R Z7224 u10 10) u21 21) u74 74) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u64 (R u52 Z2864 52) 64),(R Z4712 u60 60)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4850 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1242,Z6720,Z1242,Z1242⟩,⟨(R Z2354 u38 38),Z7386,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3211⟩,⟨⟨(R Z670 u69 69),Z5011,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1514,(R (R Z6908 u10 10) u74 74),Z1514,Z1514⟩,⟨Z2470,Z7523,Z2470,Z2470⟩,Z3635⟩,⟨⟨Z815,(R Z5387 u60 60),Z815,Z815⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7006,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2764,Z7680,Z2764,Z2764⟩,(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z1032,(R (R Z5714 u36 36) u60 60),Z1032,Z1032⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R Z7246 u10 10) u74 74),(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,Z2888,(R (R Z4744 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4766 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1135,(R Z5767 u36 36),Z1135,Z1135⟩,⟨(R (R Z2167 u74 74) u108 108),(R (R Z7285 u10 10) u74 74),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u65 Z447 65),(R (R Z4875 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z6769,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2389,(R (R Z7421 u21 21) u85 85),Z2389,Z2389⟩,(R u64 Z3280 64)⟩,⟨⟨Z711,Z5056,Z711,Z711⟩,⟨Z1543,Z6935,Z1543,Z1543⟩,⟨Z2560,(R (R Z7573 u21 21) u85 85),Z2560,Z2560⟩,Z3726⟩,⟨⟨Z914,Z5452,Z914,Z914⟩,⟨(R Z1787 u36 36),(R (R Z7186 u10 10) u74 74),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2805 u102 102),Z7782,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z4536⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4793 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1182 71),Z5822,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u44 Z2236 44),(R (R Z7320 u21 21) u85 85),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3105⟩,⟨⟨Z565,(R (R Z4899 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1424 91),(R (R Z6813 u21 21) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2429 u103 103),Z7455,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3375⟩,⟨⟨(R u71 Z755 71),(R Z5153 u36 36),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u91 Z1584 91),(R (R Z6959 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2604 52),(R (R Z7600 u21 21) u85 85),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3799⟩,⟨⟨Z934,Z5492,Z934,Z934⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z7207 u10 10) u74 74),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z2845,Z4652⟩⟩,⟨⟨⟨Z141,(R (R (R Z4816 u8 8) u36 36) u72 72),Z141,Z141⟩,⟨(R Z1224 u8 8),Z5853,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2317 101),Z7356,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3178⟩,⟨⟨Z645,Z4959,Z645,Z645⟩,⟨Z1501,Z6871,Z1501,Z1501⟩,⟨(R u44 Z2446 44),(R (R Z7496 u21 21) u85 85),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3563⟩,⟨⟨(R Z798 u8 8),Z5366,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1640,Z6982,Z1640,Z1640⟩,⟨(R (R u52 (R Z2673 u36 36) 52) u60 60),Z7650,(R (R u52 (R Z2673 u36 36) 52) u60 60),(R (R u52 (R Z2673 u36 36) 52) u60 60)⟩,Z3866⟩,⟨⟨Z1001,Z5606,Z1001,Z1001⟩,⟨(R u37 Z1970 37),(R (R Z7229 u10 10) u74 74),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u64 Z2868 64),(R Z4724 u60 60)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4854 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1250 u72 72),(R (R Z6748 u10 10) u74 74),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2359,(R (R Z7398 u21 21) u85 85),Z2359,Z2359⟩,Z3251⟩,⟨⟨Z675,Z5022,Z675,Z675⟩,⟨Z1518,(R (R Z6914 u10 10) u74 74),Z1518,Z1518⟩,⟨(R (R Z2484 u108 108) u128 128),Z7533,(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,Z3642⟩,⟨⟨(R Z824 u72 72),Z5399,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7024,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2778 u38 38),Z7695,(R Z2778 u38 38),(R Z2778 u38 38)⟩,(R Z4180 u60 60)⟩,⟨⟨(R Z1040 u116 116),Z5724,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u121 Z2093 121),(R (R Z7252 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R Z2906 u116 116) u128 128),(R (R (R Z4748 u8 8) u60 60) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4754 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1108,Z5737,Z1108,Z1108⟩,⟨(R u121 Z2109 121),(R (R Z7260 u10 10) u74 74),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z4859 u8 8) u36 36) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1329 u25 25),(R (R Z6754 u10 10) u74 74),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2368,Z7406,Z2368,Z2368⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z686,Z5037,Z686,Z686⟩,⟨Z1527,Z6920,Z1527,Z1527⟩,⟨(R u121 Z2516 121),Z7541,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3651⟩,⟨⟨(R Z829 u72 72),(R Z5405 u60 60),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1737 u38 38),(R (R Z7173 u10 10) u74 74),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2784,Z7738,Z2784,Z2784⟩,Z4300⟩⟩,⟨⟨⟨Z35,(R (R Z4777 u8 8) u72 72),Z35,Z35⟩,⟨Z1140,(R (R Z5783 u36 36) u60 60),Z1140,Z1140⟩,⟨(R u44 Z2175 44),Z7299,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u27 Z522 27),(R (R Z4883 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1388 91),Z6794,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2406,Z7431,Z2406,Z2406⟩,Z3322⟩,⟨⟨(R Z719 u74 74),Z5089,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1548,Z6941,Z1548,Z1548⟩,⟨Z2585,(R (R Z7582 u21 21) u85 85),Z2585,Z2585⟩,Z3743⟩,⟨⟨Z922,Z5462,Z922,Z922⟩,⟨(R Z1812 u103 103),(R (R Z7193 u10 10) u74 74),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2827,Z7794,Z2827,Z2827⟩,(R Z4560 u36 36)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4800 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1201,(R Z5836 u60 60),Z1201,Z1201⟩,⟨Z2276,(R (R Z7326 u21 21) u85 85),Z2276,Z2276⟩,(R u121 Z3138 121)⟩,⟨⟨Z608,Z4931,Z608,Z608⟩,⟨(R u91 Z1429 91),Z6824,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2435,Z7476,Z2435,Z2435⟩,Z3443⟩,⟨⟨(R u71 Z765 71),(R Z5175 u60 60),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u91 Z1592 91),(R (R Z6965 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R Z7618 u21 21) u85 85),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩,Z3816⟩,⟨⟨(R u91 Z964 91),Z5505,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1881 37),(R (R (R (R Z7215 u10 10) u21 21) u74 74) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R Z2856 u103 103),Z4669⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4836 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1229,Z5865,Z1229,Z1229⟩,⟨Z2341,Z7365,Z2341,Z2341⟩,Z3204⟩,⟨⟨Z656,Z4965,Z656,Z656⟩,⟨Z1506,(R (R Z6901 u10 10) u74 74),Z1506,Z1506⟩,⟨(R u64 Z2451 64),Z7504,(R u64 Z2451 64),(R u64 Z2451 64)⟩,Z3575⟩,⟨⟨(R Z803 u8 8),(R Z5378 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1653,Z6993,Z1653,Z1653⟩,⟨(R u101 Z2734 101),Z7661,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3891⟩,⟨⟨(R u52 Z1009 52),Z5661,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z7236 u10 10) u74 74),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u64 Z2873 64),(R (R Z4733 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1112,(R Z5747 u60 60),Z1112,Z1112⟩,⟨(R u44 Z2128 44),(R (R Z7267 u10 10) u74 74),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u71 Z343 71),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u71 Z343 71),(R u71 Z343 71)⟩,⟨Z1348,(R (R Z6759 u10 10) u74 74),Z1348,Z1348⟩,⟨(R Z2377 u102 102),(R (R Z7412 u21 21) u85 85),(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u64 Z3267 64)⟩,⟨⟨(R Z697 u10 10),Z5043,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1536,Z6926,Z1536,Z1536⟩,⟨(R u121 Z2529 121),Z7558,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3666⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5414,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R Z1759 u102 102),(R (R Z7177 u10 10) u74 74),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2792,Z7756,Z2792,Z2792⟩,(R Z4412 u60 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4786 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1144 u85 85),(R Z5799 u60 60),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7307 u21 21) u85 85),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z546 91),(R (R Z4887 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1395 27),Z6800,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2414,Z7441,Z2414,Z2414⟩,Z3352⟩,⟨⟨(R Z723 u74 74),Z5116,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1552,Z6947,Z1552,Z1552⟩,⟨(R Z2589 u116 116),(R (R Z7588 u21 21) u85 85),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3749⟩,⟨⟨Z927,(R Z5471 u36 36),Z927,Z927⟩,⟨Z1845,(R (R Z7199 u10 10) u74 74),Z1845,Z1845⟩,⟨Z2832,Z7834,Z2832,Z2832⟩,(R Z4576 u36 36)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4805 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1208,Z5846,Z1208,Z1208⟩,⟨Z2299,Z7338,Z2299,Z2299⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z616 u108 108),Z4944,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1489,Z6839,Z1489,Z1489⟩,⟨Z2439,Z7486,Z2439,Z2439⟩,Z3472⟩,⟨⟨Z777,(R Z5187 u60 60),Z777,Z777⟩,⟨Z1606,Z6972,Z1606,Z1606⟩,⟨(R u52 Z2651 52),(R (R Z7625 u21 21) u85 85),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3822⟩,⟨⟨(R u91 Z973 91),(R Z5545 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1899 101),(R (R (R (R Z7219 u10 10) u21 21) u74 74) u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u52 Z2860 52),(R Z4684 u60 60)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4845 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1236,Z6716,Z1236,Z1236⟩,⟨(R Z2350 u38 38),Z7374,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z666 u69 69),Z5001,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1511,(R (R Z6905 u10 10) u74 74),Z1511,Z1511⟩,⟨(R u64 Z2455 64),Z7510,(R u64 Z2455 64),(R u64 Z2455 64)⟩,Z3615⟩,⟨⟨Z809,Z5383,Z809,Z809⟩,⟨(R Z1657 u128 128),Z6999,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2753,Z7675,Z2753,Z2753⟩,(R (R Z4024 u8 8) u72 72)⟩,⟨⟨Z1026,Z5698,Z1026,Z1026⟩,⟨Z2054,(R (R Z7242 u10 10) u74 74),Z2054,Z2054⟩,(R u64 (R u52 Z2877 52) 64),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4763 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1132,(R Z5751 u60 60),Z1132,Z1132⟩,⟨(R Z2164 u108 108),(R (R Z7280 u10 10) u74 74),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R Z4869 u8 8) u72 72),(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R (R Z1356 u74 74) u89 89),Z6765,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2382,(R (R Z7417 u21 21) u85 85),Z2382,Z2382⟩,(R u64 Z3274 64)⟩,⟨⟨Z705,Z5052,Z705,Z705⟩,⟨Z1540,Z6932,Z1540,Z1540⟩,⟨(R u52 Z2553 52),(R (R Z7569 u21 21) u85 85),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3692⟩,⟨⟨Z910,Z5432,Z910,Z910⟩,⟨Z1765,(R (R Z7182 u10 10) u74 74),Z1765,Z1765⟩,⟨(R Z2802 u102 102),Z7766,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z4500⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4790 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1173 u7 7),Z5818,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u44 Z2224 44),Z7314,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨⟨(R u91 Z555 91),(R (R Z4894 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1421 91),(R (R Z6808 u21 21) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2421,Z7448,Z2421,Z2421⟩,Z3359⟩,⟨⟨(R u71 Z752 71),Z5141,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u27 Z1564 27),Z6954,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2594,(R (R Z7594 u21 21) u85 85),Z2594,Z2594⟩,Z3754⟩,⟨⟨Z931,Z5489,Z931,Z931⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z7204 u10 10) u74 74),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,Z2837,(R Z4612 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4810 u8 8) u60 60) u72 72),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1216,(R Z5850 u60 60),Z1216,Z1216⟩,⟨(R u101 Z2311 101),Z7351,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u64 Z3172 64)⟩,⟨⟨Z634,Z4948,Z634,Z634⟩,⟨(R (R Z1498 u85 85) u89 89),Z6854,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u64 Z2443 64),(R (R Z7492 u21 21) u85 85),(R u64 Z2443 64),(R u64 Z2443 64)⟩,Z3546⟩,⟨⟨Z790,(R Z5330 u36 36),Z790,Z790⟩,⟨(R u64 Z1626 64),Z6977,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u52 (R Z2670 u36 36) 52),Z7646,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3840⟩,⟨⟨(R u91 Z982 91),Z5596,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1960 37),(R (R (R (R Z7225 u10 10) u21 21) u74 74) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u52 Z2865 52),Z4716⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4851 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1245,Z6721,Z1245,Z1245⟩,⟨(R Z2355 u38 38),Z7389,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u64 Z3214 64)⟩,⟨⟨Z671,(R Z5014 u36 36),Z671,Z671⟩,⟨Z1515,(R (R Z6909 u10 10) u74 74),Z1515,Z1515⟩,⟨Z2476,Z7525,Z2476,Z2476⟩,Z3637⟩,⟨⟨Z816,Z5390,Z816,Z816⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7007,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2774 u38 38),Z7685,(R Z2774 u38 38),(R Z2774 u38 38)⟩,(R Z4084 u36 36)⟩,⟨⟨(R Z1037 u116 116),(R Z5715 u36 36),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R Z7248 u10 10) u74 74),(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,Z2889,(R (R Z4745 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4767 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1136,(R (R Z5771 u36 36) u60 60),Z1136,Z1136⟩,⟨(R Z2168 u74 74),(R (R Z7290 u10 10) u74 74),(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4876 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1379 91),Z6774,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2392,Z7424,Z2392,Z2392⟩,(R u64 Z3284 64)⟩,⟨⟨Z712,Z5065,Z712,Z712⟩,⟨Z1544,Z6936,Z1544,Z1544⟩,⟨Z2573,(R (R Z7575 u21 21) u85 85),Z2573,Z2573⟩,Z3727⟩,⟨⟨Z916,Z5457,Z916,Z916⟩,⟨(R Z1788 u36 36),(R (R (R (R Z7189 u10 10) u21 21) u74 74) u85 85),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2806,Z7784,Z2806,Z2806⟩,(R Z4544 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4795 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1184 71),Z5828,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R (R u44 (R Z2244 u36 36) 44) u60 60),(R (R Z7321 u21 21) u85 85),(R (R u44 (R Z2244 u36 36) 44) u60 60),(R (R u44 (R Z2244 u36 36) 44) u60 60)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u44 Z574 44),(R (R Z4900 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1425 91),(R (R Z6815 u21 21) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2430 u103 103),Z7456,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3376⟩,⟨⟨(R u71 Z758 71),Z5160,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u91 Z1585 91),(R (R Z6960 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2632,(R (R Z7602 u21 21) u85 85),Z2632,Z2632⟩,Z3810⟩,⟨⟨Z935,Z5493,Z935,Z935⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z7209 u10 10) u74 74),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,Z2847,Z4656⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4826 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1225 u8 8),(R Z5854 u60 60),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2320 101),Z7357,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3192⟩,⟨⟨Z647,Z4960,Z647,Z647⟩,⟨Z1502,Z6872,Z1502,Z1502⟩,⟨(R u64 (R u44 Z2447 44) 64),(R (R Z7498 u21 21) u85 85),(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,Z3564⟩,⟨⟨(R Z799 u8 8),Z5369,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1643,Z6983,Z1643,Z1643⟩,⟨Z2700,Z7654,Z2700,Z2700⟩,Z3868⟩,⟨⟨(R u52 Z1002 52),Z5636,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1972 37),(R (R Z7230 u10 10) u74 74),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2869,(R Z4727 u60 60)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4855 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1251 u72 72),(R (R Z6750 u10 10) u74 74),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2361,Z7399,Z2361,Z2361⟩,Z3252⟩,⟨⟨Z679,Z5023,Z679,Z679⟩,⟨Z1519,(R (R Z6915 u10 10) u74 74),Z1519,Z1519⟩,⟨(R Z2485 u128 128),Z7534,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3644⟩,⟨⟨(R Z825 u72 72),(R Z5400 u60 60),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1712,Z7025,Z1712,Z1712⟩,⟨(R Z2779 u38 38),Z7699,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z4240⟩,⟨⟨(R Z1041 u116 116),Z5725,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u121 Z2096 121),(R (R Z7254 u10 10) u74 74),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R Z2907 u116 116) u128 128),(R (R Z4749 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4755 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1109,Z5739,Z1109,Z1109⟩,⟨Z2112,(R (R Z7262 u10 10) u74 74),Z2112,Z2112⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z4861 u8 8) u36 36) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R Z6755 u10 10) u74 74),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2371,Z7408,Z2371,Z2371⟩,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z687,(R Z5039 u60 60),Z687,Z687⟩,⟨Z1529,Z6921,Z1529,Z1529⟩,⟨(R u121 Z2519 121),Z7552,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3661⟩,⟨⟨(R u65 Z859 65),Z5408,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1752,(R (R Z7174 u10 10) u74 74),Z1752,Z1752⟩,⟨Z2786,Z7739,Z2786,Z2786⟩,(R Z4304 u60 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4783 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1141,(R (R Z5786 u36 36) u60 60),Z1141,Z1141⟩,⟨Z2188,Z7301,Z2188,Z2188⟩,(R u121 Z2979 121)⟩,⟨⟨(R u27 Z531 27),(R (R Z4884 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1390 91),Z6795,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2407,Z7432,Z2407,Z2407⟩,Z3326⟩,⟨⟨(R Z720 u74 74),Z5090,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1549,Z6943,Z1549,Z1549⟩,⟨Z2586,(R (R Z7583 u21 21) u85 85),Z2586,Z2586⟩,Z3745⟩,⟨⟨Z924,(R Z5464 u36 36),Z924,Z924⟩,⟨(R Z1813 u103 103),(R (R Z7194 u10 10) u74 74),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2829,Z7803,Z2829,Z2829⟩,(R Z4564 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4801 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1202,Z5839,Z1202,Z1202⟩,⟨(R u37 Z2278 37),(R (R Z7327 u21 21) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4937,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1430 91),Z6827,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2436 44),Z7477,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3456⟩,⟨⟨(R u71 Z768 71),Z5177,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u91 Z1596 91),(R (R Z6966 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R Z7620 u21 21) u85 85),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩,Z3818⟩,⟨⟨(R u91 Z967 91),(R Z5506 u60 60),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1885 37),(R (R (R (R Z7216 u10 10) u21 21) u74 74) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2857 u103 103),Z4671⟩⟩,⟨⟨⟨Z183,(R (R Z4838 u8 8) u72 72),Z183,Z183⟩,⟨Z1231,(R Z5869 u60 60),Z1231,Z1231⟩,⟨Z2342,Z7367,Z2342,Z2342⟩,(R Z3205 u128 128)⟩,⟨⟨Z657,Z4974,Z657,Z657⟩,⟨Z1507,(R (R Z6902 u10 10) u74 74),Z1507,Z1507⟩,⟨(R u64 (R u44 Z2452 44) 64),Z7506,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,Z3602⟩,⟨⟨Z804,(R (R Z5379 u36 36) u60 60),Z804,Z804⟩,⟨(R Z1654 u128 128),Z6995,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u101 Z2738 101),Z7664,(R u101 Z2738 101),(R u101 Z2738 101)⟩,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z1016,(R Z5668 u36 36),Z1016,Z1016⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7238 u10 10) u74 74),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u64 Z2874 64),(R (R Z4735 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4759 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1113,Z5748,Z1113,Z1113⟩,⟨(R u44 Z2129 44),(R (R Z7269 u10 10) u74 74),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R (R Z4865 u8 8) u36 36) u60 60) u72 72),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨Z1351,(R (R Z6761 u10 10) u74 74),Z1351,Z1351⟩,⟨(R Z2379 u102 102),(R (R Z7413 u21 21) u85 85),(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u64 Z3268 64)⟩,⟨⟨Z699,Z5047,Z699,Z699⟩,⟨Z1537,Z6927,Z1537,Z1537⟩,⟨(R u121 Z2532 121),Z7559,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3689⟩,⟨⟨Z896,(R Z5415 u60 60),Z896,Z896⟩,⟨(R Z1760 u102 102),(R (R Z7178 u10 10) u74 74),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2794,Z7757,Z2794,Z2794⟩,Z4456⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4787 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1145 u85 85),Z5812,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2219 u108 108) u123 123),Z7308,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z2998⟩,⟨⟨(R u91 Z548 91),(R (R Z4888 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1396 27),Z6801,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2415,Z7442,Z2415,Z2415⟩,Z3353⟩,⟨⟨Z724,Z5125,Z724,Z724⟩,⟨(R u27 Z1554 27),Z6949,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2590 u116 116),(R (R Z7589 u21 21) u85 85),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3750⟩,⟨⟨Z928,(R Z5478 u60 60),Z928,Z928⟩,⟨Z1848,(R (R Z7200 u10 10) u74 74),Z1848,Z1848⟩,⟨Z2833,Z7835,Z2833,Z2833⟩,(R Z4584 u36 36)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4806 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1210,(R Z5847 u60 60),Z1210,Z1210⟩,⟨(R u101 Z2304 101),Z7343,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4945,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R (R Z1494 u85 85) u89 89),Z6843,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u44 Z2440 44),(R (R Z7489 u21 21) u85 85),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3475⟩,⟨⟨Z783,(R Z5191 u60 60),Z783,Z783⟩,⟨Z1620,Z6973,Z1620,Z1620⟩,⟨(R u52 Z2654 52),Z7633,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3823⟩,⟨⟨(R u91 Z977 91),(R Z5547 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1901 101),(R (R (R (R Z7221 u10 10) u21 21) u74 74) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u64 Z2861 64),Z4696⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4847 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1238,Z6717,Z1238,Z1238⟩,⟨(R Z2351 u38 38),Z7383,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3209⟩,⟨⟨(R Z668 u69 69),(R Z5009 u60 60),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1512,(R (R Z6906 u10 10) u74 74),Z1512,Z1512⟩,⟨Z2463,Z7512,Z2463,Z2463⟩,Z3632⟩,⟨⟨Z810,Z5384,Z810,Z810⟩,⟨(R Z1658 u128 128),Z7003,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2758,Z7676,Z2758,Z2758⟩,(R (R Z4036 u8 8) u72 72)⟩,⟨⟨Z1027,(R Z5699 u60 60),Z1027,Z1027⟩,⟨(R (R Z2058 u102 102) u103 103),(R (R Z7243 u10 10) u74 74),(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,(R u52 Z2878 52),(R (R Z4742 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4764 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1133,(R Z5755 u36 36),Z1133,Z1133⟩,⟨(R (R Z2165 u74 74) u108 108),(R (R Z7281 u10 10) u74 74),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u1 Z417 1),(R (R (R Z4873 u8 8) u60 60) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z6766 u21 21) u85 85),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2385,(R (R Z7418 u21 21) u85 85),Z2385,Z2385⟩,(R u64 Z3278 64)⟩,⟨⟨Z706,Z5053,Z706,Z706⟩,⟨Z1541,(R (R Z6933 u21 21) u85 85),Z1541,Z1541⟩,⟨(R u52 Z2554 52),(R (R Z7570 u21 21) u85 85),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3694⟩,⟨⟨Z911,Z5441,Z911,Z911⟩,⟨Z1782,(R (R Z7183 u10 10) u74 74),Z1782,Z1782⟩,⟨(R Z2803 u102 102),Z7771,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z4524⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4791 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1174 u7 7) u21 21),Z5819,(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R u44 Z2227 44),Z7315,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R (R (R Z3102 u108 108) u116 116) u123 123)⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4895 u8 8) u60 60) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1422 91),(R (R Z6809 u21 21) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2424,Z7450,Z2424,Z2424⟩,Z3372⟩,⟨⟨Z753,(R Z5145 u60 60),Z753,Z753⟩,⟨(R u27 Z1570 27),Z6956,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2597 52),(R (R Z7595 u21 21) u85 85),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3756⟩,⟨⟨Z932,Z5490,Z932,Z932⟩,⟨(R Z1866 u108 108),(R (R Z7205 u10 10) u74 74),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2839,Z4636⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4811 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1219,(R Z5851 u60 60),Z1219,Z1219⟩,⟨(R u101 Z2313 101),Z7353,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u64 Z3173 64)⟩,⟨⟨Z640,(R Z4949 u60 60),Z640,Z640⟩,⟨(R (R Z1499 u85 85) u89 89),Z6857,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2444,(R (R Z7493 u21 21) u85 85),Z2444,Z2444⟩,Z3547⟩,⟨⟨Z793,Z5336,Z793,Z793⟩,⟨Z1627,Z6979,Z1627,Z1627⟩,⟨(R (R u52 (R Z2671 u36 36) 52) u60 60),Z7647,(R (R u52 (R Z2671 u36 36) 52) u60 60),(R (R u52 (R Z2671 u36 36) 52) u60 60)⟩,Z3854⟩,⟨⟨Z985,Z5601,Z985,Z985⟩,⟨(R u37 Z1961 37),(R (R Z7227 u10 10) u74 74),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u52 Z2866 52),Z4719⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4852 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1248 u72 72),Z6725,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2356,Z7390,Z2356,Z2356⟩,(R u64 Z3219 64)⟩,⟨⟨Z673,(R (R Z5018 u36 36) u60 60),Z673,Z673⟩,⟨Z1516,(R (R Z6911 u10 10) u74 74),Z1516,Z1516⟩,⟨(R (R Z2482 u108 108) u128 128),Z7526,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3639⟩,⟨⟨Z819,Z5393,Z819,Z819⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7010,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2776 u38 38),Z7688,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z4108⟩,⟨⟨(R Z1038 u116 116),Z5721,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R Z2062 u72 72) u103 103),(R (R Z7249 u10 10) u74 74),(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,Z2895,(R (R Z4746 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4773 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1137,(R Z5775 u36 36),Z1137,Z1137⟩,⟨(R (R Z2169 u74 74) u108 108),(R (R Z7294 u21 21) u85 85),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z4879 u8 8) u72 72),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u91 Z1380 91),Z6776,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2401,Z7425,Z2401,Z2401⟩,(R u64 (R Z3285 u60 60) 64)⟩,⟨⟨Z713,Z5066,Z713,Z713⟩,⟨Z1545,Z6937,Z1545,Z1545⟩,⟨Z2574,(R (R Z7576 u21 21) u85 85),Z2574,Z2574⟩,Z3729⟩,⟨⟨Z918,Z5458,Z918,Z918⟩,⟨Z1799,(R (R Z7190 u10 10) u74 74),Z1799,Z1799⟩,⟨Z2808,Z7785,Z2808,Z2808⟩,Z4548⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R (R Z4796 u8 8) u60 60) u72 72),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u71 Z1193 71),(R Z5829 u60 60),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7322 u21 21) u85 85),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 Z3132 121)⟩,⟨⟨Z582,(R (R (R Z4901 u8 8) u60 60) u72 72),Z582,Z582⟩,⟨(R u91 Z1426 91),(R (R Z6816 u21 21) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2432 u103 103),Z7458,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3378⟩,⟨⟨(R u71 Z759 71),Z5165,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u91 Z1586 91),(R (R Z6961 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2639,(R (R Z7603 u21 21) u85 85),Z2639,Z2639⟩,Z3811⟩,⟨⟨(R u27 Z941 27),(R Z5496 u60 60),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z7210 u10 10) u74 74),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,Z2850,Z4660⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4827 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1226 u8 8),(R Z5857 u60 60),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z2322 101),Z7359,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3193⟩,⟨⟨Z648,Z4962,Z648,Z648⟩,⟨Z1503,Z6875,Z1503,Z1503⟩,⟨(R u44 Z2448 44),(R (R Z7499 u21 21) u85 85),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3569⟩,⟨⟨Z800,(R Z5370 u60 60),Z800,Z800⟩,⟨Z1644,Z6986,Z1644,Z1644⟩,⟨(R u37 Z2703 37),Z7655,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3875⟩,⟨⟨(R u52 Z1005 52),Z5643,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z2011,(R (R Z7232 u10 10) u74 74),Z2011,Z2011⟩,(R u64 (R u52 Z2870 52) 64),(R Z4728 u60 60)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R (R Z4856 u8 8) u60 60) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1252 u72 72),(R (R (R (R Z6751 u10 10) u21 21) u74 74) u85 85),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2362,Z7400,Z2362,Z2362⟩,Z3257⟩,⟨⟨Z680,(R Z5026 u60 60),Z680,Z680⟩,⟨Z1520,Z6917,Z1520,Z1520⟩,⟨(R (R Z2486 u108 108) u128 128),Z7536,(R (R Z2486 u108 108) u128 128),(R (R Z2486 u108 108) u128 128)⟩,Z3645⟩,⟨⟨Z826,Z5401,Z826,Z826⟩,⟨(R (R Z1733 u36 36) u38 38),Z7028,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2780,Z7721,Z2780,Z2780⟩,(R Z4244 u60 60)⟩,⟨⟨Z1095,Z5734,Z1095,Z1095⟩,⟨(R u121 Z2100 121),(R (R Z7255 u10 10) u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z2908 u116 116),(R (R Z4750 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4756 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1110,Z5743,Z1110,Z1110⟩,⟨Z2117,(R (R Z7263 u10 10) u74 74),Z2117,Z2117⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z4862 u8 8) u36 36) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1344,(R (R Z6756 u10 10) u74 74),Z1344,Z1344⟩,⟨Z2374,Z7409,Z2374,Z2374⟩,(R Z3263 u123 123)⟩,⟨⟨Z691,Z5041,Z691,Z691⟩,⟨Z1530,Z6923,Z1530,Z1530⟩,⟨(R u121 Z2523 121),Z7554,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3663⟩,⟨⟨(R u65 Z866 65),(R Z5409 u60 60),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1753,(R (R (R (R Z7175 u10 10) u21 21) u74 74) u85 85),Z1753,Z1753⟩,⟨Z2788,Z7743,Z2788,Z2788⟩,Z4328⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4784 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1142 u85 85),(R (R Z5787 u36 36) u60 60),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2207,Z7304,Z2207,Z2207⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z541 91),(R (R Z4885 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z6796,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2411,Z7434,Z2411,Z2411⟩,Z3341⟩,⟨⟨Z721,Z5091,Z721,Z721⟩,⟨Z1550,Z6944,Z1550,Z1550⟩,⟨Z2587,(R (R Z7585 u21 21) u85 85),Z2587,Z2587⟩,Z3746⟩,⟨⟨Z925,(R Z5465 u36 36),Z925,Z925⟩,⟨(R Z1814 u103 103),(R (R Z7196 u10 10) u74 74),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2830,Z7806,Z2830,Z2830⟩,(R Z4568 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4802 u8 8) u72 72),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1203,(R Z5844 u60 60),Z1203,Z1203⟩,⟨(R u37 Z2285 37),(R (R Z7330 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3143 121)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4942 u36 36),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1446,Z6833,Z1446,Z1446⟩,⟨Z2437,Z7480,Z2437,Z2437⟩,Z3469⟩,⟨⟨(R u71 Z770 71),(R Z5180 u60 60),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u91 Z1597 91),(R (R Z6968 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2646 u123 123),(R (R Z7621 u21 21) u85 85),(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3820⟩,⟨⟨(R u91 Z970 91),(R Z5507 u60 60),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R (R (R Z7217 u10 10) u21 21) u74 74) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R Z2858 u103 103),Z4672⟩⟩,⟨⟨⟨Z187,(R (R (R Z4839 u8 8) u36 36) u72 72),Z187,Z187⟩,⟨Z1232,(R Z5870 u60 60),Z1232,Z1232⟩,⟨Z2345,Z7371,Z2345,Z2345⟩,(R Z3206 u128 128)⟩,⟨⟨Z660,Z4990,Z660,Z660⟩,⟨Z1508,(R (R Z6903 u10 10) u74 74),Z1508,Z1508⟩,⟨(R u44 Z2453 44),Z7507,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3613⟩,⟨⟨Z806,(R Z5380 u36 36),Z806,Z806⟩,⟨(R Z1655 u128 128),Z6996,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u101 Z2740 101),Z7665,(R u101 Z2740 101),(R u101 Z2740 101)⟩,(R (R (R Z4009 u8 8) u36 36) u72 72)⟩,⟨⟨Z1018,(R Z5670 u36 36),Z1018,Z1018⟩,⟨(R (R Z2036 u8 8) u36 36),(R (R Z7239 u10 10) u74 74),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,Z2875,(R (R Z4736 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4761 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,Z5749,Z1114,Z1114⟩,⟨Z2148,(R (R Z7270 u10 10) u74 74),Z2148,Z2148⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R Z4866 u8 8) u36 36) u72 72),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z6762 u10 10) u74 74),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2380 u102 102),(R (R Z7414 u21 21) u85 85),(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u64 Z3272 64)⟩,⟨⟨Z700,(R Z5048 u60 60),Z700,Z700⟩,⟨Z1538,Z6929,Z1538,Z1538⟩,⟨Z2537,(R (R Z7567 u21 21) u85 85),Z2537,Z2537⟩,Z3690⟩,⟨⟨Z898,(R Z5416 u60 60),Z898,Z898⟩,⟨(R Z1761 u102 102),(R (R Z7179 u10 10) u74 74),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2797,Z7760,Z2797,Z2797⟩,(R Z4460 u60 60)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4788 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1146 u85 85),Z5813,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R Z2220 u108 108) u123 123),Z7309,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R (R (R (R Z3099 u108 108) u116 116) u123 123) u128 128)⟩,⟨⟨(R u91 Z550 91),(R (R Z4890 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1399 27),Z6803,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2418,Z7444,Z2418,Z2418⟩,Z3355⟩,⟨⟨Z728,Z5127,Z728,Z728⟩,⟨(R u27 Z1558 27),Z6950,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2591 u116 116),(R (R Z7591 u21 21) u85 85),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3752⟩,⟨⟨Z929,(R Z5485 u60 60),Z929,Z929⟩,⟨Z1851,(R (R (R (R Z7202 u10 10) u21 21) u74 74) u85 85),Z1851,Z1851⟩,⟨Z2834,Z7840,Z2834,Z2834⟩,(R Z4588 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4808 u8 8) u72 72),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1212,Z5848,Z1212,Z1212⟩,⟨(R u101 Z2307 101),Z7344,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3155⟩,⟨⟨Z618,Z4946,Z618,Z618⟩,⟨(R (R Z1495 u85 85) u89 89),Z6846,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u64 (R u44 Z2441 44) 64),(R (R Z7490 u21 21) u85 85),(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,Z3495⟩,⟨⟨Z784,Z5320,Z784,Z784⟩,⟨(R u64 Z1621 64),Z6974,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u52 Z2660 52),Z7643,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3824⟩,⟨⟨(R u91 Z979 91),Z5587,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R (R Z7222 u10 10) u21 21) u74 74) u85 85),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,Z2862,(R Z4700 u60 60)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1240,Z6719,Z1240,Z1240⟩,⟨(R Z2353 u38 38),Z7385,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3210 u128 128)⟩,⟨⟨(R Z669 u69 69),Z5010,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1513,(R (R Z6907 u10 10) u74 74),Z1513,Z1513⟩,⟨Z2465,Z7513,Z2465,Z2465⟩,Z3633⟩,⟨⟨Z813,Z5386,Z813,Z813⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7004,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2762,Z7679,Z2762,Z2762⟩,(R (R (R Z4040 u8 8) u60 60) u72 72)⟩,⟨⟨Z1029,(R Z5713 u36 36),Z1029,Z1029⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R Z7245 u10 10) u74 74),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R u64 Z2879 64),(R (R Z4743 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4765 u8 8) u60 60) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1134,(R (R Z5765 u36 36) u60 60),Z1134,Z1134⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z7284 u10 10) u74 74),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z443 65),(R (R Z4874 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1358 u74 74) u89 89),Z6767,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2388,(R (R Z7420 u21 21) u85 85),Z2388,Z2388⟩,(R u64 Z3279 64)⟩,⟨⟨Z707,(R Z5054 u60 60),Z707,Z707⟩,⟨Z1542,Z6934,Z1542,Z1542⟩,⟨(R u52 Z2557 52),(R (R Z7572 u21 21) u85 85),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3696⟩,⟨⟨Z913,Z5443,Z913,Z913⟩,⟨(R Z1786 u36 36),(R (R Z7185 u10 10) u74 74),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2804 u102 102),Z7774,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z4528⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4792 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1180 71),(R Z5820 u60 60),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u44 Z2230 44),Z7317,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R (R (R (R Z3103 u108 108) u116 116) u123 123) u128 128)⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4898 u8 8) u60 60) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1423 91),(R (R Z6812 u21 21) u85 85),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2427,Z7451,Z2427,Z2427⟩,Z3373⟩,⟨⟨Z754,Z5146,Z754,Z754⟩,⟨(R u91 Z1580 91),Z6957,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2600 52),(R (R Z7599 u21 21) u85 85),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3763⟩,⟨⟨Z933,(R Z5491 u60 60),Z933,Z933⟩,⟨(R Z1867 u116 116),(R (R Z7206 u10 10) u74 74),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2841,(R Z4640 u60 60)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4812 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1223,Z5852,Z1223,Z1223⟩,⟨(R u101 Z2316 101),Z7354,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u64 Z3174 64)⟩,⟨⟨Z642,(R Z4956 u36 36),Z642,Z642⟩,⟨Z1500,Z6869,Z1500,Z1500⟩,⟨(R u64 Z2445 64),(R (R Z7495 u21 21) u85 85),(R u64 Z2445 64),(R u64 Z2445 64)⟩,Z3550⟩,⟨⟨Z796,(R Z5363 u36 36),Z796,Z796⟩,⟨Z1635,Z6980,Z1635,Z1635⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u60 60),Z7649,(R (R u52 (R Z2672 u36 36) 52) u60 60),(R (R u52 (R Z2672 u36 36) 52) u60 60)⟩,Z3861⟩,⟨⟨Z989,Z5604,Z989,Z989⟩,⟨(R u37 Z1969 37),(R (R Z7228 u10 10) u74 74),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u64 Z2867 64),Z4720⟩⟩,⟨⟨⟨Z247,(R (R Z4853 u8 8) u72 72),Z247,Z247⟩,⟨Z1249,Z6726,Z1249,Z1249⟩,⟨Z2358,Z7395,Z2358,Z2358⟩,(R u64 Z3221 64)⟩,⟨⟨Z674,(R Z5020 u36 36),Z674,Z674⟩,⟨Z1517,(R (R Z6912 u10 10) u74 74),Z1517,Z1517⟩,⟨(R Z2483 u108 108),Z7529,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3641⟩,⟨⟨Z822,(R Z5394 u60 60),Z822,Z822⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7022,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2777 u38 38),Z7691,(R Z2777 u38 38),(R Z2777 u38 38)⟩,(R Z4112 u60 60)⟩,⟨⟨(R Z1039 u116 116),Z5723,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u57 Z2067 57),(R (R Z7251 u10 10) u74 74),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2901,(R (R Z4747 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1138,(R (R Z5776 u36 36) u60 60),Z1138,Z1138⟩,⟨Z2170,Z7296,Z2170,Z2170⟩,(R u121 Z2976 121)⟩,⟨⟨Z512,(R (R (R Z4880 u8 8) u60 60) u72 72),Z512,Z512⟩,⟨(R u91 Z1381 91),Z6782,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2403,Z7428,Z2403,Z2403⟩,(R u64 Z3288 64)⟩,⟨⟨Z717,Z5072,Z717,Z717⟩,⟨Z1546,Z6938,Z1546,Z1546⟩,⟨Z2577,(R (R Z7578 u21 21) u85 85),Z2577,Z2577⟩,Z3739⟩,⟨⟨Z920,Z5460,Z920,Z920⟩,⟨Z1800,(R (R Z7191 u10 10) u74 74),Z1800,Z1800⟩,⟨Z2811,Z7788,Z2811,Z2811⟩,Z4552⟩⟩,⟨⟨⟨Z88,(R (R Z4797 u8 8) u72 72),Z88,Z88⟩,⟨(R u71 Z1194 71),(R Z5832 u60 60),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u60 60),(R (R Z7323 u21 21) u85 85),(R (R u44 (R Z2248 u36 36) 44) u60 60),(R (R u44 (R Z2248 u36 36) 44) u60 60)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u44 Z583 44),(R (R (R Z4902 u8 8) u60 60) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1427 91),Z6819,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2433 u103 103),Z7463,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3380⟩,⟨⟨(R u71 Z761 71),Z5171,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u91 Z1590 91),(R (R Z6962 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2641 u116 116) u123 123),(R (R Z7606 u21 21) u85 85),(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩,Z3813⟩,⟨⟨(R u27 Z945 27),Z5497,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1879 37),(R (R Z7212 u10 10) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2853 u103 103),(R Z4664 u60 60)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4831 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1227 u8 8),Z5859,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2325,Z7360,Z2325,Z2325⟩,Z3201⟩,⟨⟨Z651,(R Z4963 u60 60),Z651,Z651⟩,⟨Z1504,Z6876,Z1504,Z1504⟩,⟨(R u64 Z2449 64),Z7502,(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3572⟩,⟨⟨(R Z801 u8 8),Z5371,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1646,Z6990,Z1646,Z1646⟩,⟨(R u101 Z2729 101),Z7657,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3881⟩,⟨⟨(R u52 Z1007 52),Z5656,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z7233 u10 10) u74 74),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u52 Z2871 52),Z4731⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z4857 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1253 u72 72),(R (R Z6752 u10 10) u74 74),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2365,Z7401,Z2365,Z2365⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z681,(R Z5033 u60 60),Z681,Z681⟩,⟨Z1524,Z6918,Z1524,Z1524⟩,⟨(R (R Z2487 u108 108) u128 128),Z7537,(R (R Z2487 u108 108) u128 128),(R (R Z2487 u108 108) u128 128)⟩,Z3647⟩,⟨⟨(R Z827 u72 72),Z5402,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R Z1734 u36 36) u38 38),Z7029,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2781,Z7735,Z2781,Z2781⟩,(R Z4276 u36 36)⟩,⟨⟨Z1106,(R Z5735 u60 60),Z1106,Z1106⟩,⟨(R u121 Z2102 121),(R (R Z7257 u10 10) u74 74),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R Z2910 u116 116) u128 128),(R (R Z4752 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30208 ok30208)
